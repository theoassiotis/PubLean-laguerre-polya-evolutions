module

public import OV.OrbitalRootMap
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

/-!
# Symmetric Dirichlet weights from independent Gamma variables

The symmetric Dirichlet law is constructed by normalising N+1 independent
Gamma(shape=theta, rate=1) variables. The total definition uses uniform weights
outside the strictly positive orthant; that exceptional set is proved null.
This is the Gamma representation used in Assiotis–Najnudel §5.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace OV.Orbital

noncomputable def uniformWeights (N : ℕ) : Weights N := ⟨fun _ => 1 / (N + 1 : ℝ), by
  constructor
  · intro _; positivity
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_cast
    field_simp⟩

noncomputable instance (N : ℕ) : Inhabited (Weights N) := ⟨uniformWeights N⟩

/-- Total normalisation, agreeing with u_j / sum u on the positive orthant. -/
noncomputable def normalizeGammaVector {N : ℕ} (u : Fin (N + 1) → ℝ) : Weights N := by
  classical
  by_cases h : ∀ i, 0 < u i
  · have hs : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
    exact ⟨fun i => u i / ∑ j, u j, (fun i => (div_pos (h i) hs).le), by
      rw [← Finset.sum_div, div_self hs.ne']⟩
  · exact uniformWeights N

theorem normalizeGammaVector_of_pos {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : ∀ i, 0 < u i) :
    (normalizeGammaVector u).val = fun i => u i / ∑ j, u j := by
  classical
  unfold normalizeGammaVector
  simp only [dite_eq_left hu]

theorem measurable_normalizeGammaVector (N : ℕ) :
    Measurable (@normalizeGammaVector N) := by
  classical
  have hpos : MeasurableSet {u : Fin (N + 1) → ℝ | ∀ i, 0 < u i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hm : Measurable (fun u : Fin (N + 1) → ℝ =>
      if ∀ i, 0 < u i then (fun i => u i / ∑ j, u j) else (uniformWeights N).val) :=
    Measurable.ite hpos (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply i).div ((continuous_finsetSum _ (fun j _ => continuous_apply j)).measurable)) measurable_const
  have he : (fun u : Fin (N + 1) → ℝ => (normalizeGammaVector u).val) =
      fun u => if ∀ i, 0 < u i then (fun i => u i / ∑ j, u j) else (uniformWeights N).val := by
    ext u i
    unfold normalizeGammaVector
    split_ifs <;> rfl
  exact (he ▸ hm).subtype_mk

/-- A finite vector of independent Gamma(theta,1) variables. -/
noncomputable def gammaVector (N : ℕ) (θ : ℝ) : Measure (Fin (N + 1) → ℝ) :=
  Measure.pi (fun _ => gammaMeasure θ 1)

theorem gammaVector_isProbabilityMeasure (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (gammaVector N θ) := by
  have : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ (by norm_num)
  unfold gammaVector
  infer_instance

/-- The Gamma coordinate variables used in the construction are independent. -/
theorem gammaVector_independent (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    iIndepFun (fun i (u : Fin (N + 1) → ℝ) => u i) (gammaVector N θ) := by
  have : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ (by norm_num)
  exact iIndepFun_pi (μ := fun _ : Fin (N + 1) => gammaMeasure θ 1)
    (X := fun _ t => t) (fun _ => measurable_id.aemeasurable)

/-- Each Gamma coordinate has shape theta and rate one. -/
theorem gammaVector_marginal (N : ℕ) {θ : ℝ} (hθ : 0 < θ) (i : Fin (N + 1)) :
    (gammaVector N θ).map (Function.eval i) = gammaMeasure θ 1 := by
  have : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ (by norm_num)
  exact (measurePreserving_eval (fun _ : Fin (N + 1) => gammaMeasure θ 1) i).map_eq

/-- The symmetric Dirichlet law with N+1 parameters all equal to theta,
using its normalised-independent-Gamma construction. -/
noncomputable def symmetricDirichlet (N : ℕ) (θ : ℝ) : Measure (Weights N) :=
  (gammaVector N θ).map normalizeGammaVector

theorem symmetricDirichlet_isProbabilityMeasure (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (symmetricDirichlet N θ) := by
  have := gammaVector_isProbabilityMeasure N hθ
  unfold symmetricDirichlet
  infer_instance

/-- Gamma variables are strictly positive almost surely. -/
theorem gammaMeasure_ae_pos (θ : ℝ) : ∀ᵐ t ∂gammaMeasure θ 1, 0 < t := by
  have hn : (gammaMeasure θ 1) (Iio 0) = 0 := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hz : (gammaMeasure θ 1) ({0} : Set ℝ) = 0 := by
    unfold gammaMeasure
    exact measure_singleton 0
  rw [ae_iff]
  have he : {t : ℝ | ¬0 < t} = Set.Iio 0 ∪ {0} := by ext t; simp only [Set.mem_ofPred_eq, not_lt, mem_union, Set.mem_Iio, mem_singleton_iff]; exact le_iff_lt_or_eq
  rw [he]
  exact measure_union_null hn hz

/-- The fallback in normalisation is never used outside a null event. -/
theorem gammaVector_ae_pos (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ u ∂gammaVector N θ, ∀ i, 0 < u i := by
  have : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ (by norm_num)
  apply ae_all_iff.mpr
  intro i
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin (N + 1) => gammaMeasure θ 1) i).quasiMeasurePreserving.ae
    (gammaMeasure_ae_pos θ)

/-- Every Dirichlet coordinate is strictly positive almost surely. -/
theorem symmetricDirichlet_ae_pos (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ d ∂symmetricDirichlet N θ, ∀ i, 0 < d.val i := by
  have hp := gammaVector_ae_pos N hθ
  have hm := measurable_normalizeGammaVector N
  apply MeasureTheory.ae_map_iff hm.aemeasurable (by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp measurable_subtype_coe)) |>.mpr
  filter_upwards [hp] with u hu i
  rw [normalizeGammaVector_of_pos hu]
  exact div_pos (hu i) (Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty)

end OV.Orbital
