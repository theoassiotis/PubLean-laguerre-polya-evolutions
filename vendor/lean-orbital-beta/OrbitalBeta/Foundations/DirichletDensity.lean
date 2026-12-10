module

public import OrbitalBeta.Foundations.DirichletMoments
public import LaguerreGeneral.Internal.DirichletMoments
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Identification of normalized independent-Gamma weights with the pinned
ordinary-coordinate simplex density, via compact polynomial moment uniqueness. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
open Draft

private def polynomialContinuousHom (N : ℕ) :
    MvPolynomial (Fin N) ℝ →ₐ[ℝ] C(Fin N → ℝ, ℝ) where
  toFun p := ⟨fun x => MvPolynomial.eval x p, p.continuous_eval⟩
  map_zero' := by ext x; simp
  map_one' := by ext x; simp
  map_add' p q := by ext x; simp
  map_mul' p q := by ext x; simp
  commutes' r := by ext x; simp

private theorem polynomialContinuousHom_separates (N : ℕ) :
    (polynomialContinuousHom N).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨_, ⟨polynomialContinuousHom N (MvPolynomial.X i),
    (polynomialContinuousHom N).mem_range_self _, rfl⟩, ?_⟩
  change MvPolynomial.eval x (MvPolynomial.X i) ≠ MvPolynomial.eval y (MvPolynomial.X i)
  simpa only [MvPolynomial.eval_X] using hi

private theorem integrable_of_continuous_of_ae_mem_compact {N : ℕ}
    {μ : Measure (Fin N → ℝ)} [IsFiniteMeasure μ] {K : Set (Fin N → ℝ)}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) {f : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact hK (μ := μ)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h
  exact h

theorem measure_eq_of_compact_monomial_integrals {N : ℕ}
    {μ ν : Measure (Fin N → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K)
    (hm : ∀ k : Fin N → ℕ,
      (∫ x, ∏ i, (x i)^(k i) ∂μ) = ∫ x, ∏ i, (x i)^(k i) ∂ν) : μ = ν := by
  classical
  have hp : ∀ p : MvPolynomial (Fin N) ℝ,
      (∫ x, MvPolynomial.eval x p ∂μ) = ∫ x, MvPolynomial.eval x p ∂ν := by
    intro p
    simp only [MvPolynomial.eval_eq']
    have hi (ρ : Measure (Fin N → ℝ)) [IsFiniteMeasure ρ]
        (hρ : ∀ᵐ x ∂ρ, x ∈ K) (d : Fin N →₀ ℕ) :
        Integrable (fun x => p.coeff d * ∏ i, (x i)^(d i)) ρ :=
      integrable_of_continuous_of_ae_mem_compact hK hρ
        (continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _))
    rw [integral_finsetSum _ (fun d _ => hi μ hμ d),
      integral_finsetSum _ (fun d _ => hi ν hν d)]
    apply Finset.sum_congr rfl
    intro d _
    rw [integral_const_mul, integral_const_mul, hm d]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨g, hg, hclose⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (polynomialContinuousHom_separates N) f.toContinuousMap hK (half_pos hε)
  obtain ⟨p, rfl⟩ := hg
  let q := polynomialContinuousHom N p
  have hqiμ : Integrable (fun x => q x) μ :=
    integrable_of_continuous_of_ae_mem_compact hK hμ q.continuous
  have hqiν : Integrable (fun x => q x) ν :=
    integrable_of_continuous_of_ae_mem_compact hK hν q.continuous
  have hboundμ : ∀ᵐ x ∂μ, ‖f x - q x‖ ≤ ε/2 :=
    hμ.mono fun x hx => by
      have hc := (hclose x hx).le
      change ‖q x - f x‖ ≤ ε/2 at hc
      simpa only [norm_sub_rev] using hc
  have hboundν : ∀ᵐ x ∂ν, ‖f x - q x‖ ≤ ε/2 :=
    hν.mono fun x hx => by
      have hc := (hclose x hx).le
      change ‖q x - f x‖ ≤ ε/2 at hc
      simpa only [norm_sub_rev] using hc
  have hbμ : dist (∫ x, f x ∂μ) (∫ x, q x ∂μ) ≤ ε/2 := by
    rw [dist_eq_norm, ← integral_sub (f.integrable (μ := μ)) hqiμ]
    simpa using norm_integral_le_of_norm_le_const hboundμ
  have hbν : dist (∫ x, f x ∂ν) (∫ x, q x ∂ν) ≤ ε/2 := by
    rw [dist_eq_norm, ← integral_sub (f.integrable (μ := ν)) hqiν]
    simpa using norm_integral_le_of_norm_le_const hboundν
  have hpeq : (∫ x, q x ∂μ) = ∫ x, q x ∂ν := hp p
  calc
    dist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤
        dist (∫ x, f x ∂μ) (∫ x, q x ∂μ) +
        dist (∫ x, q x ∂μ) (∫ x, f x ∂ν) := dist_triangle _ _ _
    _ ≤ ε/2 + ε/2 := add_le_add hbμ (by simpa only [hpeq, dist_comm] using hbν)
    _ = ε := by ring

open LaguerreGeneral.Internal

theorem continuous_simplexWeights_map (n : ℕ) : Continuous (simplexWeights n) :=
  continuous_pi (continuous_simplexWeights n)

theorem simplexMeasureExpr_isProbabilityMeasure (n : ℕ) (t : PositiveTheta) :
    IsProbabilityMeasure (simplexMeasureExpr n t.val) := by
  constructor
  rw [simplexMeasureExpr, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_simplexDensityExpr_eq_one n t.val t.property

theorem simplexWeights_sum (n : ℕ) (u : Fin n → ℝ) :
    ∑ j, simplexWeights n u j = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [simplexWeights_castSucc, simplexWeights_last]
  ring

theorem simplexWeights_ae_cube (n : ℕ) (θ : ℝ) :
    ∀ᵐ u ∂simplexMeasureExpr n θ,
      simplexWeights n u ∈ Icc (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
  filter_upwards [simplexMeasureExpr_ae_mem n θ] with u hu
  have hp := simplexWeights_pos n u hu
  constructor
  · exact fun j => (hp j).le
  · intro j
    rw [← simplexWeights_sum n u]
    exact Finset.single_le_sum (fun i _ => (hp i).le) (Finset.mem_univ j)

theorem dirichletMomentExpr_eq_gamma_moment (n : ℕ) (t : PositiveTheta)
    (k : Fin (n+1) → ℕ) :
    dirichletMomentExpr n t.val k =
      Gamma (((n+1 : ℕ) : ℝ)*t.val) /
        Gamma (((n+1 : ℕ) : ℝ)*t.val + (∑ i, k i : ℕ)) *
          ∏ i, Gamma (t.val+k i) / Gamma t.val := by
  unfold dirichletMomentExpr
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_sum]
  have harg : ((n+1 : ℕ) : ℝ)*t.val = t.val*((n : ℝ)+1) := by push_cast; ring
  rw [harg]
  ring

theorem dirichletWeights_eq_map_simplexDensity (n : ℕ) (t : PositiveTheta) :
    dirichletWeights (n+1) t =
      Measure.map (simplexWeights n) (simplexMeasureExpr n t.val) := by
  let : IsProbabilityMeasure (simplexMeasureExpr n t.val) :=
    simplexMeasureExpr_isProbabilityMeasure n t
  let K : Set (Fin (n+1) → ℝ) := Icc (fun _ => 0) (fun _ => 1)
  have hμ : ∀ᵐ w ∂dirichletWeights (n+1) t, w ∈ K := by
    filter_upwards [weightLaw_ae_bounds (Nat.zero_lt_succ n) (.finite t)] with w hw
    exact ⟨fun i => (hw i).1.le, fun i => (hw i).2⟩
  have hν : ∀ᵐ w ∂Measure.map (simplexWeights n) (simplexMeasureExpr n t.val), w ∈ K := by
    apply (ae_map_iff (continuous_simplexWeights_map n).measurable.aemeasurable
      measurableSet_Icc).mpr
    exact simplexWeights_ae_cube n t.val
  apply measure_eq_of_compact_monomial_integrals (isCompact_Icc : IsCompact K) hμ hν
  intro k
  rw [integral_monomial_dirichletWeights (Nat.zero_lt_succ n) t k,
    integral_map (continuous_simplexWeights_map n).measurable.aemeasurable
      ((Finset.measurable_fun_prod Finset.univ fun i _ =>
        (measurable_pi_apply i).pow_const (k i)).aestronglyMeasurable)]
  change _ = ∫ u, simplexMonomial n k u ∂simplexMeasureExpr n t.val
  rw [integral_simplexMonomial n t.val t.property k,
    dirichletMomentExpr_eq_gamma_moment]

theorem dirichletWeights_map_first_eq_simplexDensity (n : ℕ) (t : PositiveTheta) :
    Measure.map (fun w : Fin (n+1) → ℝ => fun i : Fin n => w i.castSucc)
      (dirichletWeights (n+1) t) = simplexMeasureExpr n t.val := by
  rw [dirichletWeights_eq_map_simplexDensity,
    Measure.map_map (by fun_prop) (continuous_simplexWeights_map n).measurable]
  simp only [Function.comp_def, simplexWeights_castSucc]
  exact Measure.map_id

theorem dirichletWeights_map_first_density (n : ℕ) (t : PositiveTheta) :
    Measure.map (fun w : Fin (n+1) → ℝ => fun i : Fin n => w i.castSucc)
      (dirichletWeights (n+1) t) =
      (volume.restrict (openWeightSimplex n)).withDensity
        (fun u => ENNReal.ofReal (simplexDensityExpr n t.val u)) :=
  dirichletWeights_map_first_eq_simplexDensity n t

end OrbitalBeta.Foundations
