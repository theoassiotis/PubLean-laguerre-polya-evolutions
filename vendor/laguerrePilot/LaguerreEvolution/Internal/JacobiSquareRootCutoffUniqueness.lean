module

public import LaguerreEvolution.Internal.JacobiSquareRootCutoffSDE
public import LaguerreEvolution.Internal.ScalarSDEReflection
import Mathlib.Tactic

/-! Actual confinement and same-driver uniqueness for the true square-root
Jacobi diffusion with fixed positive drift cutoff. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_square_root_cutoff_pathwise_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (d : ℕ)
    (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ : ℝ) (hδ : 0 < δ)
    (X Y : ℝ≥0 → Ω → Fin d → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization d a b θ δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization d a b θ δ (Y r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) (h0 : X 0=ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω=Y t ω := by
  let D := fun t ω => ∑ i,|X t ω i-Y t ω i|
  have hDc := vector_l1_distance_continuous_paths P d X Y hXc hYc
  have hDi (t : ℝ≥0) : Integrable (D t) P := unitCube_l1_distance_integrable P d (X t) (Y t)
    ((hXa t).mono (ℱ.le t)) ((hYa t).mono (ℱ.le t))
    (hX.mono fun _ h => h t) (hY.mono fun _ h => h t)
  have hDt (t : ℝ≥0) : D t=ᵐ[P] fun _ => (0 : ℝ) := by
    have hn (ω) : 0 ≤ D t ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hz : (∫ ω,D t ω ∂P)=0 := by
      apply le_antisymm ?_ (integral_nonneg hn)
      by_contra hnot
      have hp : 0 < ∫ ω,D t ω ∂P := lt_of_not_ge hnot
      obtain ⟨τ,hτ,hsmall⟩ := regularized_jacobi_vector_uniform_l1_cauchy d B hB ℱ hBa hind
        a b θ δ hδ t ((∫ ω,D t ω ∂P)/2) (half_pos hp)
      have hh := hsmall 0 0 le_rfl le_rfl hτ.le hτ.le X Y hXa hYa hXc hYc hX hY
        (by simpa only [jacobiNoiseRegularization_zero_scale] using hXI)
        (by simpa only [jacobiNoiseRegularization_zero_scale] using hYI) h0 t le_rfl
      change (∫ ω,D t ω ∂P) < (∫ ω,D t ω ∂P)/2 at hh
      linarith only [hh,hp]
    exact (integral_eq_zero_iff_of_nonneg hn (hDi t)).mp hz
  have hcommon := continuous_process_indistinguishable D (fun _ _ => (0 : ℝ)) hDc
    (Eventually.of_forall fun _ => continuous_const) hDt
  filter_upwards [hcommon] with ω hω t
  funext i
  have hz : ∑ j,|X t ω j-Y t ω j|=0 := hω t
  have hi : |X t ω i-Y t ω i|=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (X t ω j-Y t ω j))).mp hz i (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp hi)

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_square_root_cutoff_cube_invariant
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hδ : 0 < δ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (Y r.toNNReal ω) i)
        =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) :
    ∀ᵐ ω ∂P, ∀ t,Y t ω ∈ Icc (0 : Fin n → ℝ) 1 := by
  have hxa (i : Fin n) : StronglyAdapted ℱ (fun t ω => Y t ω i) :=
    fun t => (continuous_apply i).comp_stronglyMeasurable (hYa t)
  have hxc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω i) :=
    hYc.mono fun _ h => (continuous_apply i).comp h
  have hd (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiDriftRegularization n a b θ δ (Y r.toNNReal ω) i) volume s t := by
    filter_upwards [hYc] with ω hc s t
    exact ((((jacobiDriftRegularization_lipschitz n a b θ δ hδ i).continuous.comp hc).comp
      continuous_real_toNNReal).intervalIntegrable s t)
  have hka (i : Fin n) : StronglyAdapted ℱ (fun t ω => jacobiItoDiffusion (Y t ω i)) :=
    fun t => jacobiItoDiffusion_continuous.comp_stronglyMeasurable (hxa i t)
  have hkc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => jacobiItoDiffusion (Y t ω i)) :=
    (hxc i).mono fun _ h => jacobiItoDiffusion_continuous.comp h
  have hkb (i : Fin n) : ∀ᵐ ω ∂P, ∀ t,‖jacobiItoDiffusion (Y t ω i)‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => jacobiItoDiffusion_global_bound (Y t ω i)
  have hlo (i : Fin n) : ∀ᵐ ω ∂P, ∀ t,0 ≤ Y t ω i := by
    apply scalar_ito_nonnegative_of_inward_drift (hB i) ℱ (hBa i) (hind i)
      (fun t ω => Y t ω i) (fun t ω => jacobiDriftRegularization n a b θ δ (Y t ω) i)
      (fun t ω => jacobiItoDiffusion (Y t ω i)) (hxa i) (hxc i) (hd i) (hka i) (hkc i) 1 (hkb i) (hYI i)
    · exact hY0.mono fun _ h => h.1 i
    · apply Eventually.of_forall
      intro ω t ht
      rw [jacobiDriftRegularization_lower_exterior n a b θ δ (Y t ω) i ht]
      positivity
    · exact Eventually.of_forall fun ω t ht =>
        (jacobiNoiseRegularization_zero_scale (Y t ω i)).symm.trans
          (jacobiNoiseRegularization_zero_outside 0 (Y t ω i) (Or.inl ht))
  have hhi (i : Fin n) : ∀ᵐ ω ∂P, ∀ t,Y t ω i ≤ 1 := by
    apply scalar_ito_le_one_of_inward_drift (hB i) ℱ (hBa i) (hind i)
      (fun t ω => Y t ω i) (fun t ω => jacobiDriftRegularization n a b θ δ (Y t ω) i)
      (fun t ω => jacobiItoDiffusion (Y t ω i)) (hxa i) (hxc i) (hd i) (hka i) (hkc i) 1 (hkb i) (hYI i)
    · exact hY0.mono fun _ h => h.2 i
    · apply Eventually.of_forall
      intro ω t ht
      rw [jacobiDriftRegularization_upper_exterior n a b θ δ (Y t ω) i ht]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hθ) hb)
    · exact Eventually.of_forall fun ω t ht =>
        (jacobiNoiseRegularization_zero_scale (Y t ω i)).symm.trans
          (jacobiNoiseRegularization_zero_outside 0 (Y t ω i) (Or.inr ht))
  filter_upwards [ae_all_iff.mpr hlo,ae_all_iff.mpr hhi] with ω hl hh t
  exact ⟨fun i => hl i t,fun i => hh i t⟩

end LaguerreGeneral.Internal
