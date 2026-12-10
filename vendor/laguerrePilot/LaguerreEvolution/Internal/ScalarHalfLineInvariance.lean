module

public import LaguerreEvolution.Internal.OneSidedCubeBarrier
public import LaguerreEvolution.Internal.BoundedItoMomentBounds
import Mathlib.Tactic

/-! Actual half-line invariance from original-driver SDE integral classes,
with inward drift and zero noise on the exterior half-line. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma scalar_ito_lowerCubeBarrier_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (hinward : ∀ᵐ ω ∂P, ∀ t, X t ω ≤ 0 → 0 ≤ a t ω)
    (hzero : ∀ᵐ ω ∂P, ∀ t, X t ω ≤ 0 → K t ω = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ T, lowerCubeBarrier ε (X T ω) = 0 := by
  let F := lowerCubeBarrier ε
  obtain ⟨C₁, C₂, h₁, h₂⟩ := lowerCubeBarrier_derivative_bounds ε hε
  obtain ⟨I, _hIa, hIm, hIc, hI2, hIH, hrec⟩ := scalar_ito_C2_bounded_continuous
    hB ℱ hBa hind X a K hXa hXc ha hKa hKc C hKb hXI F (lowerCubeBarrier_contDiff ε) C₁ C₂
    (Eventually.of_forall fun ω t => h₁ (X t ω)) (Eventually.of_forall fun ω t => h₂ (X t ω))
  have hFa : StronglyAdapted ℱ (fun t ω => F (X t ω)) := fun t =>
    (lowerCubeBarrier_contDiff ε).continuous.comp_stronglyMeasurable (hXa t)
  have hFb : ∀ᵐ ω ∂P, ∀ t, ‖F (X t ω)‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    apply Eventually.of_forall
    intro ω t
    change ‖lowerCubeBarrier ε (X t ω)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (lowerCubeBarrier_range ε _).1]
    exact (lowerCubeBarrier_range ε _).2
  have hFint (T) : Integrable (fun ω => F (X T ω)) P :=
    (boundedAdapted_memLp_two ℱ (fun t ω => F (X t ω)) hFa 1 hFb T).integrable (by norm_num)
  have hfixed (T) : (fun ω => F (X T ω)) =ᵐ[P] (fun _ => (0 : ℝ)) := by
    have hle : ∀ᵐ ω ∂P, F (X T ω) ≤ I T ω := by
      filter_upwards [hrec, hX0, hinward, hzero] with ω hr h₀ hd hk
      have hc (r : ℝ) : iteratedDeriv 2 F (X r.toNNReal ω) * K r.toNNReal ω ^ 2 = 0 := by
        by_cases hx : X r.toNNReal ω ≤ 0
        · rw [hk r.toNNReal hx, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
        · rw [(lowerCubeBarrier_flat_pos ε hε _ (lt_of_not_ge hx)).2, zero_mul]
      have hcurv : (∫ r in Ioc (0 : ℝ) (T : ℝ),
          iteratedDeriv 2 F (X r.toNNReal ω) * K r.toNNReal ω ^ 2) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall hc)
      have hdir : (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv F (X r.toNNReal ω) * a r.toNNReal ω) ≤ 0 := by
        apply integral_nonpos
        intro r
        change deriv F (X r.toNNReal ω) * a r.toNNReal ω ≤ 0
        by_cases hx : X r.toNNReal ω ≤ 0
        · exact mul_nonpos_of_nonpos_of_nonneg (lowerCubeBarrier_deriv_nonpos ε hε _) (hd r.toNNReal hx)
        · rw [(lowerCubeBarrier_flat_pos ε hε _ (lt_of_not_ge hx)).1, zero_mul]
      have he := hr T
      have hinit : F (X 0 ω) = 0 := lowerCubeBarrier_zero ε hε _ h₀
      rw [hinit, hcurv] at he
      linarith only [he, hdir]
    have hm0 := ito_terminal_characterization_zero_mean hB.toIsPreBrownianReal ℱ hBa hind
      (fun t ω => deriv F (X t ω) * K t ω) I hIm hIH T
    have hleint := integral_mono_ae (hFint T) ((hI2 T).integrable (by norm_num)) hle
    rw [hm0] at hleint
    have hz : (∫ ω, F (X T ω) ∂P) = 0 :=
      le_antisymm hleint (integral_nonneg fun ω => (lowerCubeBarrier_range ε (X T ω)).1)
    exact (integral_eq_zero_iff_of_nonneg (fun ω => (lowerCubeBarrier_range ε (X T ω)).1) (hFint T)).mp hz
  exact continuous_process_indistinguishable (fun t ω => F (X t ω)) (fun _ _ => (0 : ℝ))
    (hXc.mono fun _ h => (lowerCubeBarrier_contDiff ε).continuous.comp h)
    (Eventually.of_forall fun _ => continuous_const) hfixed

set_option backward.isDefEq.respectTransparency false in
lemma scalar_ito_nonnegative_of_inward_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (hinward : ∀ᵐ ω ∂P, ∀ t, X t ω ≤ 0 → 0 ≤ a t ω)
    (hzero : ∀ᵐ ω ∂P, ∀ t, X t ω ≤ 0 → K t ω = 0)
    : ∀ᵐ ω ∂P, ∀ T, 0 ≤ X T ω := by
  have hz (n : ℕ) := scalar_ito_lowerCubeBarrier_zero hB ℱ hBa hind X a K hXa hXc ha hKa hKc C
    hKb hXI hX0 hinward hzero (1 / ((n : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.mpr hz] with ω hω T
  have hl : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  apply le_of_tendsto' hl
  intro n
  have hx : -(1 / ((n : ℝ) + 1)) < X T ω := by
    by_contra! hh
    have he := hω n T
    rw [lowerCubeBarrier_one (1 / ((n : ℝ) + 1)) (by positivity) (X T ω) hh] at he
    norm_num at he
  exact hx.le

end LaguerreGeneral.Internal
