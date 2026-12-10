module

public import HuaPickrell.SDE
public import LaguerreEvolution.Internal.ScalarItoFormula

/-! Scalar Itô composition for the continuous local integral used by the trajectory definition. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace HuaPickrell
namespace LocalIto

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem scalar_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hX : ∀ᵐ ω ∂P, ∀ T,
      X T ω - X 0 ω = continuousLocalIto hB ℱ hBa hind K hKa hKc T ω +
        ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ (hLa : StronglyAdapted ℱ (fun t ω => deriv f (X t ω) * K t ω))
      (hLc : ∀ᵐ ω ∂P, Continuous (fun t => deriv f (X t ω) * K t ω)),
      ∀ᵐ ω ∂P, ∀ T, f (X T ω) - f (X 0 ω) =
        continuousLocalIto hB ℱ hBa hind
          (fun t ω => deriv f (X t ω) * K t ω) hLa hLc T ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal ω) * a r.toNNReal ω) +
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
          iteratedDeriv 2 f (X r.toNNReal ω) * K r.toNNReal ω ^ 2 := by
  have hres (T : ℝ≥0) :
      (fun ω => X T ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
        continuousLocalIto hB ℱ hBa hind K hKa hKc T := by
    filter_upwards [hX] with ω hω
    linarith only [hω T]
  obtain ⟨J, _, _, ⟨G, hG, hprefix⟩, hformula⟩ :=
    scalar_ito_C2_continuous hB ℱ hBa hind X a K hXa hXc ha hKa hKc hres f hf
  have hd : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  let L := fun t ω => deriv f (X t ω) * K t ω
  have hLa : StronglyAdapted ℱ L := fun t =>
    (hd.comp_stronglyMeasurable (hXa t)).mul (hKa t)
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) := by
    filter_upwards [hXc, hKc] with ω hx hk
    exact (hd.comp hx).mul hk
  let Ln := fun (n : ℕ) t ω => realAmplitudeClip n (L t ω)
  have hLn (n : ℕ) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind L hLa hLc
    (Ln n) (fun t => (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hLa t))
    (hLc.mono fun _ h => (realAmplitudeClip_continuous n).comp h)
    n (Eventually.of_forall fun ω t => realAmplitudeClip_bound n (L t ω))
    (G n) (hG n).2.2.1 (hG n).2.2.2.2
  refine ⟨hLa, hLc, ?_⟩
  filter_upwards [hLc, hprefix, hformula, ae_all_iff.mpr hLn] with ω hcont hp hfω hloc
  intro T
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    hcont.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hb (t : ℝ≥0) (ht : t ≤ T) : ‖L t ω‖ ≤ (n : ℝ) :=
    (hC t ⟨bot_le, ht⟩).trans (Nat.le_ceil C)
  have he : continuousLocalIto hB ℱ hBa hind L hLa hLc T ω = J T ω :=
    (hloc n T (fun t ht => (realAmplitudeClip_eq_of_bound n _ (hb t ht)).symm)
      T le_rfl).trans (hp T n hb T le_rfl).symm
  rw [he]
  exact hfω T

set_option backward.isDefEq.respectTransparency false in
/-- The continuous local integral of a constant is that constant times the Brownian increment. -/
theorem eq_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (c : ℝ)
    (hK : ∀ᵐ ω ∂P, ∀ t, K t ω = c) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hB ℱ hBa hind K hKa hKc t ω =
      c * (B t ω - B 0 ω) := by
  let J := fun t ω => c * (B t ω - B 0 ω)
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) :=
    hB.cont.mono fun _ hc => continuous_const.mul (hc.sub continuous_const)
  have hJ (T : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun _ _ => c) T ∧
      J T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    let q : PredictableInterval ℱ P :=
      ⟨0, T, bot_le, fun _ => c, stronglyMeasurable_const, memLp_const c⟩
    refine ⟨intervalInputInClosure ℱ P (Finsupp.single q 1), ?_, ?_⟩
    · rw [intervalInputInClosure_val, intervalInputCombination, Finsupp.linearCombination_single,
        one_smul, predictableIntervalLp]
      exact (predictableIntervalFunction_memLp_two q).coeFn_toLp
    · rw [itoTerminalIsometry_on_elementary, predictableIntervalIntegralLp]
      exact (predictable_brownian_step_memLp_two hB.toIsPreBrownianReal ℱ q.start q.stop
        q.coefficient q.measurable q.squareIntegrable (hind q.start q.stop q.ordered)).coeFn_toLp.symm
  have he := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind K hKa hKc
    (fun _ _ => c) (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const)
    ‖c‖₊ (Eventually.of_forall fun _ _ => le_rfl) J hJc hJ
  filter_upwards [hK, he] with ω hk heω
  intro t
  exact heω t (fun r _ => hk r) t le_rfl

end LocalIto
end HuaPickrell
