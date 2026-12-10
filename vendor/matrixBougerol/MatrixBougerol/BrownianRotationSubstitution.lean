module

public import MatrixBougerol.InitiallyKnownItoReversal
public import MatrixBougerol.FiniteDriverItoSums

/-!
# Substitution for an actual Brownian stochastic rotation

The rotated driver is required to be Brownian in the same full filtration,
and its original-integral representation is a genuine canonical equation.
These are conditional calculus inputs, not a Brownian characterization.
Actual common left sums establish the change of integrator.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.InitiallyKnownItoReversal
open MatrixBougerol.FiniteDriverItoSums
open MatrixBougerol.ContinuousLocalItoLocality

namespace MatrixBougerol.BrownianRotationSubstitution

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [Fintype ι]

/-- Bounded continuous integrands have their own genuine terminal L² class. -/
theorem bounded_canonical_terminal
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
      continuousLocalIto hB ℱ hBa hind K hKa hKc T =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  have hK := horizonIntegrand_memLp_two ℱ K hKa hKc C T hKb
  exact ⟨continuousPredictableL2Input ℱ K hKa hKc T hK,
    continuousPredictableL2Input_coeFn ℱ K hKa hKc T hK,
    continuousLocalIto_terminal_of_memLp hB ℱ hBa hind K hKa hKc T hK⟩

/-- Actual integral substitution for a bounded scalar outer integrand.
No distinct-driver independence is needed for the first-order sum limit. -/
theorem bounded_integral_substitution
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (G : ℝ≥0 → Ω → ℝ) (hG : IsBrownianReal G P)
    (hGa : StronglyAdapted ℱ G)
    (hGi : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => G t ω - G s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ a, StronglyAdapted ℱ (K a))
    (hKc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => K a t ω)) (CK : ι → ℝ≥0)
    (hKb : ∀ a, ∀ᵐ ω ∂P, ∀ t, ‖K a t ω‖ ≤ (CK a : ℝ))
    (hGI : ∀ T, (fun ω => G T ω - G 0 ω) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K a) (hKa a) (hKc a) T ω)
    (F : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (CF : ℝ≥0)
    (hFb : ∀ᵐ ω ∂P, ∀ t, ‖F t ω‖ ≤ (CF : ℝ)) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto hG ℱ hGa hGi F hFa hFc T ω =
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => F t ω * K a t ω)
        (fun t => (hFa t).mul (hKa a t))
        ((hFc.and (hKc a)).mono fun _ h => h.1.mul h.2) T ω := by
  let L := fun a t ω => F t ω * K a t ω
  have hLa a : StronglyAdapted ℱ (L a) := fun t => (hFa t).mul (hKa a t)
  have hLc a : ∀ᵐ ω ∂P, Continuous (fun t => L a t ω) :=
    (hFc.and (hKc a)).mono fun _ h => h.1.mul h.2
  have hLb a : ∀ᵐ ω ∂P, ∀ t, ‖L a t ω‖ ≤ ((CF * CK a : ℝ≥0) : ℝ) := by
    filter_upwards [hFb, hKb a] with ω hf hk t
    simpa only [L, norm_mul, NNReal.coe_mul] using
      mul_le_mul (hf t) (hk t) (norm_nonneg _) CF.coe_nonneg
  let I := fun a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K a) (hKa a) (hKc a)
  let J := fun a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (L a) (hLa a) (hLc a)
  have hfixed (T : ℝ≥0) :
      continuousLocalIto hG ℱ hGa hGi F hFa hFc T =ᵐ[P] fun ω => ∑ a, J a T ω := by
    have hz : ∀ᵐ ω ∂P, ∀ s t,
        IntervalIntegrable (fun _r : ℝ => (0 : ℝ)) volume s t :=
      Eventually.of_forall fun _ s t => continuous_const.intervalIntegrable s t
    have heq T : (fun ω => G T ω - G 0 ω -
        ∫ _r in Ioc (0 : ℝ) (T : ℝ), (0 : ℝ)) =ᵐ[P] fun ω => ∑ a, I a T ω := by
      simpa only [integral_zero, sub_zero] using hGI T
    have hright := bounded_finite_driver_weighted_state_sum_tendstoInMeasure B
      (fun a => (hB a).toIsPreBrownianReal) ℱ hBa hind G (fun _ _ => 0) F hGa hz hFa hFc
      K hKa hKc CF CK hFb hKb I J
      (fun a T => bounded_canonical_terminal (hB a) ℱ (hBa a) (hind a)
        (K a) (hKa a) (hKc a) (CK a) (hKb a) T)
      (fun a T => bounded_canonical_terminal (hB a) ℱ (hBa a) (hind a)
        (L a) (hLa a) (hLc a) (CF * CK a) (hLb a) T) heq T
    have hl := bounded_left_tendsto_canonical hG ℱ hGa hGi F hFa hFc CF hFb T
    have hr : TendstoInMeasure P (randomLeftSum G F T) atTop (fun ω => ∑ a, J a T ω) := by
      change TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1),
        F (uniformItoTime T n k) ω *
          (G (uniformItoTime T n (k + 1)) ω - G (uniformItoTime T n k) ω))
        atTop (fun ω => ∑ a, J a T ω)
      simpa only [mul_zero, integral_zero, zero_add] using hright
    exact tendstoInMeasure_ae_unique hl hr
  have hleftc := (continuousLocalIto_spec hG ℱ hGa hGi F hFa hFc).2.1
  have hrightc : ∀ᵐ ω ∂P, Continuous (fun t => ∑ a, J a t ω) := by
    filter_upwards [ae_all_iff.mpr fun a =>
      (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) (L a) (hLa a) (hLc a)).2.1] with ω hω
    exact continuous_finsetSum _ fun a _ => hω a
  exact continuous_process_indistinguishable _ _ hleftc hrightc hfixed

/-- The outer integrand can be arbitrary continuous adapted: compact-prefix
locality removes the deterministic amplitude bound from the previous result. -/
theorem integral_substitution
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (G : ℝ≥0 → Ω → ℝ) (hG : IsBrownianReal G P)
    (hGa : StronglyAdapted ℱ G)
    (hGi : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => G t ω - G s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ a, StronglyAdapted ℱ (K a))
    (hKc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => K a t ω)) (CK : ι → ℝ≥0)
    (hKb : ∀ a, ∀ᵐ ω ∂P, ∀ t, ‖K a t ω‖ ≤ (CK a : ℝ))
    (hGI : ∀ T, (fun ω => G T ω - G 0 ω) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K a) (hKa a) (hKc a) T ω)
    (F : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto hG ℱ hGa hGi F hFa hFc T ω =
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => F t ω * K a t ω)
        (fun t => (hFa t).mul (hKa a t))
        ((hFc.and (hKc a)).mono fun _ h => h.1.mul h.2) T ω := by
  let Fn := fun (n : ℕ) t ω => realAmplitudeClip n (F t ω)
  have hna n : StronglyAdapted ℱ (Fn n) :=
    fun t => (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hFa t)
  have hnc n : ∀ᵐ ω ∂P, Continuous (fun t => Fn n t ω) :=
    hFc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hnb n : ∀ᵐ ω ∂P, ∀ t, ‖Fn n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound n (F t ω)
  have hb n := bounded_integral_substitution B hB ℱ hBa hind G hG hGa hGi K hKa hKc CK hKb
    hGI (Fn n) (hna n) (hnc n) n (hnb n)
  have hl n := continuousLocalIto_prefix_locality hG ℱ hGa hGi
    F (Fn n) hFa (hna n) hFc (hnc n)
  have hr n a := continuousLocalIto_prefix_locality (hB a) ℱ (hBa a) (hind a)
    (fun t ω => F t ω * K a t ω) (fun t ω => Fn n t ω * K a t ω)
    (fun t => (hFa t).mul (hKa a t)) (fun t => (hna n t).mul (hKa a t))
    ((hFc.and (hKc a)).mono fun _ h => h.1.mul h.2)
    (((hnc n).and (hKc a)).mono fun _ h => h.1.mul h.2)
  filter_upwards [hFc, ae_all_iff.mpr hb, ae_all_iff.mpr hl,
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hr n)] with ω hc hbω hlω hrω
  intro T
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    hc.continuousOn
  let n : ℕ := ⌈D⌉₊
  have hprefix s (hs : s ≤ T) : F s ω = Fn n s ω :=
    (realAmplitudeClip_eq_of_bound n _ ((hD s ⟨bot_le, hs⟩).trans (Nat.le_ceil D))).symm
  calc
    _ = continuousLocalIto hG ℱ hGa hGi (Fn n) (hna n) (hnc n) T ω :=
      hlω n T hprefix T le_rfl
    _ = _ := hbω n T
    _ = _ := Finset.sum_congr rfl fun a _ =>
      (hrω n a T (fun s hs => congrArg (fun z : ℝ => z * K a s ω) (hprefix s hs)) T le_rfl).symm

end MatrixBougerol.BrownianRotationSubstitution
