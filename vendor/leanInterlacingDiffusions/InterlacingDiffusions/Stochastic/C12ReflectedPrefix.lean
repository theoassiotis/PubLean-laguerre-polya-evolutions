module

public import InterlacingDiffusions.Stochastic.C12ReflectedPrefixData
public import InterlacingDiffusions.Stochastic.TimeDependentItoC12Canonical
public import InterlacingDiffusions.Analysis.C12Cutoff
import Mathlib.Tactic

/-! Restricted-contact cancellation and stopped means for actual reflected
C¹,² tests. Formula adapters keep the stochastic-integral obligation explicit. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The separate time/spatial generator, with supplied drift and noise. -/
def c12PrefixGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (a K : ι → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  J.time t x + (∑ i, J.partial i t x * a i) +
    (1 / 2 : ℝ) * ∑ i, J.secondPartial i i t x * K i ^ 2

/-- The split formula at one common event for all terminal times. -/
def C12PrefixFormula {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → (ι → ℝ) → ℝ) (J : Analysis.C12Jets F)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (I : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0, F T (X T ω) - F 0 (X 0 ω) =
    (∑ i, I i T ω) + c12TimeIntegral J X T ω +
    (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), J.partial i r.toNNReal (X r.toNNReal ω) * a r.toNNReal ω i) +
    (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, J.partial i t (X t ω) ∂(kL i ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) T, J.partial i t (X t ω) ∂(kU i ω).measure))) +
    (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      J.secondPartial i i r.toNNReal (X r.toNNReal ω) * K r.toNNReal ω i ^ 2)

private theorem integral_c12PrefixGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (X : ℝ≥0 → ι → ℝ) (hX : Continuous X) (a K : ℝ≥0 → ι → ℝ)
    (ha : ∀ i s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal i) volume s t)
    (hK : ∀ i, Continuous (fun t => K t i)) (T : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), c12PrefixGenerator J (a r.toNNReal) (K r.toNNReal) r.toNNReal (X r.toNNReal)) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), J.time r.toNNReal (X r.toNNReal)) +
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), J.partial i r.toNNReal (X r.toNNReal) * a r.toNNReal i) +
      (1 / 2 : ℝ) * ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), J.secondPartial i i r.toNNReal (X r.toNNReal) * K r.toNNReal i ^ 2 := by
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let D : ℝ → ℝ := fun r => J.time r.toNNReal (X r.toNNReal)
  let A : ι → ℝ → ℝ := fun i r => J.partial i r.toNNReal (X r.toNNReal) * a r.toNNReal i
  let Q : ι → ℝ → ℝ := fun i r => J.secondPartial i i r.toNNReal (X r.toNNReal) * K r.toNNReal i ^ 2
  have hV : Continuous (fun t : ℝ≥0 => ((t : ℝ), X t)) := NNReal.continuous_coe.prodMk hX
  have hD : Integrable D μ :=
    (((J.continuous_time.comp hV).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hA (i) : Integrable (A i) μ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    exact (ha i 0 T).continuousOn_mul
      (((J.continuous_partial i).comp hV).comp continuous_real_toNNReal).continuousOn
  have hQ (i) : Integrable (Q i) μ :=
    (((((J.continuous_secondPartial i i).comp hV).mul ((hK i).pow 2)).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hAs := integrable_finsetSum Finset.univ (fun i _ => hA i)
  have hQs := integrable_finsetSum Finset.univ (fun i _ => hQ i)
  change (∫ r, (D r + ∑ i, A i r) + (1 / 2 : ℝ) * ∑ i, Q i r ∂μ) = _
  have ho := integral_add (hD.add hAs) (hQs.const_mul (1 / 2 : ℝ))
  have hi := integral_add hD hAs
  simp only [Pi.add_apply] at ho hi
  rw [ho, hi, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hA i),
    integral_finsetSum Finset.univ (fun i _ => hQ i)]

/-- Actual Stieltjes contact is needed only before cutoff. The backward equation
is likewise imposed only on that prefix. This is a formula-to-prefix adapter. -/
theorem c12_reflected_prefix_backward_of_formula {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (I : ι → ℝ≥0 → Ω → ℝ)
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hformula : C12PrefixFormula P F J X a K kL kU I)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i))
    (cutoff : Ω → ℝ≥0) (l u : ℝ≥0 → Ω → ι → ℝ)
    (hcL : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL i ω).measure.restrict (Iic (cutoff ω)), X t ω i = l t ω i)
    (hcU : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU i ω).measure.restrict (Iic (cutoff ω)), X t ω i = u t ω i)
    (hnL : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i, X t ω i = l t ω i → J.partial i t (X t ω) = 0)
    (hnU : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i, X t ω i = u t ω i → J.partial i t (X t ω) = 0)
    (hgen : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, c12PrefixGenerator J (a t ω) (K t ω) t (X t ω) = 0) :
    ∀ᵐ ω ∂P, ∀ T ≤ cutoff ω, F T (X T ω) - F 0 (X 0 ω) = ∑ i, I i T ω := by
  filter_upwards [hformula, hXc, ae_all_iff.mpr ha, ae_all_iff.mpr hKc,
    ae_all_iff.mpr hcL, ae_all_iff.mpr hcU, hnL, hnU, hgen]
    with ω hf hX haω hK hcLω hcUω hnLω hnUω hg T hT
  have hL (i) := Reflection.integral_Icc_eq_zero_of_prefix_contact _
    (fun t => X t ω i) (fun t => l t ω i) (fun t => J.partial i t (X t ω))
    (cutoff ω) T hT (hcLω i) (fun t ht => hnLω t ht i)
  have hU (i) := Reflection.integral_Icc_eq_zero_of_prefix_contact _
    (fun t => X t ω i) (fun t => u t ω i) (fun t => J.partial i t (X t ω))
    (cutoff ω) T hT (hcUω i) (fun t ht => hnUω t ht i)
  have hi := integral_c12PrefixGenerator J (fun t => X t ω) hX
    (fun t => a t ω) (fun t => K t ω) haω hK T
  have hz : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      c12PrefixGenerator J (a r.toNNReal ω) (K r.toNNReal ω) r.toNNReal (X r.toNNReal ω)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    exact hg r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hT)
  have hc := hi.symm.trans hz
  have hfT := hf T
  simp only [hL, hU, sub_self, Finset.sum_const_zero, add_zero] at hfT
  change _ + _ + _ = 0 at hc
  change _ = _ + _ + _ + _ at hfT
  simp only [c12TimeIntegral, c12TimeWeight] at hfT
  linarith only [hc, hfT]

section ActualPrefix
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
  {σ b : ι → ℝ → ℝ} {lower upper : ι → Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    (σ i) (b i) (lower i) (upper i) cutoff)
  {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
  (C₁ C₂ : ℝ≥0)
  (hb₁ : ∀ t x i, ‖J.partial i t x‖ ≤ (C₁ : ℝ))
  (hb₂ : ∀ t x i j, ‖J.secondPartial i j t x‖ ≤ (C₂ : ℝ))
  (hnL : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i,
    (S i).path t ω = lower i ω t → J.partial i t (fun j => (S j).path t ω) = 0)
  (hnU : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i,
    (S i).path t ω = upper i ω t → J.partial i t (fun j => (S j).path t ω) = 0)
  (hgen : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω,
    c12PrefixGenerator J (fun i => b i ((S i).path t ω))
      (fun i => σ i ((S i).path t ω)) t (fun i => (S i).path t ω) = 0)

include hcross hjoint C₁ C₂ hb₁ hb₂ hnL hnU hgen in
/-- Actual reflected C¹,² backward representation from the prefix-only SDE.
No post-cutoff original-coefficient equation or global contact is assumed. -/
theorem reflectedPrefix_c12_backward_canonical :
    ∀ᵐ ω ∂P, ∀ T ≤ cutoff ω,
      F T (fun i => (S i).path T ω) - F 0 (fun i => (S i).path 0 ω) =
        ∑ i, c12PrefixCanonicalIto B hB ℱ hBa hind J (reflectedPrefixAuxiliaryState S)
          (fun t ω i => (S i).noise t ω) (reflectedPrefixAuxiliaryState_adapted S)
          (reflectedPrefixAuxiliaryState_continuous S) (fun i => (S i).noise_adapted)
          (fun i => (S i).noise_continuous) i T ω := by
  let X := reflectedPrefixAuxiliaryState S
  let a : ℝ≥0 → Ω → ι → ℝ := fun t ω i => (S i).drift t ω
  let K : ℝ≥0 → Ω → ι → ℝ := fun t ω i => (S i).noise t ω
  have hXa := reflectedPrefixAuxiliaryState_adapted S
  have hXc := reflectedPrefixAuxiliaryState_continuous S
  have hKa (i) := (S i).noise_adapted
  have hKc (i) := (S i).noise_continuous
  have hf : C12PrefixFormula P F J X a K
      (fun i => (S i).lowerPush) (fun i => (S i).upperPush)
      (c12PrefixCanonicalIto B hB ℱ hBa hind J X K hXa hXc hKa hKc) := by
    exact timeDependent_ito_C12_finiteVariation_continuous B hB ℱ hBa hind hcross hjoint
        X a K hXa hXc (fun i => (S i).drift_integrable) hKa hKc
        (fun i => (S i).lowerPush) (fun i => (S i).upperPush)
        (fun i => (S i).continuous_lower) (fun i => (S i).continuous_upper)
        (reflectedPrefixAuxiliaryState_integral_equation S) F J C₁ C₂ hb₁ hb₂
  have hnL' : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i,
      X t ω i = lower i ω t → J.partial i t (X t ω) = 0 := by
    filter_upwards [reflectedPrefixAuxiliaryState_prefix S, hnL] with ω hx hn t ht i hc
    change ∀ t ≤ cutoff ω, X t ω = _ at hx
    rw [hx t ht] at hc ⊢
    exact hn t ht i hc
  have hnU' : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i,
      X t ω i = upper i ω t → J.partial i t (X t ω) = 0 := by
    filter_upwards [reflectedPrefixAuxiliaryState_prefix S, hnU] with ω hx hn t ht i hc
    change ∀ t ≤ cutoff ω, X t ω = _ at hx
    rw [hx t ht] at hc ⊢
    exact hn t ht i hc
  have hg' : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω,
      c12PrefixGenerator J (a t ω) (K t ω) t (X t ω) = 0 := by
    filter_upwards [reflectedPrefixAuxiliaryState_prefix S,
      reflectedPrefixAuxiliaryState_coefficients S, hgen] with ω hx hc hg t ht
    have heA : a t ω = fun i => b i ((S i).path t ω) := by
      funext i
      exact ((hc t ht i).2).trans (congrArg (b i) (congrFun (hx t ht) i))
    have heK : K t ω = fun i => σ i ((S i).path t ω) := by
      funext i
      exact ((hc t ht i).1).trans (congrArg (σ i) (congrFun (hx t ht) i))
    change ∀ t ≤ cutoff ω, X t ω = _ at hx
    rw [heA, heK, hx t ht]
    exact hg t ht
  have hr := c12_reflected_prefix_backward_of_formula J X a K _
    (fun i => (S i).lowerPush) (fun i => (S i).upperPush) hf hXc
    (fun i => (S i).drift_integrable) hKc cutoff
    (fun t ω i => lower i ω t) (fun t ω i => upper i ω t)
    (reflectedPrefixAuxiliaryState_lower_contact S) (reflectedPrefixAuxiliaryState_upper_contact S)
    hnL' hnU' hg'
  filter_upwards [hr, reflectedPrefixAuxiliaryState_prefix S,
    reflectedPrefixAuxiliaryState_zero S] with ω hrω hx hz T hT
  have h := hrω T hT
  change ∀ t ≤ cutoff ω, X t ω = _ at hx
  change X 0 ω = _ at hz
  rw [hx T hT, hz] at h
  exact h

include hcross hjoint C₁ C₂ hb₁ hb₂ hnL hnU hgen in
/-- A genuine bounded stopping time inside the original SDE cutoff gives an
integrable, zero-mean backward test increment. Trace and coefficient bounds
are required only before that stopping time. -/
theorem reflectedPrefix_c12_bounded_stopping_mean
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (hcut : ∀ᵐ ω ∂P, ρ ω ≤ cutoff ω)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (N : ι → ℝ≥0)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ((s : ℝ), fun i => (S i).path s ω) ∈ C)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖σ i ((S i).path s ω)‖ ≤ (N i : ℝ)) :
    Integrable (fun ω => F (ρ ω) (fun i => (S i).path (ρ ω) ω) -
      F 0 (fun i => (S i).path 0 ω)) P ∧
      (∫ ω, F (ρ ω) (fun i => (S i).path (ρ ω) ω) -
        F 0 (fun i => (S i).path 0 ω) ∂P) = 0 := by
  have hr := reflectedPrefix_c12_backward_canonical B hB ℱ hBa hind hcross hjoint
    S J C₁ C₂ hb₁ hb₂ hnL hnU hgen
  have htrace' : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω,
      ((s : ℝ), reflectedPrefixAuxiliaryState S s ω) ∈ C := by
    filter_upwards [reflectedPrefixAuxiliaryState_prefix S, hcut, htrace] with ω hx hc ht s hs
    rw [hx s (hs.trans hc)]
    exact ht s hs
  have hnoise' (i) : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖(S i).noise s ω‖ ≤ (N i : ℝ) := by
    filter_upwards [(S i).noise_prefix, hcut, hnoise i] with ω he hc hn s hs
    rw [he s (hs.trans hc)]
    exact hn s hs
  have hm := c12_compact_bounded_stopping_sum_mean B hB ℱ hBa hind J
    (reflectedPrefixAuxiliaryState S) (fun t ω i => (S i).noise t ω)
    (reflectedPrefixAuxiliaryState_adapted S) (reflectedPrefixAuxiliaryState_continuous S)
    (fun i => (S i).noise_adapted) (fun i => (S i).noise_continuous)
    ρ hρ T hT C hC N htrace' hnoise'
  have heq := (hr.and hcut).mono fun ω h => h.1 (ρ ω) h.2
  exact ⟨hm.1.congr (Filter.EventuallyEq.symm heq), (integral_congr_ae heq).trans hm.2⟩

include hcross hjoint C₁ C₂ hb₁ hb₂ hnL hnU hgen in
/-- Raw closed-exit prefixes use the checked canonical stopped-mean theorem;
no raw-clock stopping-time assumption is introduced. -/
theorem reflectedPrefix_c12_closed_exit_mean
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ cutoff ω)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (N : ι → ℝ≥0)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω),
      ((s : ℝ), fun i => (S i).path s ω) ∈ C)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω),
      ‖σ i ((S i).path s ω)‖ ≤ (N i : ℝ)) :
    Integrable (fun ω => F (min t (boundedClosedExitTime q T ω))
      (fun i => (S i).path (min t (boundedClosedExitTime q T ω)) ω) -
      F 0 (fun i => (S i).path 0 ω)) P ∧
      (∫ ω, F (min t (boundedClosedExitTime q T ω))
        (fun i => (S i).path (min t (boundedClosedExitTime q T ω)) ω) -
        F 0 (fun i => (S i).path 0 ω) ∂P) = 0 := by
  have hr := reflectedPrefix_c12_backward_canonical B hB ℱ hBa hind hcross hjoint
    S J C₁ C₂ hb₁ hb₂ hnL hnU hgen
  have htrace' : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω),
      ((s : ℝ), reflectedPrefixAuxiliaryState S s ω) ∈ C := by
    filter_upwards [reflectedPrefixAuxiliaryState_prefix S, hcut, htrace] with ω hx hc ht s hs
    rw [hx s (hs.trans hc)]
    exact ht s hs
  have hnoise' (i) : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω),
      ‖(S i).noise s ω‖ ≤ (N i : ℝ) := by
    filter_upwards [(S i).noise_prefix, hcut, hnoise i] with ω he hc hn s hs
    rw [he s (hs.trans hc)]
    exact hn s hs
  have hm := c12_compact_closed_exit_sum_mean B hB ℱ hBa hind J
    (reflectedPrefixAuxiliaryState S) (fun t ω i => (S i).noise t ω)
    (reflectedPrefixAuxiliaryState_adapted S) (reflectedPrefixAuxiliaryState_continuous S)
    (fun i => (S i).noise_adapted) (fun i => (S i).noise_continuous)
    q hqa hqc T t ht C hC N htrace' hnoise'
  have heq := (hr.and hcut).mono fun ω h => h.1 (min t (boundedClosedExitTime q T ω)) h.2
  exact ⟨hm.1.congr (Filter.EventuallyEq.symm heq), (integral_congr_ae heq).trans hm.2⟩

end ActualPrefix
/-- The separate local generator, without any mixed or second time jet. -/
def c12OnPrefixGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ℝ × (ι → ℝ))} {F : ℝ → (ι → ℝ) → ℝ}
    (J : Analysis.C12JetsOn U F) (a K : ι → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  J.time t x + (∑ i, J.partial i t x * a i) +
    (1 / 2 : ℝ) * ∑ i, J.secondPartial i i t x * K i ^ 2

section LocalPrefix
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
  {σ b : ι → ℝ → ℝ} {lower upper : ι → Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    (σ i) (b i) (lower i) (upper i) cutoff)
  {U : Set (ℝ × (ι → ℝ))} {F : ℝ → (ι → ℝ) → ℝ}
  (J : Analysis.C12JetsOn U F) (hU : IsOpen U)
  (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (hCU : C ⊆ U)
  (htrace : ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ((s : ℝ), fun i => (S i).path s ω) ∈ C)
  (hnL : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i,
    (S i).path t ω = lower i ω t → J.partial i t (fun j => (S j).path t ω) = 0)
  (hnU : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i,
    (S i).path t ω = upper i ω t → J.partial i t (fun j => (S j).path t ω) = 0)
  (hgen : ∀ᵐ ω ∂P, ∀ t ≤ cutoff ω,
    c12OnPrefixGenerator J (fun i => b i ((S i).path t ω))
      (fun i => σ i ((S i).path t ω)) t (fun i => (S i).path t ω) = 0)

include hU hC hCU htrace hnL hnU hgen in
private theorem localPrefix_extension :
    ∃ (G : ℝ → (ι → ℝ) → ℝ) (L : Analysis.C12Jets G) (D₁ D₂ : ℝ≥0),
      (∀ t x i, ‖L.partial i t x‖ ≤ (D₁ : ℝ)) ∧
      (∀ t x i j, ‖L.secondPartial i j t x‖ ≤ (D₂ : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i,
        (S i).path t ω = lower i ω t → L.partial i t (fun j => (S j).path t ω) = 0) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ cutoff ω, ∀ i,
        (S i).path t ω = upper i ω t → L.partial i t (fun j => (S j).path t ω) = 0) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ cutoff ω,
        c12PrefixGenerator L (fun i => b i ((S i).path t ω))
          (fun i => σ i ((S i).path t ω)) t (fun i => (S i).path t ω) = 0) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ cutoff ω,
        G t (fun i => (S i).path t ω) = F t (fun i => (S i).path t ω)) := by
  obtain ⟨E⟩ := J.exists_extension hU hC hCU
  obtain ⟨D₁,D₂,hd₁,hd₂⟩ := E.bounded_partials
  have he (z : ℝ × (ι → ℝ)) (hz : z ∈ C) :
      E.jets.time z.1 z.2 = J.time z.1 z.2 ∧
      (∀ i, E.jets.partial i z.1 z.2 = J.partial i z.1 z.2) ∧
      (∀ i j, E.jets.secondPartial i j z.1 z.2 = J.secondPartial i j z.1 z.2) := by
    have hm := E.subset_neighborhood hz
    refine ⟨E.eqOn_time hm, ?_, ?_⟩
    · intro i
      exact congrArg (fun f : (ι → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) (E.eqOn_space hm)
    · intro i j
      exact congrArg (fun f : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) =>
        f (Pi.single i 1) (Pi.single j 1)) (E.eqOn_hessian hm)
  refine ⟨E.value,E.jets,D₁,D₂,hd₁,hd₂,?_,?_,?_,?_⟩
  · filter_upwards [htrace,hnL] with ω ht hn t hT i hc
    rw [(he _ (ht t hT)).2.1 i]
    exact hn t hT i hc
  · filter_upwards [htrace,hnU] with ω ht hn t hT i hc
    rw [(he _ (ht t hT)).2.1 i]
    exact hn t hT i hc
  · filter_upwards [htrace,hgen] with ω ht hg t hT
    obtain ⟨h0,h1,h2⟩ := he _ (ht t hT)
    simpa only [c12PrefixGenerator,c12OnPrefixGenerator,h0,h1,h2] using hg t hT
  · filter_upwards [htrace] with ω ht t hT
    exact E.eqOn_value (E.subset_neighborhood (ht t hT))

include hcross hjoint hU hC hCU htrace hnL hnU hgen in
/-- Source-local C¹,² backward Neumann tests at genuine bounded stopping times.
The actual prefix trace lies in a deterministic compact subset of the open
jet domain; no global regularity of the original test is assumed. -/
theorem reflectedPrefix_c12_local_bounded_stopping_mean
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (hcut : ∀ᵐ ω ∂P, ρ ω ≤ cutoff ω)
    (N : ι → ℝ≥0)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ‖σ i ((S i).path s ω)‖ ≤ (N i : ℝ)) :
    Integrable (fun ω => F (ρ ω) (fun i => (S i).path (ρ ω) ω) -
      F 0 (fun i => (S i).path 0 ω)) P ∧
      (∫ ω, F (ρ ω) (fun i => (S i).path (ρ ω) ω) -
        F 0 (fun i => (S i).path 0 ω) ∂P) = 0 := by
  obtain ⟨G,L,D₁,D₂,hd₁,hd₂,hnL',hnU',hgen',he⟩ :=
    localPrefix_extension B hB ℱ hBa hind S J hU C hC hCU htrace hnL hnU hgen
  have hm := reflectedPrefix_c12_bounded_stopping_mean B hB ℱ hBa hind hcross hjoint
    S L D₁ D₂ hd₁ hd₂ hnL' hnU' hgen' ρ hρ T hT hcut C hC N
    ((htrace.and hcut).mono fun ω h s hs => h.1 s (hs.trans h.2))
    (fun i => ((hnoise i).and hcut).mono fun ω h s hs => h.1 s (hs.trans h.2))
  have heq : (fun ω => G (ρ ω) (fun i => (S i).path (ρ ω) ω) -
      G 0 (fun i => (S i).path 0 ω)) =ᵐ[P]
      (fun ω => F (ρ ω) (fun i => (S i).path (ρ ω) ω) -
      F 0 (fun i => (S i).path 0 ω)) := by
    filter_upwards [he,hcut] with ω heω hc
    simpa using congrArg₂ (fun x y : ℝ => x - y) (heω (ρ ω) hc) (heω 0 (bot_le))
  exact ⟨hm.1.congr heq, (integral_congr_ae heq).symm.trans hm.2⟩

include hcross hjoint hU hC hCU htrace hnL hnU hgen in
/-- Source-local C¹,² backward Neumann tests at raw closed-exit prefixes,
using the genuine checked canonical stopped mean. -/
theorem reflectedPrefix_c12_local_closed_exit_mean
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ cutoff ω)
    (N : ι → ℝ≥0)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ cutoff ω, ‖σ i ((S i).path s ω)‖ ≤ (N i : ℝ)) :
    Integrable (fun ω => F (min t (boundedClosedExitTime q T ω))
      (fun i => (S i).path (min t (boundedClosedExitTime q T ω)) ω) -
      F 0 (fun i => (S i).path 0 ω)) P ∧
      (∫ ω, F (min t (boundedClosedExitTime q T ω))
        (fun i => (S i).path (min t (boundedClosedExitTime q T ω)) ω) -
        F 0 (fun i => (S i).path 0 ω) ∂P) = 0 := by
  obtain ⟨G,L,D₁,D₂,hd₁,hd₂,hnL',hnU',hgen',he⟩ :=
    localPrefix_extension B hB ℱ hBa hind S J hU C hC hCU htrace hnL hnU hgen
  have hm := reflectedPrefix_c12_closed_exit_mean B hB ℱ hBa hind hcross hjoint
    S L D₁ D₂ hd₁ hd₂ hnL' hnU' hgen' q hqa hqc T t ht hcut C hC N
    ((htrace.and hcut).mono fun ω h s hs => h.1 s (hs.trans h.2))
    (fun i => ((hnoise i).and hcut).mono fun ω h s hs => h.1 s (hs.trans h.2))
  have heq : (fun ω => G (min t (boundedClosedExitTime q T ω))
      (fun i => (S i).path (min t (boundedClosedExitTime q T ω)) ω) -
      G 0 (fun i => (S i).path 0 ω)) =ᵐ[P]
      (fun ω => F (min t (boundedClosedExitTime q T ω))
      (fun i => (S i).path (min t (boundedClosedExitTime q T ω)) ω) -
      F 0 (fun i => (S i).path 0 ω)) := by
    filter_upwards [he,hcut] with ω heω hc
    simpa using congrArg₂ (fun x y : ℝ => x - y) (heω _ hc) (heω 0 (bot_le))
  exact ⟨hm.1.congr heq, (integral_congr_ae heq).symm.trans hm.2⟩

end LocalPrefix

end InterlacingDiffusions.Stochastic
