module

public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension
public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
public import InterlacingDiffusions.Reflection.BoundaryIntegral
public import InterlacingDiffusions.Analysis.C12Jets
import Mathlib.Tactic

/-! Actual finite-coordinate continuation of reflected prefix equations.
The auxiliary states use the supplied integrands and the actual regulators;
no original-coefficient equation or contact statement is imposed after cutoff. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Reflection

/-- Restricted contact suffices for the original Stieltjes integral up to any
terminal time within the contact prefix. -/
theorem integral_Icc_eq_zero_of_prefix_contact (μ : Measure ℝ≥0)
    (X l g : ℝ≥0 → ℝ) (q T : ℝ≥0) (hT : T ≤ q)
    (hc : ∀ᵐ t ∂μ.restrict (Iic q), X t = l t)
    (hg : ∀ t ≤ q, X t = l t → g t = 0) :
    (∫ t in Icc 0 T, g t ∂μ) = 0 := by
  have hc' : ∀ᵐ t ∂μ.restrict (Icc 0 T), X t = l t :=
    ae_mono (Measure.restrict_mono (fun _ ht => ht.2.trans hT) le_rfl) hc
  have hz : g =ᵐ[μ.restrict (Icc 0 T)] 0 := by
    filter_upwards [hc', ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact hg t (hmem.2.trans hT) ht
  rw [integral_congr_ae hz]
  simp

end InterlacingDiffusions.Reflection
namespace InterlacingDiffusions.Stochastic

section FinitePrefix
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ι → ℝ → ℝ} {lower upper : ι → Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    (σ i) (b i) (lower i) (upper i) cutoff)

/-- The finite product of the actual scalar auxiliary continuations. -/
def reflectedPrefixAuxiliaryState : ℝ≥0 → Ω → ι → ℝ :=
  fun t ω i => (S i).auxiliaryPath t ω

theorem reflectedPrefixAuxiliaryState_adapted :
    StronglyAdapted ℱ (reflectedPrefixAuxiliaryState S) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => ((S i).auxiliaryPath_adapted t).measurable).stronglyMeasurable

theorem reflectedPrefixAuxiliaryState_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t => reflectedPrefixAuxiliaryState S t ω) := by
  filter_upwards [ae_all_iff.mpr (fun i => (S i).auxiliaryPath_continuous)] with ω h
  exact continuous_pi h

/-- One common event carries all coordinates and all prefix times. -/
theorem reflectedPrefixAuxiliaryState_prefix :
    ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω →
      reflectedPrefixAuxiliaryState S t ω = fun i => (S i).path t ω := by
  filter_upwards [ae_all_iff.mpr (fun i => (S i).auxiliaryPath_prefix)] with ω h t ht
  exact funext fun i => h i t ht

theorem reflectedPrefixAuxiliaryState_zero :
    reflectedPrefixAuxiliaryState S 0 =ᵐ[P] fun ω i => (S i).path 0 ω := by
  filter_upwards [ae_all_iff.mpr (fun i => (S i).auxiliaryPath_zero)] with ω h
  exact funext h

omit [Fintype ι] in
/-- The continued state has the canonical original-integrand equation at every
terminal horizon. Its coefficients are not asserted to be state functions after cutoff. -/
theorem reflectedPrefixAuxiliaryState_integral_equation (i : ι) (T : ℝ≥0) :
    (fun ω => reflectedPrefixAuxiliaryState S T ω i - reflectedPrefixAuxiliaryState S 0 ω i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), (S i).drift r.toNNReal ω) -
      ((S i).lowerPush ω T - (S i).upperPush ω T)) =ᵐ[P]
      continuousLocalIto (hB i) ℱ (hBa i) (hind i) (S i).noise
        (S i).noise_adapted (S i).noise_continuous T :=
  (S i).toPrefixSolution.integral_equation T

/-- Supplied coefficients equal the actual state coefficients on the common prefix. -/
theorem reflectedPrefixAuxiliaryState_coefficients :
    ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → ∀ i,
      (S i).noise t ω = σ i (reflectedPrefixAuxiliaryState S t ω i) ∧
      (S i).drift t ω = b i (reflectedPrefixAuxiliaryState S t ω i) := by
  filter_upwards [ae_all_iff.mpr (fun i => (S i).toPrefixSolution.noise_prefix),
    ae_all_iff.mpr (fun i => (S i).toPrefixSolution.drift_prefix)] with ω hn hd t ht i
  exact ⟨hn i t ht, hd i t ht⟩

omit [Fintype ι] in
/-- Actual restricted lower contact for the continued state. -/
theorem reflectedPrefixAuxiliaryState_lower_contact (i : ι) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂((S i).lowerPush ω).measure.restrict (Iic (cutoff ω)),
      reflectedPrefixAuxiliaryState S t ω i = lower i ω t :=
  (S i).toPrefixSolution.lower_contact

omit [Fintype ι] in
/-- Actual restricted upper contact for the continued state. -/
theorem reflectedPrefixAuxiliaryState_upper_contact (i : ι) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂((S i).upperPush ω).measure.restrict (Iic (cutoff ω)),
      reflectedPrefixAuxiliaryState S t ω i = upper i ω t :=
  (S i).toPrefixSolution.upper_contact

end FinitePrefix

/-- Continuous spatial jets are bounded on any deterministic compact time/space carrier. -/
theorem c12_compact_partial_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) :
    ∃ D : ι → ℝ≥0, ∀ i z, z ∈ C → ‖J.partial i z.1 z.2‖ ≤ (D i : ℝ) := by
  have hb (i : ι) := hC.exists_bound_of_continuousOn (J.continuous_partial i).continuousOn
  choose D hD using hb
  exact ⟨fun i => ⟨max (D i) 0, le_max_right _ _⟩,
    fun i z hz => (hD i z hz).trans (le_max_left _ _)⟩

/-- Actual derivative-weighted noise has a deterministic bound before the cutoff
when the actual trace lies in a compact carrier and noise is bounded there. -/
theorem c12_exists_compact_weight_bounds {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (X K : ℝ≥0 → Ω → ι → ℝ) (ρ : Ω → ℝ≥0)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (N : ι → ℝ≥0)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ((s : ℝ), X s ω) ∈ C)
    (hK : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖K s ω i‖ ≤ (N i : ℝ)) :
    ∃ D : ι → ℝ≥0, ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ ρ ω,
      ‖J.partial i s (X s ω) * K s ω i‖ ≤ (D i : ℝ) := by
  obtain ⟨D, hD⟩ := c12_compact_partial_bounds J C hC
  refine ⟨fun i => D i * N i, ?_⟩
  intro i
  filter_upwards [hX, hK i] with ω hXω hKω s hs
  simpa only [norm_mul, NNReal.coe_mul] using
    mul_le_mul (hD i _ (hXω s hs)) (hKω s hs) (norm_nonneg _) (D i).coe_nonneg

/-- The actual spatial derivative times the supplied noise. -/
def c12PrefixNoiseWeight {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (X K : ℝ≥0 → Ω → ι → ℝ) (i : ι) : ℝ≥0 → Ω → ℝ :=
  fun t ω => J.partial i (t : ℝ) (X t ω) * K t ω i

theorem c12PrefixNoiseWeight_adapted {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (ℱ : Filtration ℝ≥0 mΩ)
    {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (X K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i)) (i : ι) :
    StronglyAdapted ℱ (c12PrefixNoiseWeight J X K i) := by
  intro t
  exact ((J.continuous_partial i).comp_stronglyMeasurable
    (stronglyMeasurable_const.prodMk (hXa t))).mul (hKa i t)

theorem c12PrefixNoiseWeight_continuous {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (X K : ℝ≥0 → Ω → ι → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (i : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => c12PrefixNoiseWeight J X K i t ω) := by
  filter_upwards [hXc, hKc i] with ω hXω hKω
  exact ((J.continuous_partial i).comp (NNReal.continuous_coe.prodMk hXω)).mul hKω

section CanonicalMeans
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  {F : ℝ → (ι → ℝ) → ℝ} (J : Analysis.C12Jets F)
  (X K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
  (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
  (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i))

/-- Actual canonical local Itô integral of the evaluated spatial jet times noise. -/
def c12PrefixCanonicalIto (i : ι) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB i) ℱ (hBa i) (hind i) (c12PrefixNoiseWeight J X K i)
    (c12PrefixNoiseWeight_adapted ℱ J X K hXa hKa i)
    (c12PrefixNoiseWeight_continuous J X K hXc hKc i)

/-- Actual compact-carrier canonical integral sums have zero mean at a genuine
bounded stopping time. Bounds concern only the actual prefix. -/
theorem c12_compact_bounded_stopping_sum_mean
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (N : ι → ℝ≥0)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ((s : ℝ), X s ω) ∈ C)
    (hK : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖K s ω i‖ ≤ (N i : ℝ)) :
    Integrable (fun ω => ∑ i, c12PrefixCanonicalIto B hB ℱ hBa hind J X K hXa hXc hKa hKc i (ρ ω) ω) P ∧
      (∫ ω, ∑ i, c12PrefixCanonicalIto B hB ℱ hBa hind J X K hXa hXc hKa hKc i (ρ ω) ω ∂P) = 0 := by
  obtain ⟨D, hD⟩ := c12_exists_compact_weight_bounds J X K ρ C hC N hX hK
  have hm (i) := continuousLocalIto_bounded_stopping_mean (hB i) ℱ (hBa i) (hind i)
    (c12PrefixNoiseWeight J X K i) (c12PrefixNoiseWeight_adapted ℱ J X K hXa hKa i)
    (c12PrefixNoiseWeight_continuous J X K hXc hKc i) ρ hρ T hT (D i) (hD i)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => (hm i).1), ?_⟩
  simp only [c12PrefixCanonicalIto]
  rw [integral_finsetSum Finset.univ (fun i _ => (hm i).1)]
  exact Finset.sum_eq_zero fun i _ => (hm i).2

/-- A raw closed-exit cut uses its checked martingale mean, with no assertion
that the raw clock itself is a stopping time. -/
theorem c12_compact_closed_exit_sum_mean
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (N : ι → ℝ≥0)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), ((s : ℝ), X s ω) ∈ C)
    (hK : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime q T ω), ‖K s ω i‖ ≤ (N i : ℝ)) :
    Integrable (fun ω => ∑ i, c12PrefixCanonicalIto B hB ℱ hBa hind J X K hXa hXc hKa hKc i
      (min t (boundedClosedExitTime q T ω)) ω) P ∧
      (∫ ω, ∑ i, c12PrefixCanonicalIto B hB ℱ hBa hind J X K hXa hXc hKa hKc i
        (min t (boundedClosedExitTime q T ω)) ω ∂P) = 0 := by
  obtain ⟨D, hD⟩ := c12_exists_compact_weight_bounds J X K
    (fun ω => min t (boundedClosedExitTime q T ω)) C hC N hX hK
  have hm (i) := continuousLocalIto_closed_exit_prefix_mean (hB i) ℱ (hBa i) (hind i)
    (c12PrefixNoiseWeight J X K i) (c12PrefixNoiseWeight_adapted ℱ J X K hXa hKa i)
    (c12PrefixNoiseWeight_continuous J X K hXc hKc i) q hqa hqc T t ht (D i) (hD i)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => (hm i).1), ?_⟩
  simp only [c12PrefixCanonicalIto]
  rw [integral_finsetSum Finset.univ (fun i _ => (hm i).1)]
  exact Finset.sum_eq_zero fun i _ => (hm i).2

end CanonicalMeans
end InterlacingDiffusions.Stochastic
