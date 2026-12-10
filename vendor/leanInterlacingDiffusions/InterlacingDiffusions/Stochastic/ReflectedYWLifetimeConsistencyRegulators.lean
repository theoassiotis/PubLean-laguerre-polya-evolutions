module

public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeConsistency
public import InterlacingDiffusions.Stochastic.AdditiveReflectedProcess
public import InterlacingDiffusions.Reflection.RegulatorUniqueness

/-! Individual actual regulator consistency on the common prefix of two
actual global Skorokhod data sets. Stopping and reframing reduce this to the
checked deterministic strict-wall regulator uniqueness theorem. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- For actual global Skorokhod data, path and signed-net agreement determine
both pushes on any prefix where the actual walls agree. Input agreement is
proved from the actual decompositions, rather than assumed. -/
theorem global_regulators_eq_on_prefix_of_path_net
    (d e : Reflection.GlobalData) (T : ℝ≥0)
    (hp : ∀ t, t ≤ T → Reflection.globalMap d t = Reflection.globalMap e t)
    (hn : ∀ t, t ≤ T →
      (Reflection.globalSolution d).lowerPush t - (Reflection.globalSolution d).upperPush t =
        (Reflection.globalSolution e).lowerPush t - (Reflection.globalSolution e).upperPush t)
    (hl : ∀ t, t ≤ T → d.lower t = e.lower t)
    (hu : ∀ t, t ≤ T → d.upper t = e.upper t) :
    ∀ t, t ≤ T →
      (Reflection.globalSolution d).lowerPush t = (Reflection.globalSolution e).lowerPush t ∧
      (Reflection.globalSolution d).upperPush t = (Reflection.globalSolution e).upperPush t := by
  have hz : ∀ t, t ≤ T → d.input t = e.input t := by
    intro t ht
    have hd := (Reflection.globalSolution d).decomposition t
    have he := (Reflection.globalSolution e).decomposition t
    have hpath := hp t ht
    have hnet := hn t ht
    change (Reflection.globalSolution d).path t = (Reflection.globalSolution e).path t at hpath
    linarith
  have hz' := Reflection.stoppedContinuous_eq_of_prefix d.input e.input T hz
  have hl' := Reflection.stoppedContinuous_eq_of_prefix d.lower e.lower T hl
  have hu' := Reflection.stoppedContinuous_eq_of_prefix d.upper e.upper T hu
  let S := (Reflection.globalSolution d).stopped T
  let R := ((Reflection.globalSolution e).stopped T).reframe hz'.symm hl'.symm hu'.symm
  have hreg := S.regulators_unique R (fun t => d.property.1 (min t T))
  intro t ht
  constructor
  · have he := congrArg (fun k : StieltjesFunction ℝ≥0 => k t) hreg.1
    simpa only [S, R, Reflection.TwoWallSolution.stopped, Reflection.TwoWallSolution.reframe,
      Reflection.stoppedStieltjes_apply, min_eq_left ht] using he
  · have he := congrArg (fun k : StieltjesFunction ℝ≥0 => k t) hreg.2
    simpa only [S, R, Reflection.TwoWallSolution.stopped, Reflection.TwoWallSolution.reframe,
      Reflection.stoppedStieltjes_apply, min_eq_left ht] using he

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

/-- Actual equations produced from global Skorokhod data are fully consistent
on the smaller raw closed-exit prefix: paths and BOTH individual pushes.
Every consistency conclusion is derived from YW and deterministic uniqueness. -/
theorem ReflectedPrefixEquation.path_regulators_consistent
    {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}
    {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {θ : Ω → ℝ≥0}
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper (boundedClosedExitTime q T))
    (R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper θ)
    (hcut : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ θ ω)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y) ^ 2 ≤ (K : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0)
    (D E : Ω → Reflection.GlobalData)
    (hSp : S.path = additiveReflectedPath D) (hRp : R.path = additiveReflectedPath E)
    (hSL : S.lowerPush = additiveReflectedLower D) (hRL : R.lowerPush = additiveReflectedLower E)
    (hSU : S.upperPush = additiveReflectedUpper D) (hRU : R.upperPush = additiveReflectedUpper E)
    (hwalls : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω →
      (D ω).lower t = (E ω).lower t ∧ (D ω).upper t = (E ω).upper t) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω →
      S.path t ω = R.path t ω ∧
      S.lowerPush ω t = R.lowerPush ω t ∧ S.upperPush ω t = R.upperPush ω t := by
  have hpn := S.path_net_consistent R hcut hqa hqc hρ K hnoise hSD hRD L hb h0
  filter_upwards [hpn, hwalls] with ω h hw
  have hp : ∀ t, t ≤ boundedClosedExitTime q T ω →
      Reflection.globalMap (D ω) t = Reflection.globalMap (E ω) t := by
    intro t ht
    have he := (h t ht).1
    rw [hSp, hRp] at he
    exact he
  have hn : ∀ t, t ≤ boundedClosedExitTime q T ω →
      (Reflection.globalSolution (D ω)).lowerPush t - (Reflection.globalSolution (D ω)).upperPush t =
        (Reflection.globalSolution (E ω)).lowerPush t - (Reflection.globalSolution (E ω)).upperPush t := by
    intro t ht
    have he := (h t ht).2
    rw [hSL, hRL, hSU, hRU] at he
    exact he
  have hreg := global_regulators_eq_on_prefix_of_path_net (D ω) (E ω)
    (boundedClosedExitTime q T ω) hp hn (fun t ht => (hw t ht).1) (fun t ht => (hw t ht).2)
  intro t ht
  refine ⟨(h t ht).1, ?_, ?_⟩
  · rw [hSL, hRL]
    exact (hreg t ht).1
  · rw [hSU, hRU]
    exact (hreg t ht).2

end InterlacingDiffusions.Stochastic
