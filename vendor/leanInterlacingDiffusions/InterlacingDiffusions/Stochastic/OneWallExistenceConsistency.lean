module

public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistencyClocks
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeConsistency
import Mathlib.Tactic

/-! Actual path and single-push consistency of genuine one-wall prefix
solutions. The YW comparison and canonical integral locality produce every
consistency conclusion; actual equation records are the explicit inputs. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {wall : Ω → C(ℝ≥0, ℝ)}
  {κ θ : Ω → ℝ≥0}

/-- Retain the actual one-wall processes while restricting the contact measure
and equation assertions to any smaller samplewise prefix. -/
def OneWallPrefixEquation.restrictPrefix
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall κ)
    (ν : Ω → ℝ≥0) (hν : ∀ᵐ ω ∂P, ν ω ≤ κ ω) :
    OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall ν where
  path := S.path
  noise := S.noise
  drift := S.drift
  push := S.push
  adapted := S.adapted
  continuous_path := S.continuous_path
  continuous_push := S.continuous_push
  push_zero := S.push_zero
  push_adapted := S.push_adapted
  wall_bound := by
    filter_upwards [S.wall_bound, hν] with ω h hc t ht
    exact h t (ht.trans hc)
  contact := by
    filter_upwards [S.contact, hν] with ω h hc
    exact ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hc) h
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted := S.drift_adapted
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := by
    filter_upwards [S.noise_prefix, hν] with ω h hc t ht
    exact h t (ht.trans hc)
  drift_prefix := by
    filter_upwards [S.drift_prefix, hν] with ω h hc t ht
    exact h t (ht.trans hc)
  integral_equation := by
    filter_upwards [S.integral_equation, hν] with ω h hc t ht
    exact h t (ht.trans hc)

/-- Actual equations and canonical-integral locality determine the genuine
single push from the actual path on any common prefix, with either wall sign. -/
theorem OneWallPrefixEquation.push_eq_on_prefix
    (S R : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall κ)
    (hp : ∀ᵐ ω ∂P, ∀ t, t ≤ κ ω → S.path t ω = R.path t ω) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ κ ω → S.push ω t = R.push ω t := by
  have hnoise : ∀ᵐ ω ∂P, ∀ t, t ≤ κ ω → S.noise t ω = R.noise t ω := by
    filter_upwards [hp, S.noise_prefix, R.noise_prefix] with ω h hs hr t ht
    rw [hs t ht, hr t ht, h t ht]
  have hIto := continuousLocalIto_congr_on_prefix (hB := hB) (hBa := hBa) (hind := hind)
    S.noise R.noise S.noise_adapted R.noise_adapted S.noise_continuous R.noise_continuous κ hnoise
  filter_upwards [hp, hIto, S.drift_prefix, R.drift_prefix, S.integral_equation,
    R.integral_equation] with ω h hn hS hR heS heR
  intro t ht
  have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), R.drift r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrκ := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    change S.drift r.toNNReal ω = R.drift r.toNNReal ω
    rw [hS _ hrκ, hR _ hrκ, h _ hrκ]
  have hs := heS t ht
  have hr := heR t ht
  rw [h t ht, h 0 bot_le, hd, hn t ht] at hs
  cases isLower <;> simp at hs hr <;> linarith only [hs, hr]

/-- Genuine YW uniqueness and actual equation locality yield actual path and
push agreement on a raw common clock below both equation cutoffs. -/
theorem OneWallPrefixEquation.path_push_consistent
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall κ)
    (R : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall θ)
    (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hS : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ κ ω)
    (hR : ∀ᵐ ω ∂P, boundedClosedExitTime q T ω ≤ θ ω)
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω →
      S.path t ω = R.path t ω ∧ S.push ω t = R.push ω t := by
  let A := S.restrictPrefix (boundedClosedExitTime q T) hS
  let C := R.restrictPrefix (boundedClosedExitTime q T) hR
  have hp := A.pathwise_unique_of_modulus C hqa hqc hρ K hnoise hSD hRD L hb h0
  have hpush := A.push_eq_on_prefix C hp
  filter_upwards [hp, hpush] with ω hp hpush t ht
  exact ⟨hp t ht, hpush t ht⟩

/-- Different actual raw cutoff representations give actual agreement through
 their literal minimum, without monotonicity of a family of such cutoffs. -/
theorem OneWallPrefixEquation.path_push_consistent_of_cutoff_eq
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall κ)
    (R : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall θ)
    (q r : ℝ≥0 → Ω → ℝ) (T U : ℝ≥0)
    (hκ : κ = boundedClosedExitTime q T) (hθ : θ = boundedClosedExitTime r U)
    (hqa : StronglyAdapted ℱ q) (hra : StronglyAdapted ℱ r)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (hrc : ∀ᵐ ω ∂P, Continuous (fun t => r t ω))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ min (κ ω) (θ ω) → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ min (κ ω) (θ ω) → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ min (κ ω) (θ ω) →
      S.path t ω = R.path t ω ∧ S.push ω t = R.push ω t := by
  let z := fun t ω => min (q t ω) (r t ω)
  have hza : StronglyAdapted ℱ z := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hqa t).prodMk (hra t))
  have hzc : ∀ᵐ ω ∂P, Continuous (fun t => z t ω) := by
    filter_upwards [hqc, hrc] with ω hq hr
    exact hq.min hr
  have hclock (ω : Ω) : boundedClosedExitTime z (min T U) ω = min (κ ω) (θ ω) := by
    rw [hκ, hθ]
    exact boundedClosedExitTime_min_sensor_horizon q r T U ω
  have hp := S.path_push_consistent R z (min T U)
    (Eventually.of_forall fun ω => (hclock ω).trans_le (min_le_left _ _))
    (Eventually.of_forall fun ω => (hclock ω).trans_le (min_le_right _ _))
    hza hzc hρ K hnoise
    (hSD.mono fun ω h t ht => h t ((hclock ω) ▸ ht))
    (hRD.mono fun ω h t ht => h t ((hclock ω) ▸ ht)) L hb h0
  filter_upwards [hp] with ω h t ht
  exact h t ((hclock ω).symm ▸ ht)

end InterlacingDiffusions.Stochastic
