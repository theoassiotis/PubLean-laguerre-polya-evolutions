module

public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixLocalization
public import LaguerreEvolution.Internal.AdaptedTimePrimitive
import Mathlib.Tactic

/-! Explicit auxiliary continuation from an actual prefix equation. Its path
is constructed from ordinary and canonical Brownian integrals and actual
regulators. No global original-coefficient SDER extension is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual reflected SDE data only through a cutoff. Supplied drift/noise
are adapted continuous extensions of the prefix coefficients; the path is NOT
assumed to satisfy any equation beyond the cutoff. -/
structure ReflectedPrefixEquation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (lower upper : Ω → C(ℝ≥0, ℝ)) (cutoff : Ω → ℝ≥0) where
  path : ℝ≥0 → Ω → ℝ
  noise : ℝ≥0 → Ω → ℝ
  drift : ℝ≥0 → Ω → ℝ
  lowerPush : Ω → StieltjesFunction ℝ≥0
  upperPush : Ω → StieltjesFunction ℝ≥0
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  continuous_lower : ∀ᵐ ω ∂P, Continuous (lowerPush ω)
  continuous_upper : ∀ᵐ ω ∂P, Continuous (upperPush ω)
  lower_zero : ∀ᵐ ω ∂P, lowerPush ω 0 = 0
  upper_zero : ∀ᵐ ω ∂P, upperPush ω 0 = 0
  regulator_adapted : StronglyAdapted ℱ (fun t ω => lowerPush ω t - upperPush ω t)
  lower_bound : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → lower ω t ≤ path t ω
  upper_bound : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → path t ω ≤ upper ω t
  lower_contact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(lowerPush ω).measure.restrict (Iic (cutoff ω)),
    path t ω = lower ω t
  upper_contact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(upperPush ω).measure.restrict (Iic (cutoff ω)),
    path t ω = upper ω t
  noise_adapted : StronglyAdapted ℱ noise
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => noise t ω)
  drift_adapted : StronglyAdapted ℱ drift
  drift_continuous : ∀ᵐ ω ∂P, Continuous (fun t => drift t ω)
  drift_integrable : ∀ᵐ ω ∂P, ∀ s t,
    IntervalIntegrable (fun r : ℝ => drift r.toNNReal ω) volume s t
  noise_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → noise t ω = σ (path t ω)
  drift_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → drift t ω = b (path t ω)
  integral_equation : ∀ᵐ ω ∂P, ∀ T, T ≤ cutoff ω →
    path T ω - path 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), drift r.toNNReal ω) -
      (lowerPush ω T - upperPush ω T) =
        continuousLocalIto hB ℱ hBa hind noise noise_adapted noise_continuous T ω



variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}

local notation "PrefixEq" => ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper cutoff

/-- The actual free-running auxiliary path, constructed without solving any
SDER after the cutoff. Only the supplied drift and noise keep running. -/
def ReflectedPrefixEquation.auxiliaryPath (S : PrefixEq) : ℝ≥0 → Ω → ℝ :=
  fun t ω => S.path 0 ω + adaptedTimePrimitive S.drift t ω +
    continuousLocalIto hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous t ω +
      (S.lowerPush ω t - S.upperPush ω t)

theorem ReflectedPrefixEquation.auxiliaryPath_adapted (S : PrefixEq) :
    StronglyAdapted ℱ S.auxiliaryPath := by
  obtain ⟨hMa, _⟩ := continuousLocalIto_spec hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous
  exact fun t => (((S.adapted 0).mono (ℱ.mono bot_le)).add
    (adaptedTimePrimitive_stronglyAdapted ℱ S.drift S.drift_adapted t)).add (hMa t) |>.add (S.regulator_adapted t)

theorem ReflectedPrefixEquation.auxiliaryPath_continuous (S : PrefixEq) :
    ∀ᵐ ω ∂P, Continuous (fun t => S.auxiliaryPath t ω) := by
  obtain ⟨_, hMc, _⟩ := continuousLocalIto_spec hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous
  filter_upwards [(adaptedTimePrimitive_spec P S.drift S.drift_continuous).2,
    hMc, S.continuous_lower, S.continuous_upper] with ω hA hM hL hU
  exact ((continuous_const.add hA).add hM).add (hL.sub hU)

theorem ReflectedPrefixEquation.auxiliaryPath_zero (S : PrefixEq) :
    S.auxiliaryPath 0 =ᵐ[P] S.path 0 := by
  filter_upwards [continuousLocalIto_zero_time hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous,
    S.lower_zero, S.upper_zero] with ω hM hL hU
  simp only [ReflectedPrefixEquation.auxiliaryPath, adaptedTimePrimitive_zero, Pi.zero_apply,
    hM, hL, hU, add_zero, sub_self]

theorem ReflectedPrefixEquation.auxiliaryPath_prefix (S : PrefixEq) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.auxiliaryPath t ω = S.path t ω := by
  filter_upwards [(adaptedTimePrimitive_spec P S.drift S.drift_continuous).1,
    S.integral_equation] with ω hA hS t ht
  have h := hS t ht
  dsimp only [ReflectedPrefixEquation.auxiliaryPath]
  rw [hA t]
  linarith only [h]

/-- Produce actual semimartingale prefix data from the original prefix-only
SDE equation. The auxiliary path is proved to agree with the original path
through the cutoff; no global original-coefficient extension is requested. -/
def ReflectedPrefixEquation.toPrefixSolution (S : PrefixEq) :
    ReflectedPrefixSolution P B hB ℱ hBa hind σ b lower upper cutoff where
  path := S.auxiliaryPath
  noise := S.noise
  drift := S.drift
  lowerPush := S.lowerPush
  upperPush := S.upperPush
  adapted := S.auxiliaryPath_adapted
  continuous_path := S.auxiliaryPath_continuous
  continuous_lower := S.continuous_lower
  continuous_upper := S.continuous_upper
  lower_zero := S.lower_zero
  upper_zero := S.upper_zero
  regulator_adapted := S.regulator_adapted
  lower_bound := by
    filter_upwards [S.auxiliaryPath_prefix, S.lower_bound] with ω he h t ht
    rw [he t ht]
    exact h t ht
  upper_bound := by
    filter_upwards [S.auxiliaryPath_prefix, S.upper_bound] with ω he h t ht
    rw [he t ht]
    exact h t ht
  lower_contact := by
    filter_upwards [S.auxiliaryPath_prefix, S.lower_contact] with ω he h
    filter_upwards [h, ae_restrict_mem measurableSet_Iic] with t ht hmem
    exact (he t hmem).trans ht
  upper_contact := by
    filter_upwards [S.auxiliaryPath_prefix, S.upper_contact] with ω he h
    filter_upwards [h, ae_restrict_mem measurableSet_Iic] with t ht hmem
    exact (he t hmem).trans ht
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := by
    filter_upwards [S.auxiliaryPath_prefix, S.noise_prefix] with ω he h t ht
    rw [he t ht]
    exact h t ht
  drift_prefix := by
    filter_upwards [S.auxiliaryPath_prefix, S.drift_prefix] with ω he h t ht
    rw [he t ht]
    exact h t ht
  integral_equation := by
    intro T
    filter_upwards [(adaptedTimePrimitive_spec P S.drift S.drift_continuous).1,
      S.auxiliaryPath_zero] with ω hA hzero
    change S.auxiliaryPath T ω - S.auxiliaryPath 0 ω - _ - _ = _
    rw [hzero]
    dsimp only [ReflectedPrefixEquation.auxiliaryPath]
    rw [hA T]
    ring



set_option backward.isDefEq.respectTransparency false in
/-- A bounded actual coefficient and terminal Brownian identities only on a
finite prefix determine the canonical local integral on that whole prefix. -/
theorem continuousLocalIto_bounded_prefix_terminal_agreement
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (J : ℝ≥0 → Ω → ℝ) (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (T : ℝ≥0)
    (hJI : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K t ∧
        J t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T →
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω = J t ω := by
  obtain ⟨I, _, _, hIc, _, hIH⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind K hKa hKc C hKb
  have hcan := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind K hKa hKc
    K hKa hKc C hKb I hIc hIH
  have hpoint (t : ℝ≥0) (ht : t ≤ T) : I t =ᵐ[P] J t := by
    obtain ⟨H, hH, hI⟩ := hIH t
    obtain ⟨G, hG, hJ⟩ := hJI t ht
    have he : H = G := Subtype.ext (Lp.ext (hH.trans hG.symm))
    rw [he] at hI
    exact hI.trans hJ.symm
  have hcommon := continuous_process_indistinguishable
    (fun t ω => I (min t T) ω) (fun t ω => J (min t T) ω)
    (hIc.mono fun _ h => h.comp (continuous_id.min continuous_const))
    (hJc.mono fun _ h => h.comp (continuous_id.min continuous_const))
    (fun t => hpoint (min t T) (min_le_right _ _))
  filter_upwards [hcan, hcommon] with ω hc hi t ht
  exact (hc t (fun _ _ => rfl) t le_rfl).trans (by simpa only [min_eq_left ht] using hi t)

/-- Uniqueness for actual prefix-only equations after the auxiliary
continuations are genuinely constructed. -/
theorem ReflectedPrefixEquation.pathwise_unique
    {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (S R : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper (boundedClosedExitTime q T))
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D₀ : Set ℝ} (F : YWTestFamilyOn σ D₀)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω = R.path t ω := by
  have hS := S.auxiliaryPath_prefix
  have hR := R.auxiliaryPath_prefix
  have hSD' : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.toPrefixSolution.path t ω ∈ D₀ := by
    filter_upwards [hS, hSD] with ω he h t ht
    change S.auxiliaryPath t ω ∈ D₀
    rw [he t ht]
    exact h t ht
  have hRD' : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.toPrefixSolution.path t ω ∈ D₀ := by
    filter_upwards [hR, hRD] with ω he h t ht
    change R.auxiliaryPath t ω ∈ D₀
    rw [he t ht]
    exact h t ht
  have hz : S.toPrefixSolution.path 0 =ᵐ[P] R.toPrefixSolution.path 0 := by
    filter_upwards [S.auxiliaryPath_zero, R.auxiliaryPath_zero, h0] with ω hs hr hz
    exact hs.trans (hz.trans hr.symm)
  have hp := reflected_prefix_pathwise_unique S.toPrefixSolution R.toPrefixSolution hqa hqc F hSD' hRD' L hb hz
  filter_upwards [hp, hS, hR] with ω hpω hs hr t ht
  exact (hs t ht).symm.trans ((hpω t ht).trans (hr t ht))

end InterlacingDiffusions.Stochastic
