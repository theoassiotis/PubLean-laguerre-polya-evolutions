module

public import InterlacingDiffusions.Stochastic.OneWallHalfLineCoefficients
import Mathlib.Tactic

/-! Actual physical half-line exit clocks and original-coefficient prefix
certificates. The capped clock is the literal closed exit of the actual path. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Positive precisely in the physical open half-line. -/
def halfLineSensor {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => if right then X t ω - c else c - X t ω

/-- Literal capped first physical exit, with no additional localization clock. -/
def halfLineExitClock {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Ω → ℝ≥0 :=
  boundedClosedExitTime (halfLineSensor right c X) T

/-- The uncapped physical exit time of the same actual path. -/
def halfLineLifetime {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | halfLineSensor right c X t ω ≤ 0})

lemma halfLineSensor_continuous {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (hX : Continuous (fun t => X t ω)) :
    Continuous (fun t => halfLineSensor right c X t ω) := by
  cases right
  · exact continuous_const.sub hX
  · exact hX.sub continuous_const

lemma halfLineSensor_nonneg_iff {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    0 ≤ halfLineSensor right c X t ω ↔ X t ω ∈ closedHalfLine right c := by
  cases right <;> exact sub_nonneg

/-- The continuous actual path stays in the closed coefficient domain through
the exact physical clock, including its endpoint and a possible zero clock. -/
theorem halfLineExitClock_prefix_mem {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (T : ℝ≥0)
    (hX : Continuous (fun t => X t ω)) (h0 : X 0 ω ∈ closedHalfLine right c)
    (t : ℝ≥0) (ht : t ≤ halfLineExitClock right c X T ω) :
    X t ω ∈ closedHalfLine right c := by
  by_cases hz : halfLineExitClock right c X T ω = 0
  · have ht0 : t = 0 := le_antisymm (hz ▸ ht) bot_le
    exact ht0 ▸ h0
  apply (halfLineSensor_nonneg_iff right c X ω t).mp
  have hm : MapsTo (fun s => halfLineSensor right c X s ω)
      (Ico 0 (halfLineExitClock right c X T ω)) (Ici 0) :=
    fun s hs => (boundedClosedExitTime_before _ T ω s hs.2).le
  apply hm.closure_left (halfLineSensor_continuous right c X ω hX) isClosed_Ici
  rw [closure_Ico (Ne.symm hz)]
  exact ⟨bot_le,ht⟩

lemma halfLineExitClock_le {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : halfLineExitClock right c X T ω ≤ T :=
  boundedClosedExitTime_le _ _ _

/-- The actual capped clock never exceeds the true uncapped physical exit. -/
lemma halfLineExitClock_le_lifetime {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    (halfLineExitClock right c X T ω : WithTop ℝ≥0) ≤ halfLineLifetime right c X ω := by
  apply le_sInf
  rintro r ⟨s,hs,rfl⟩
  apply WithTop.coe_le_coe.mpr
  by_cases hst : s ≤ T
  · exact csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hst,hs⟩)
  · exact (halfLineExitClock_le right c X T ω).trans (le_of_not_ge hst)

lemma halfLineLifetime_before {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (T s : ℝ≥0)
    (hT : (T : WithTop ℝ≥0) < halfLineLifetime right c X ω) (hs : s ≤ T) :
    0 < halfLineSensor right c X s ω := by
  by_contra! h
  have he : halfLineLifetime right c X ω ≤ (s : WithTop ℝ≥0) := sInf_le ⟨s,h,rfl⟩
  exact (not_le_of_gt hT) (he.trans (WithTop.coe_le_coe.mpr hs))

/-- A strict interior start cannot have an immediate physical exit. -/
lemma halfLineExitClock_pos {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (T : ℝ≥0) (hT : 0 < T)
    (hX : Continuous (fun t => X t ω)) (h0 : 0 < halfLineSensor right c X 0 ω) :
    0 < halfLineExitClock right c X T ω :=
  boundedClosedExitTime_pos_of_positive_initial _ T ω
    (halfLineSensor_continuous right c X ω hX) h0 hT

/-- Exact capped physical exits cover every time strictly before the true
physical lifetime; no exhaustion assumption is supplied. -/
lemma halfLineExitClock_covers_before {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) < halfLineLifetime right c X ω) :
    ∃ n : ℕ, t ≤ halfLineExitClock right c X (n + 1) ω := by
  let n := ⌈(t : ℝ)⌉₊
  have htn : t ≤ (n + 1 : ℝ≥0) := by
    have h := Nat.le_ceil (t : ℝ)
    exact_mod_cast (by linarith : (t : ℝ) ≤ (n : ℝ) + 1)
  refine ⟨n, ?_⟩
  apply le_csInf ⟨(n + 1 : ℝ≥0), Or.inr (mem_singleton _)⟩
  intro s hs
  rcases hs with ⟨_,hs⟩ | hs
  · by_contra! hst
    exact (not_le_of_gt (halfLineLifetime_before right c X ω t s ht hst.le)) hs
  · exact (mem_singleton_iff.mp hs) ▸ htn

lemma halfLineLifetime_pos {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hX : Continuous (fun t => X t ω)) (h0 : 0 < halfLineSensor right c X 0 ω) :
    0 < halfLineLifetime right c X ω := by
  have hp := halfLineExitClock_pos right c X ω 1 (by norm_num) hX h0
  exact (WithTop.coe_lt_coe.mpr hp).trans_le (halfLineExitClock_le_lifetime right c X 1 ω)

section Prefix
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {ξ : Ω → ℝ} {w : Ω → C(ℝ≥0, ℝ)}

/-- A global retract-coefficient lower solution supplies the actual original
SDE through the exact physical exit. The global actual contact is preserved. -/
theorem OneLowerWallGlobalSolution.exists_original_halfLine_prefix
    (right : Bool) (c : ℝ)
    (S : OneLowerWallGlobalSolution P B hB ℱ hBa hind
      (halfLineCoefficient σ right c) (halfLineCoefficient b right c) ξ w)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hb : ContinuousOn b (closedHalfLine right c))
    (hξ : ∀ ω, ξ ω ∈ closedHalfLine right c) (T : ℝ≥0) :
    ∃ R : OneWallPrefixEquation P B hB ℱ hBa hind σ b true w
        (halfLineExitClock right c S.path T),
      R.path = S.path ∧ ∀ᵐ ω ∂P, ∀ t, R.push ω t = S.push t ω := by
  obtain ⟨k,hkc,hk0,hka,hkeq,hcontact⟩ := S.exists_adapted_pushStieltjes hnull
  have hdomain : ∀ᵐ ω ∂P, ∀ t ≤ halfLineExitClock right c S.path T ω,
      S.path t ω ∈ closedHalfLine right c := by
    filter_upwards [S.continuous_path] with ω hc t ht
    exact halfLineExitClock_prefix_mem right c S.path ω T hc (S.initial ω ▸ hξ ω) t ht
  refine ⟨{
    path := S.path
    noise := fun t ω => halfLineCoefficient σ right c (S.path t ω)
    drift := fun t ω => halfLineCoefficient b right c (S.path t ω)
    push := k
    adapted := S.adapted
    continuous_path := S.continuous_path
    continuous_push := Eventually.of_forall hkc
    push_zero := Eventually.of_forall hk0
    push_adapted := hka
    wall_bound := S.wall_bound.mono (fun ω h t _ => h t)
    contact := Eventually.of_forall (fun ω => ae_restrict_of_ae (hcontact ω))
    noise_adapted := S.noise_adapted
    noise_continuous := S.noise_continuous
    drift_adapted := fun t => (halfLineCoefficient_continuous right c hb).comp_stronglyMeasurable (S.adapted t)
    drift_continuous := S.continuous_path.mono (fun ω h => (halfLineCoefficient_continuous right c hb).comp h)
    drift_integrable := S.drift_integrable
    noise_prefix := hdomain.mono (fun ω h t ht => halfLineCoefficient_eq σ right c (h t ht))
    drift_prefix := hdomain.mono (fun ω h t ht => halfLineCoefficient_eq b right c (h t ht))
    integral_equation := ?_ },rfl,hkeq⟩
  filter_upwards [S.integral_equation,hkeq] with ω he hk t _
  rw [S.initial ω,hk t]
  exact he t

/-- Upper reflection retains its negative increasing push at the exact same
physical exit, with the original coefficients on the closed half-line. -/
theorem OneUpperWallGlobalSolution.exists_original_halfLine_prefix
    (right : Bool) (c : ℝ)
    (S : OneUpperWallGlobalSolution P B hB ℱ hBa hind
      (halfLineCoefficient σ right c) (halfLineCoefficient b right c) ξ w)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hb : ContinuousOn b (closedHalfLine right c))
    (hξ : ∀ ω, ξ ω ∈ closedHalfLine right c) (T : ℝ≥0) :
    ∃ R : OneWallPrefixEquation P B hB ℱ hBa hind σ b false w
        (halfLineExitClock right c S.path T),
      R.path = S.path ∧ ∀ᵐ ω ∂P, ∀ t, R.push ω t = S.push t ω := by
  obtain ⟨k,hkc,hk0,hka,hkeq,hcontact⟩ := S.exists_adapted_pushStieltjes hnull
  have hdomain : ∀ᵐ ω ∂P, ∀ t ≤ halfLineExitClock right c S.path T ω,
      S.path t ω ∈ closedHalfLine right c := by
    filter_upwards [S.continuous_path] with ω hc t ht
    exact halfLineExitClock_prefix_mem right c S.path ω T hc (S.initial ω ▸ hξ ω) t ht
  refine ⟨{
    path := S.path
    noise := fun t ω => halfLineCoefficient σ right c (S.path t ω)
    drift := fun t ω => halfLineCoefficient b right c (S.path t ω)
    push := k
    adapted := S.adapted
    continuous_path := S.continuous_path
    continuous_push := Eventually.of_forall hkc
    push_zero := Eventually.of_forall hk0
    push_adapted := hka
    wall_bound := S.wall_bound.mono (fun ω h t _ => h t)
    contact := Eventually.of_forall (fun ω => ae_restrict_of_ae (hcontact ω))
    noise_adapted := S.noise_adapted
    noise_continuous := S.noise_continuous
    drift_adapted := fun t => (halfLineCoefficient_continuous right c hb).comp_stronglyMeasurable (S.adapted t)
    drift_continuous := S.continuous_path.mono (fun ω h => (halfLineCoefficient_continuous right c hb).comp h)
    drift_integrable := S.drift_integrable
    noise_prefix := hdomain.mono (fun ω h t ht => halfLineCoefficient_eq σ right c (h t ht))
    drift_prefix := hdomain.mono (fun ω h t ht => halfLineCoefficient_eq b right c (h t ht))
    integral_equation := ?_ },rfl,hkeq⟩
  filter_upwards [S.integral_equation,hkeq] with ω he hk t _
  simpa only [Bool.false_eq_true,ite_false,sub_neg_eq_add,S.initial ω,hk t] using he t

/-- Read the original state drift literally in the prefix equation. The actual
canonical noise remains the supplied continuous extension, already equal to
the original noise coefficient at every prefix time. -/
theorem OneWallPrefixEquation.original_drift_equation
    {isLower : Bool} {cutoff : Ω → ℝ≥0}
    (R : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower w cutoff) :
    ∀ᵐ ω ∂P, ∀ T, T ≤ cutoff ω →
      R.path T ω - R.path 0 ω -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (R.path r.toNNReal ω)) -
        (if isLower then R.push ω T else -R.push ω T) =
      continuousLocalIto hB ℱ hBa hind R.noise R.noise_adapted R.noise_continuous T ω := by
  filter_upwards [R.integral_equation,R.drift_prefix] with ω he hd T hT
  have hi : (∫ r in Ioc (0 : ℝ) (T : ℝ), R.drift r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), b (R.path r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact hd r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hT)
  rw [← hi]
  exact he T hT

end Prefix
end InterlacingDiffusions.Stochastic
