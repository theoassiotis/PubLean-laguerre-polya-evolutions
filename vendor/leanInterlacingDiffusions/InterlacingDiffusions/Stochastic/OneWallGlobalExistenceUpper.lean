module

public import InterlacingDiffusions.Stochastic.OneWallGlobalExistence
public import InterlacingDiffusions.Stochastic.OneWallGlobalExistenceUpperData
import Mathlib.Tactic

/-! Actual global upper-wall existence by state and coefficient negation on
the same Brownian stochastic basis. Canonical local integral negation is proved,
not a transformed-law premise. Actual increasing regulator certificates persist. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual canonical local integral negation on one event containing all times. -/
theorem continuousLocalIto_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto hB ℱ hBa hind (fun t ω => -K t ω)
        (fun t => (hKa t).neg) (hKc.mono fun _ h => h.neg) T ω =
        -continuousLocalIto hB ℱ hBa hind K hKa hKc T ω := by
  let Z := fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)
  have hZa : StronglyAdapted ℱ Z := fun _ => stronglyMeasurable_const
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := Eventually.of_forall fun _ => continuous_const
  have hz := continuousLocalIto_sub (hB := hB) (hBa := hBa) (hind := hind) Z Z hZa hZa hZc hZc
  have hn := continuousLocalIto_sub (hB := hB) (hBa := hBa) (hind := hind) Z K hZa hKa hZc hKc
  filter_upwards [hz, hn] with ω hzero hneg T
  have h0 : continuousLocalIto hB ℱ hBa hind Z hZa hZc T ω = 0 := by
    simpa only [Z, sub_self] using hzero T
  simpa only [Z, zero_sub, h0] using hneg T

/-- Transform an actual lower solution of the negated coefficients to the
original upper equation while keeping its actual increasing regulator. -/
def OneLowerWallGlobalSolution.toUpperByNegation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {ξ : Ω → ℝ} {u : Ω → C(ℝ≥0, ℝ)}
    (S : OneLowerWallGlobalSolution P B hB ℱ hBa hind
      (fun z => -σ (-z)) (fun z => -b (-z)) (fun ω => -ξ ω) (fun ω => -u ω))
    (hσ : Continuous σ) : OneUpperWallGlobalSolution P B hB ℱ hBa hind σ b ξ u := by
  let X := fun t ω => -S.path t ω
  have hXa : StronglyAdapted ℱ X := fun t => (S.adapted t).neg
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := S.continuous_path.mono fun _ h => h.neg
  have hKa : StronglyAdapted ℱ (fun t ω => σ (X t ω)) :=
    fun t => hσ.comp_stronglyMeasurable (hXa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => σ (X t ω)) := hXc.mono fun _ h => hσ.comp h
  have hn := continuousLocalIto_neg (hB := hB) (hBa := hBa) (hind := hind)
    (fun t ω => σ (X t ω)) hKa hKc
  refine {
    path := X
    push := S.push
    adapted := hXa
    push_adapted := S.push_adapted
    initial := ?_
    push_zero := S.push_zero
    continuous_path := hXc
    continuous_push := S.continuous_push
    monotone_push := S.monotone_push
    wall_bound := ?_
    local_regulator := ?_
    noise_adapted := hKa
    noise_continuous := hKc
    drift_integrable := ?_
    integral_equation := ?_ }
  · intro ω
    change -S.path 0 ω = ξ ω
    rw [S.initial ω, neg_neg]
  · filter_upwards [S.wall_bound] with ω h t
    exact neg_le.mp (h t)
  · filter_upwards [S.local_regulator] with ω h T
    obtain ⟨k, hc, h0, heq, hcontact⟩ := h T
    refine ⟨k, hc, h0, heq, ?_⟩
    filter_upwards [hcontact] with t ht
    change S.path t ω = -(u ω t) at ht
    change -S.path t ω = u ω t
    rw [ht, neg_neg]
  · filter_upwards [S.drift_integrable] with ω h s t
    have hh := (h s t).neg
    change IntervalIntegrable (fun r : ℝ => -(-b (-S.path r.toNNReal ω))) volume s t at hh
    simpa only [neg_neg] using hh
  · filter_upwards [S.integral_equation, hn] with ω h hneg T
    have he := h T
    have hI := hneg T
    change S.path T ω - (-ξ ω) -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), -b (-S.path r.toNNReal ω)) - S.push T ω =
      continuousLocalIto hB ℱ hBa hind (fun t ω => -σ (-S.path t ω))
        S.noise_adapted S.noise_continuous T ω at he
    rw [integral_neg] at he
    change continuousLocalIto hB ℱ hBa hind (fun t ω => -σ (-S.path t ω))
      _ _ T ω = -continuousLocalIto hB ℱ hBa hind (fun t ω => σ (X t ω)) hKa hKc T ω at hI
    rw [hI] at he
    change -S.path T ω - ξ ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (-S.path r.toNNReal ω)) + S.push T ω = _
    linarith only [he]

/-- Genuine global upper-wall existence with the original coefficients,
using the same Brownian motion and unchanged stochastic-basis hypotheses. -/
theorem exists_oneUpperWallGlobalSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb M Cb Cσ : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : Continuous σ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (u : Ω → C(ℝ≥0, ℝ)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hinit : ∀ ω, ξ ω ≤ u ω 0)
    (hu0 : ∀ ω, ‖u ω 0‖ ≤ (M : ℝ)) (hξ0 : ∀ ω, ‖ξ ω‖ ≤ (M : ℝ)) :
    Nonempty (OneUpperWallGlobalSolution P B hB ℱ hBa hind σ b ξ u) := by
  let bn := fun z => -b (-z)
  let sn := fun z => -σ (-z)
  have hbn : LipschitzWith Lb bn := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [bn, dist_neg_neg] using hb.dist_le_mul (-x) (-y)
  have hsn : Continuous sn := (hσ.comp continuous_neg).neg
  have hnoisen : ∀ x y : ℝ, x ≠ y → (sn x - sn y)^2 ≤ (K : ℝ) * ρ |x-y| := by
    intro x y hxy
    have h := hnoise (-x) (-y) (by intro he; apply hxy; exact neg_injective he)
    have ha : |(-x)-(-y)| = |x-y| := by rw [neg_sub_neg, abs_sub_comm]
    rw [ha] at h
    change (-σ (-x) - -σ (-y))^2 ≤ _
    have hs : (-σ (-x) - -σ (-y))^2 = (σ (-x) - σ (-y))^2 := by ring
    rw [hs]
    exact h
  obtain ⟨S⟩ := exists_oneLowerWallGlobalSolution hB ℱ hBa hind hnull bn sn Lb M Cb Cσ
    hbn hsn hρ K hnoisen
    (fun x => by simpa only [bn, norm_neg, abs_neg] using hbg (-x))
    (fun x => by simpa only [sn, norm_neg, abs_neg] using hσg (-x))
    (fun ω => -ξ ω) hξa.neg (fun ω => -u ω) (fun t => (hu t).neg)
    (fun ω => neg_le_neg (hinit ω))
    (fun ω => by simpa only [ContinuousMap.neg_apply, norm_neg] using hu0 ω)
    (fun ω => by simpa only [norm_neg] using hξ0 ω)
  exact ⟨S.toUpperByNegation hσ⟩

end InterlacingDiffusions.Stochastic
