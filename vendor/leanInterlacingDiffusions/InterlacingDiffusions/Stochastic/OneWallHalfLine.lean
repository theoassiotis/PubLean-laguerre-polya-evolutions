module

public import InterlacingDiffusions.Stochastic.OneWallHalfLineData
import Mathlib.Tactic

/-! Same-basis reflected existence for original half-line coefficients through
actual physical exit. Endpoint continuity/YW/linear growth are explicit, and no
endpoint boundary realization or physical nonexit theorem is inferred. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

section Existence
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
  (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (b σ : ℝ → ℝ) (right : Bool) (c : ℝ) (Lb Cb Cσ : ℝ≥0)
  (hb : LipschitzOnWith Lb b (closedHalfLine right c))
  (hσ : ContinuousOn σ (closedHalfLine right c))
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
  (hnoise : ∀ x ∈ closedHalfLine right c, ∀ y ∈ closedHalfLine right c,
    x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
  (hbg : ∀ x ∈ closedHalfLine right c, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
  (hσg : ∀ x ∈ closedHalfLine right c, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
  (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
  (w : Ω → C(ℝ≥0, ℝ)) (hw : Adapted ℱ (fun t ω => w ω t))
  (hξ : ∀ ω, ξ ω ∈ closedHalfLine right c)

include hnull Lb Cb Cσ hb hσ hρ K hnoise hbg hσg hξa hw hξ in
/-- The original lower-reflected half-line equation holds through the actual
physical exit of its constructed path, with arbitrary measurable initial data.
The extended real equation is only an auxiliary construction. -/
theorem exists_oneLowerWall_halfLine_original_prefixes
    (hinit : ∀ ω, w ω 0 ≤ ξ ω) :
    ∃ S : OneLowerWallGlobalSolution P B hB ℱ hBa hind
        (halfLineCoefficient σ right c) (halfLineCoefficient b right c) ξ w,
      ∀ T : ℝ≥0, ∃ R : OneWallPrefixEquation P B hB ℱ hBa hind σ b true w
          (halfLineExitClock right c S.path T),
        R.path = S.path ∧ ∀ᵐ ω ∂P, ∀ t, R.push ω t = S.push t ω := by
  obtain ⟨S⟩ := exists_oneLowerWallGlobalSolution_unbounded_initial hB ℱ hBa hind hnull
    (halfLineCoefficient b right c) (halfLineCoefficient σ right c) Lb
    (Cb * (1 + ‖c‖₊)) (Cσ * (1 + ‖c‖₊))
    (halfLineCoefficient_lipschitz right c Lb hb) (halfLineCoefficient_continuous right c hσ)
    hρ K (fun x y hxy => halfLineCoefficient_yw right c hρ K hnoise hxy)
    (halfLineCoefficient_linearGrowth right c Cb hbg)
    (halfLineCoefficient_linearGrowth right c Cσ hσg) ξ hξa w hw hinit
  exact ⟨S,fun T => S.exists_original_halfLine_prefix right c hnull hb.continuousOn hξ T⟩

include hnull Lb Cb Cσ hb hσ hρ K hnoise hbg hσg hξa hw hξ in
/-- The original upper-reflected half-line equation has the same exact
physical-exit and arbitrary-initial-data scope. -/
theorem exists_oneUpperWall_halfLine_original_prefixes
    (hinit : ∀ ω, ξ ω ≤ w ω 0) :
    ∃ S : OneUpperWallGlobalSolution P B hB ℱ hBa hind
        (halfLineCoefficient σ right c) (halfLineCoefficient b right c) ξ w,
      ∀ T : ℝ≥0, ∃ R : OneWallPrefixEquation P B hB ℱ hBa hind σ b false w
          (halfLineExitClock right c S.path T),
        R.path = S.path ∧ ∀ᵐ ω ∂P, ∀ t, R.push ω t = S.push t ω := by
  obtain ⟨S⟩ := exists_oneUpperWallGlobalSolution_unbounded_initial hB ℱ hBa hind hnull
    (halfLineCoefficient b right c) (halfLineCoefficient σ right c) Lb
    (Cb * (1 + ‖c‖₊)) (Cσ * (1 + ‖c‖₊))
    (halfLineCoefficient_lipschitz right c Lb hb) (halfLineCoefficient_continuous right c hσ)
    hρ K (fun x y hxy => halfLineCoefficient_yw right c hρ K hnoise hxy)
    (halfLineCoefficient_linearGrowth right c Cb hbg)
    (halfLineCoefficient_linearGrowth right c Cσ hσg) ξ hξa w hw hinit
  exact ⟨S,fun T => S.exists_original_halfLine_prefix right c hnull hb.continuousOn hξ T⟩
end Existence

/-- Every constructed continuous-path half-line equation has a nonzero true
physical lifetime almost surely when its actual initial point is interior. -/
theorem oneLowerWall_halfLine_lifetime_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {ξ : Ω → ℝ} {w : Ω → C(ℝ≥0, ℝ)} (right : Bool) (c : ℝ)
    (S : OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ w)
    (hξ : ∀ ω, if right then c < ξ ω else ξ ω < c) :
    ∀ᵐ ω ∂P, 0 < halfLineLifetime right c S.path ω := by
  filter_upwards [S.continuous_path] with ω hc
  apply halfLineLifetime_pos right c S.path ω hc
  cases right
  · exact sub_pos.mpr (by simpa [S.initial ω] using hξ ω)
  · exact sub_pos.mpr (by simpa [S.initial ω] using hξ ω)

/-- Upper reflection has the same actual physical-lifetime nontriviality. -/
theorem oneUpperWall_halfLine_lifetime_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {ξ : Ω → ℝ} {w : Ω → C(ℝ≥0, ℝ)} (right : Bool) (c : ℝ)
    (S : OneUpperWallGlobalSolution P B hB ℱ hBa hind σ b ξ w)
    (hξ : ∀ ω, if right then c < ξ ω else ξ ω < c) :
    ∀ᵐ ω ∂P, 0 < halfLineLifetime right c S.path ω := by
  filter_upwards [S.continuous_path] with ω hc
  apply halfLineLifetime_pos right c S.path ω hc
  cases right
  · exact sub_pos.mpr (by simpa [S.initial ω] using hξ ω)
  · exact sub_pos.mpr (by simpa [S.initial ω] using hξ ω)

end InterlacingDiffusions.Stochastic
