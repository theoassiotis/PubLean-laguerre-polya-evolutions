module

public import InterlacingDiffusions.Stochastic.OneWallInitialLocalizationData
import Mathlib.Tactic

/-! Global real one-wall existence with arbitrary time-zero measurable initial
data. Initial localization uses only a countable initial-field partition;
no finite moment or deterministic initial cap is required. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The smallest natural bound on both initial norms. -/
def oneWallInitialIndex {Ω : Type*} (ξ : Ω → ℝ) (l : Ω → C(ℝ≥0, ℝ)) (ω : Ω) : ℕ :=
  ⌈max ‖ξ ω‖ ‖l ω 0‖⌉₊

/-- On one initial-field event retain the actual initial value; elsewhere use zero. -/
def oneWallLocalizedInitial {Ω : Type*} (ξ : Ω → ℝ) (l : Ω → C(ℝ≥0, ℝ))
    (n : ℕ) (ω : Ω) : ℝ := if oneWallInitialIndex ξ l ω = n then ξ ω else 0

/-- On the same event retain the entire actual wall; elsewhere use the zero wall. -/
def oneWallLocalizedWall {Ω : Type*} (ξ : Ω → ℝ) (l : Ω → C(ℝ≥0, ℝ))
    (n : ℕ) (ω : Ω) : C(ℝ≥0, ℝ) := if oneWallInitialIndex ξ l ω = n then l ω else 0

/-- Genuine global real lower-wall existence without a deterministic initial cap. -/
theorem exists_oneLowerWallGlobalSolution_unbounded_initial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb Cb Cσ : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : Continuous σ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hinit : ∀ ω, l ω 0 ≤ ξ ω) :
    Nonempty (OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l) := by
  let index := oneWallInitialIndex ξ l
  have hi : Measurable[ℱ 0] index := by
    let : MeasurableSpace Ω := ℱ 0
    exact (hξa.measurable.norm.max (hl 0).norm).nat_ceil
  have hs (n : ℕ) : MeasurableSet[ℱ 0] {ω | index ω = n} := hi (measurableSet_singleton n)
  let ξn := oneWallLocalizedInitial ξ l
  let ln := oneWallLocalizedWall ξ l
  have hξn (n : ℕ) : StronglyMeasurable[ℱ 0] (ξn n) :=
    StronglyMeasurable.ite (hs n) hξa stronglyMeasurable_const
  have hln (n : ℕ) : Adapted ℱ (fun t ω => ln n ω t) := by
    intro t
    have hst : MeasurableSet[ℱ t] {ω | index ω = n} := (ℱ.mono bot_le) _ (hs n)
    have heq : (fun ω => ln n ω t) = (fun ω => if index ω = n then l ω t else 0) := by
      funext ω
      dsimp only [ln,oneWallLocalizedWall,index]
      split_ifs <;> rfl
    change Measurable[ℱ t] (fun ω => ln n ω t)
    rw [heq]
    exact Measurable.ite hst (hl t) measurable_const
  have hinitn (n : ℕ) (ω : Ω) : ln n ω 0 ≤ ξn n ω := by
    dsimp only [ln,ξn,oneWallLocalizedWall,oneWallLocalizedInitial]
    split_ifs
    · exact hinit ω
    · exact le_rfl
  have hξbound (ω : Ω) : ‖ξ ω‖ ≤ (index ω : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hlbound (ω : Ω) : ‖l ω 0‖ ≤ (index ω : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hξnb (n : ℕ) (ω : Ω) : ‖ξn n ω‖ ≤ ((n : ℝ≥0) : ℝ) := by
    dsimp only [ξn,oneWallLocalizedInitial]
    split_ifs with h
    · have hh := hξbound ω
      rw [show index ω = n from h] at hh
      exact_mod_cast hh
    · simp
  have hlnb (n : ℕ) (ω : Ω) : ‖ln n ω 0‖ ≤ ((n : ℝ≥0) : ℝ) := by
    dsimp only [ln,oneWallLocalizedWall]
    split_ifs with h
    · have hh := hlbound ω
      rw [show index ω = n from h] at hh
      exact_mod_cast hh
    · simp
  have hex (n : ℕ) := exists_oneLowerWallGlobalSolution hB ℱ hBa hind hnull b σ
    Lb n Cb Cσ hb hσ hρ K hnoise hbg hσg (ξn n) (hξn n) (ln n) (hln n)
    (hinitn n) (hlnb n) (hξnb n)
  let S (n : ℕ) := Classical.choice (hex n)
  exact ⟨oneLowerWallGlobalSolution_paste index hi ξn ln S
    (fun ω => by simp only [ξn,oneWallLocalizedInitial,index,ite_true])
    (fun ω => by simp only [ln,oneWallLocalizedWall,index,ite_true]) hσ hb.continuous⟩

/-- The original upper-wall equation, without a deterministic initial cap,
uses the same Brownian basis and the actual increasing regulator. -/
theorem exists_oneUpperWallGlobalSolution_unbounded_initial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb Cb Cσ : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : Continuous σ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (u : Ω → C(ℝ≥0, ℝ)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hinit : ∀ ω, ξ ω ≤ u ω 0) :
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
  obtain ⟨S⟩ := exists_oneLowerWallGlobalSolution_unbounded_initial hB ℱ hBa hind hnull bn sn Lb Cb Cσ
    hbn hsn hρ K hnoisen
    (fun x => by simpa only [bn, norm_neg, abs_neg] using hbg (-x))
    (fun x => by simpa only [sn, norm_neg, abs_neg] using hσg (-x))
    (fun ω => -ξ ω) hξa.neg (fun ω => -u ω) (fun t => (hu t).neg)
    (fun ω => neg_le_neg (hinit ω))
  exact ⟨S.toUpperByNegation hσ⟩

end InterlacingDiffusions.Stochastic
