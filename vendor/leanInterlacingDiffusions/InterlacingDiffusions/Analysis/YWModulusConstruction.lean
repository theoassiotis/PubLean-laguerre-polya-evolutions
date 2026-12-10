module

public import InterlacingDiffusions.Analysis.YWModulusCutoff
public import InterlacingDiffusions.Analysis.YWModulusFamily
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Construction of genuine Yamada--Watanabe test functions from the source
positive nondecreasing modulus and its divergent reciprocal at zero.
The modulus need not be continuous. The coefficient hypothesis can be
restricted to an arbitrary state domain. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis
namespace YWModulusData

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
include hρ

/-- Arbitrarily concentrated normalized continuous curvature with an
arbitrarily small weighted budget, derived from reciprocal divergence. -/
theorem exists_curvature (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ K : YWCurvature, (K.radius : ℝ) = r ∧
      ∀ t, 0 < t → K.density t * ρ t ≤ ε := by
  let b := r / 2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨a, ha, hab, hlarge⟩ := hρ.reciprocalEnvelope_diverges hb (1 / ε)
  let q : ℝ → ℝ := rawCurvature ρ a b
  let m : ℝ := ∫ t in (0 : ℝ)..r, q t
  have hmass : 1 / ε < m := by
    have hle := hρ.rawCurvature_mass_lower ha hab
    have hbr : 2 * b = r := by dsimp [b]; ring
    rw [hbr] at hle
    exact hlarge.trans_le hle
  have hm : 0 < m := (one_div_pos.mpr hε).trans hmass
  let K : YWCurvature := {
    density := fun t => q t / m
    continuous := (hρ.rawCurvature_continuous ha).div_const m
    nonnegative := fun t => div_nonneg (hρ.rawCurvature_nonneg ha t) hm.le
    radius := ⟨r, hr.le⟩
    positive_radius := hr
    support_positive := fun t ht => by
      have hq : q t = 0 := hρ.rawCurvature_zero_left ha (by linarith)
      rw [hq, zero_div]
    support_radius := fun t ht => by
      change r ≤ t at ht
      have hq : q t = 0 := hρ.rawCurvature_zero_right hb (by dsimp [b]; linarith)
      rw [hq, zero_div]
    mass_one := by
      change (∫ t in (0 : ℝ)..r, q t / m) = 1
      rw [intervalIntegral.integral_div]
      exact div_self hm.ne' }
  refine ⟨K, rfl, fun t ht => ?_⟩
  change q t / m * ρ t ≤ ε
  have hbudget := hρ.rawCurvature_budget (b := b) ha t ht
  change q t * ρ t ≤ 1 at hbudget
  have hle : 1 / m ≤ ε := by
    rw [div_le_iff₀ hm]
    have hmul := (div_lt_iff₀ hε).mp hmass
    nlinarith
  calc
    q t / m * ρ t = (q t * ρ t) / m := by ring
    _ ≤ 1 / m := div_le_div_of_nonneg_right hbudget hm.le
    _ ≤ ε := hle

/-- A positive scale tending to zero, used for both support radius and
weighted curvature budget. -/
def constructionScale (n : ℕ) : ℝ≥0 := 1 / (n + 1)

omit hρ in
lemma constructionScale_pos (n : ℕ) : 0 < (constructionScale n : ℝ) := by
  simp only [constructionScale, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
  positivity

omit hρ in
lemma constructionScale_tendsto :
    Tendsto (fun n => (constructionScale n : ℝ)) atTop (𝓝 0) := by
  simpa only [constructionScale, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
    using tendsto_one_div_add_atTop_nhds_zero_nat

/-- The sequence is constructed from the source modulus, not postulated. -/
def curvatureSequence : YWCurvatureSequence ρ where
  curvature n := Classical.choose
    (hρ.exists_curvature (constructionScale n) (constructionScale n)
      (constructionScale_pos n) (constructionScale_pos n))
  radius_tendsto := by
    have heq : (fun n => ((Classical.choose
      (hρ.exists_curvature (constructionScale n) (constructionScale n)
        (constructionScale_pos n) (constructionScale_pos n))).radius : ℝ)) =
        fun n => (constructionScale n : ℝ) := by
      funext n
      exact (Classical.choose_spec (hρ.exists_curvature (constructionScale n) (constructionScale n)
        (constructionScale_pos n) (constructionScale_pos n))).1
    rw [heq]
    exact constructionScale_tendsto
  budget := constructionScale
  budget_tendsto := constructionScale_tendsto
  weighted_bound n :=
    (Classical.choose_spec (hρ.exists_curvature (constructionScale n) (constructionScale n)
      (constructionScale_pos n) (constructionScale_pos n))).2

/-- The general source-modulus analytic construction, valid on any coefficient
state domain D. No global extension of σ and no continuity of ρ is required.
For the paper's σ=√(2a), use c=2 with its printed modulus on √a. -/
def testFamilyOn (σ : ℝ → ℝ) (D : Set ℝ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (σ x - σ y) ^ 2 ≤ (c : ℝ) * ρ |x - y|) :
    Stochastic.YWTestFamilyOn σ D :=
  hρ.curvatureSequence.toTestFamilyOn σ D c hnoise

/-- Real-line specialization of the general source-modulus construction. -/
def testFamily (σ : ℝ → ℝ) (c : ℝ≥0)
    (hnoise : ∀ x y, x ≠ y → (σ x - σ y) ^ 2 ≤ (c : ℝ) * ρ |x - y|) :
    Stochastic.YWTestFamily σ :=
  hρ.testFamilyOn σ univ c (fun x _ y _ hxy => hnoise x y hxy)

end YWModulusData
end InterlacingDiffusions.Analysis
