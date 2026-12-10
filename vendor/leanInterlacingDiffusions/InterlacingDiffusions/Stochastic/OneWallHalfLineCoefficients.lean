module

public import InterlacingDiffusions.Stochastic.OneWallInitialLocalization
public import InterlacingDiffusions.Stochastic.OneWallGlobalStieltjesAdapted
public import InterlacingDiffusions.Stochastic.PositiveClosedExit
import Mathlib.Tactic

/-! Literal one-sided real retractions for half-line coefficient domains.
Continuity and the coefficient bounds at the finite endpoint are explicit. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- `right=true` is the half-line above its finite endpoint. -/
def closedHalfLine (right : Bool) (c : ℝ) : Set ℝ := if right then Ici c else Iic c

def halfLineRetract (right : Bool) (c x : ℝ) : ℝ := if right then max c x else min c x

def halfLineCoefficient (f : ℝ → ℝ) (right : Bool) (c : ℝ) : ℝ → ℝ :=
  fun x => f (halfLineRetract right c x)

lemma halfLineRetract_mem (right : Bool) (c x : ℝ) :
    halfLineRetract right c x ∈ closedHalfLine right c := by
  cases right
  · exact min_le_left _ _
  · exact le_max_left _ _

lemma halfLineRetract_eq (right : Bool) (c : ℝ) {x : ℝ} (hx : x ∈ closedHalfLine right c) :
    halfLineRetract right c x = x := by
  cases right
  · exact min_eq_right hx
  · exact max_eq_right hx

lemma halfLineRetract_lipschitz (right : Bool) (c : ℝ) :
    LipschitzWith 1 (halfLineRetract right c) := by
  cases right
  · exact LipschitzWith.id.const_min c
  · exact LipschitzWith.id.const_max c

lemma halfLineRetract_abs_le (right : Bool) (c x : ℝ) :
    |halfLineRetract right c x| ≤ |c| + |x| := by
  cases right <;> dsimp only [halfLineRetract]
  · rcases min_choice c x with h | h
    · rw [h]; exact le_add_of_nonneg_right (abs_nonneg x)
    · rw [h]; exact le_add_of_nonneg_left (abs_nonneg c)
  · rcases max_choice c x with h | h
    · rw [h]; exact le_add_of_nonneg_right (abs_nonneg x)
    · rw [h]; exact le_add_of_nonneg_left (abs_nonneg c)

lemma halfLineCoefficient_eq (f : ℝ → ℝ) (right : Bool) (c : ℝ)
    {x : ℝ} (hx : x ∈ closedHalfLine right c) :
    halfLineCoefficient f right c x = f x := by
  rw [halfLineCoefficient,halfLineRetract_eq right c hx]

lemma halfLineCoefficient_continuous {f : ℝ → ℝ} (right : Bool) (c : ℝ)
    (hf : ContinuousOn f (closedHalfLine right c)) :
    Continuous (halfLineCoefficient f right c) :=
  hf.comp_continuous (halfLineRetract_lipschitz right c).continuous (halfLineRetract_mem right c)

lemma halfLineCoefficient_lipschitz {b : ℝ → ℝ} (right : Bool) (c : ℝ)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (closedHalfLine right c)) :
    LipschitzWith L (halfLineCoefficient b right c) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  exact (hb.dist_le_mul _ (halfLineRetract_mem right c x) _ (halfLineRetract_mem right c y)).trans
    (mul_le_mul_of_nonneg_left (by simpa using (halfLineRetract_lipschitz right c).dist_le_mul x y) L.coe_nonneg)

/-- The same actual YW modulus controls the global retract extension. -/
lemma halfLineCoefficient_yw {σ ρ : ℝ → ℝ} (right : Bool) (c : ℝ)
    (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hσ : ∀ x ∈ closedHalfLine right c, ∀ y ∈ closedHalfLine right c,
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    {x y : ℝ} (hxy : x ≠ y) :
    (halfLineCoefficient σ right c x - halfLineCoefficient σ right c y)^2 ≤
      (K : ℝ) * ρ |x-y| := by
  have hxy0 : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  by_cases he : halfLineRetract right c x = halfLineRetract right c y
  · simp only [halfLineCoefficient,he,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg K.coe_nonneg (hρ.positive _ hxy0).le
  · have hp0 : 0 < |halfLineRetract right c x-halfLineRetract right c y| :=
      abs_pos.mpr (sub_ne_zero.mpr he)
    have hd : |halfLineRetract right c x-halfLineRetract right c y| ≤ |x-y| := by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
        (halfLineRetract_lipschitz right c).dist_le_mul x y
    exact (hσ _ (halfLineRetract_mem right c x) _ (halfLineRetract_mem right c y) he).trans
      (mul_le_mul_of_nonneg_left (hρ.monotone hp0 hxy0 hd) K.coe_nonneg)

/-- The growth constant of the actual extension is derived from the original
half-line bound and its finite endpoint. -/
lemma halfLineCoefficient_linearGrowth {f : ℝ → ℝ} (right : Bool) (c : ℝ) (C : ℝ≥0)
    (hf : ∀ x ∈ closedHalfLine right c, ‖f x‖ ≤ (C : ℝ) * (1 + |x|)) :
    ∀ x, ‖halfLineCoefficient f right c x‖ ≤
      ((C * (1 + ‖c‖₊) : ℝ≥0) : ℝ) * (1 + |x|) := by
  intro x
  have h := hf _ (halfLineRetract_mem right c x)
  have hr := halfLineRetract_abs_le right c x
  have ha : (C : ℝ) * (1 + |halfLineRetract right c x|) ≤
      (C : ℝ) * (1 + |c|) * (1 + |x|) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
    nlinarith [abs_nonneg c,abs_nonneg x]
  simpa only [halfLineCoefficient,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,
    coe_nnnorm,Real.norm_eq_abs,mul_assoc] using h.trans ha

end InterlacingDiffusions.Stochastic
