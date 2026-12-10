module

public import LaguerreEvolution.Internal.OrderedPolynomialSeparation
import Mathlib.Tactic

/-! The unbounded weakly ordered nonnegative chamber and a continuous positive
normalization into the existing closed ordered unit cube. -/

@[expose] public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

def orderedNonnegativeChamber (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ (0 : Fin n → ℝ) ≤ x}

lemma isClosed_orderedNonnegativeChamber (n : ℕ) : IsClosed (orderedNonnegativeChamber n) :=
  isClosed_monotone.inter isClosed_Ici

noncomputable def orderedNonnegativeScale (n : ℕ) (x : orderedNonnegativeChamber n) : ℝ :=
  1 + ∑ i, x.val i

lemma orderedNonnegativeScale_pos (n : ℕ) (x : orderedNonnegativeChamber n) :
    0 < orderedNonnegativeScale n x := by
  have hs : 0 ≤ ∑ i, x.val i := Finset.sum_nonneg fun i _ => x.property.2 i
  unfold orderedNonnegativeScale
  linarith only [hs]

lemma continuous_orderedNonnegativeScale (n : ℕ) : Continuous (orderedNonnegativeScale n) :=
  continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val)

lemma orderedNonnegative_coordinate_le_scale (n : ℕ) (x : orderedNonnegativeChamber n) (i : Fin n) :
    x.val i < orderedNonnegativeScale n x := by
  have hi : x.val i ≤ ∑ j, x.val j := Finset.single_le_sum
    (fun j _ => x.property.2 j) (Finset.mem_univ i)
  unfold orderedNonnegativeScale
  linarith only [hi]

noncomputable def orderedNonnegativeNormalize (n : ℕ) (x : orderedNonnegativeChamber n) :
    orderedUnitCube n :=
  ⟨fun i => x.val i / orderedNonnegativeScale n x,
    ⟨fun _i _j hij => div_le_div_of_nonneg_right (x.property.1 hij) (orderedNonnegativeScale_pos n x).le,
      ⟨fun i => div_nonneg (x.property.2 i) (orderedNonnegativeScale_pos n x).le,
        fun i => (div_le_one (orderedNonnegativeScale_pos n x)).mpr
          (orderedNonnegative_coordinate_le_scale n x i).le⟩⟩⟩

lemma orderedNonnegativeNormalize_apply (n : ℕ) (x : orderedNonnegativeChamber n) (i : Fin n) :
    (orderedNonnegativeNormalize n x).val i = x.val i / orderedNonnegativeScale n x := rfl

lemma continuous_orderedNonnegativeNormalize (n : ℕ) : Continuous (orderedNonnegativeNormalize n) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).div
    (continuous_orderedNonnegativeScale n) (fun x => (orderedNonnegativeScale_pos n x).ne')

lemma orderedNonnegativeNormalize_strictMono (n : ℕ) (x : orderedNonnegativeChamber n)
    (hx : StrictMono x.val) : StrictMono (orderedNonnegativeNormalize n x).val := by
  intro i j hij
  exact (div_lt_div_iff_of_pos_right (orderedNonnegativeScale_pos n x)).mpr (hx hij)

lemma orderedNonnegativeScale_mul_normalize (n : ℕ) (x : orderedNonnegativeChamber n) :
    (fun i => orderedNonnegativeScale n x * (orderedNonnegativeNormalize n x).val i) = x.val := by
  funext i
  exact mul_div_cancel₀ (x.val i) (orderedNonnegativeScale_pos n x).ne'

noncomputable def orderedNonnegativeScaleCube (m n : ℕ)
    (x : orderedNonnegativeChamber m) (y : orderedUnitCube n) : orderedNonnegativeChamber n :=
  ⟨fun i => orderedNonnegativeScale m x * y.val i,
    ⟨fun _i _j hij => mul_le_mul_of_nonneg_left (y.property.1 hij) (orderedNonnegativeScale_pos m x).le,
      fun i => mul_nonneg (orderedNonnegativeScale_pos m x).le (y.property.2.1 i)⟩⟩

lemma continuous_orderedNonnegativeScaleCube (m n : ℕ) :
    Continuous (fun p : orderedNonnegativeChamber m × orderedUnitCube n => orderedNonnegativeScaleCube m n p.1 p.2) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => ((continuous_orderedNonnegativeScale m).comp continuous_fst).mul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

end LaguerreGeneral.Internal
