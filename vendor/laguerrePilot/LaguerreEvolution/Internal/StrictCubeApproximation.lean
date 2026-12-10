module

public import LaguerreEvolution.Internal.DixonAndersonKernel
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic

/-! Literal strict approximations and density inside the closed ordered cube. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace LaguerreGeneral.Internal

/-- Inclusion of strict upper cube states into weakly ordered cube states. -/
def strictOrderedCubeInclusion (n : ℕ) (x : strictOrderedUnitCube n) : orderedUnitCube n :=
  ⟨x.val, x.property.1.monotone, x.property.2⟩

/-- Convex interpolation with the fixed strictly increasing grid i/(n+1). -/
noncomputable def orderedCubeStrictApprox (n : ℕ) (x : orderedUnitCube n) (ε : ℝ) : Fin n → ℝ :=
  fun i => (1 - ε) * x.val i + ε * ((i.val : ℝ) / ((n : ℝ) + 1))

lemma orderedCubeStrictApprox_mem (n : ℕ) (x : orderedUnitCube n) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    orderedCubeStrictApprox n x ε ∈ strictOrderedUnitCube n := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hg0 (i : Fin n) : 0 ≤ (i.val : ℝ) / ((n : ℝ) + 1) := by positivity
  have hg1 (i : Fin n) : (i.val : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_one hn).mpr
    have hi : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.is_lt
    linarith
  constructor
  · intro i j hij
    have hx := mul_le_mul_of_nonneg_left (x.property.1 hij.le) (sub_nonneg.mpr hε1)
    have hg := mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (show (i.val : ℝ) < (j.val : ℝ) by exact_mod_cast hij) hn) hε
    exact add_lt_add_of_le_of_lt hx hg
  · constructor
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (x.property.2.1 i))
        (mul_nonneg hε.le (hg0 i))
    · intro i
      calc
        orderedCubeStrictApprox n x ε i ≤ (1 - ε) * 1 + ε * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (x.property.2.2 i) (sub_nonneg.mpr hε1))
            (mul_le_mul_of_nonneg_left (hg1 i) hε.le)
        _ = 1 := by ring

lemma tendsto_orderedCubeStrictApprox (n : ℕ) (x : orderedUnitCube n) :
    Tendsto (orderedCubeStrictApprox n x) (𝓝 (0 : ℝ)) (𝓝 x.val) := by
  have hc : Continuous (orderedCubeStrictApprox n x) := by
    unfold orderedCubeStrictApprox
    fun_prop
  have h0 : orderedCubeStrictApprox n x 0 = x.val := by
    funext i
    simp only [orderedCubeStrictApprox, sub_zero, one_mul, zero_mul, add_zero]
  simpa only [h0] using hc.tendsto 0

lemma denseRange_strictOrderedCubeInclusion (n : ℕ) :
    DenseRange (strictOrderedCubeInclusion n) := by
  intro x
  let a : ℕ → strictOrderedUnitCube n := fun k =>
    ⟨orderedCubeStrictApprox n x (1 / ((k : ℝ) + 1)),
      orderedCubeStrictApprox_mem n x _ (by positivity)
        ((div_le_one (by positivity)).mpr (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith))⟩
  have ht : Tendsto (fun k => strictOrderedCubeInclusion n (a k)) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    exact (tendsto_orderedCubeStrictApprox n x).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact mem_closure_of_tendsto ht (Filter.Eventually.of_forall fun k => ⟨a k, rfl⟩)

end LaguerreGeneral.Internal
