module

public import GLNSpde.Draft.Statements
public import HuaPickrell.Definitions
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Order and coefficient adapters for the finite dynamical Cauchy model.
The native Hua--Pickrell chamber is increasing; paper (14) uses decreasing
rows. The drift equality is used only on simple rows, or almost everywhere
in time after the native instantaneous-entry statement is supplied. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

/-- Reverse the finite coordinate order, retaining ties and zero coordinates. -/
def huaPickrellChamberToW {n : ℕ} (x : HuaPickrell.Chamber n) : W n :=
  ⟨fun i => x.1 i.rev, fun _ _ h => x.2 (Fin.rev_le_rev.mpr h)⟩

def huaPickrellChamberOfW {n : ℕ} (x : W n) : HuaPickrell.Chamber n :=
  ⟨fun i => x.1 i.rev, fun _ _ h => x.2 (Fin.rev_le_rev.mpr h)⟩

/-- The order reversal is a homeomorphism of the full closed chambers. -/
def huaPickrellChamberHomeomorph (n : ℕ) : HuaPickrell.Chamber n ≃ₜ W n where
  toFun := huaPickrellChamberToW
  invFun := huaPickrellChamberOfW
  left_inv x := Subtype.ext (funext fun i => by simp [huaPickrellChamberToW, huaPickrellChamberOfW])
  right_inv x := Subtype.ext (funext fun i => by simp [huaPickrellChamberToW, huaPickrellChamberOfW])
  continuous_toFun := (continuous_pi fun i =>
    (continuous_apply i.rev).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    (continuous_apply i.rev).comp continuous_subtype_val).subtype_mk _

@[simp] theorem huaPickrellChamberToW_apply {n : ℕ} (x : HuaPickrell.Chamber n) (i : Fin n) :
    (huaPickrellChamberToW x).1 i = x.1 i.rev := rfl

theorem huaPickrellChamberToW_strict {n : ℕ} (x : HuaPickrell.Chamber n)
    (hx : HuaPickrell.Strict x) : StrictAnti (huaPickrellChamberToW x).1 :=
  fun _ _ h => hx (Fin.rev_lt_rev.mpr h)

/-- The paper and native diffusion coefficients have exactly the same units. -/
theorem huaPickrell_sigma_eq {n : ℕ} (x : HuaPickrell.Chamber n) (i : Fin n) :
    hpFiniteDiffusion (huaPickrellChamberToW x).1 i = HuaPickrell.sigma (x.1 i.rev) := by
  simp [hpFiniteDiffusion, HuaPickrell.sigma, HuaPickrell.a, add_comm]

/-- Native and paper drift formulas agree at the same label on simple rows.
The n-dependent native linear term cancels the n-1 constant pair terms. -/
theorem huaPickrell_particleDrift_eq_of_injective {n : ℕ} (s : ℂ)
    (x : HuaPickrell.Chamber n) (hx : Function.Injective x.1) (i : Fin n) :
    HuaPickrell.particleDrift s n i x = hpFiniteDrift s x.1 i := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt i.isLt)
  have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hn]
    norm_num
  have hpair (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      2 * HuaPickrell.a (x.1 i) / (x.1 i-x.1 j) =
        2 * ((x.1 i*x.1 j+1)/(x.1 i-x.1 j)) + 2*x.1 i := by
    have hne : x.1 i-x.1 j ≠ 0 := sub_ne_zero.mpr
      (hx.ne (Finset.mem_erase.mp hj).1.symm)
    unfold HuaPickrell.a
    field_simp [hne]
    ring
  unfold HuaPickrell.particleDrift HuaPickrell.drift hpFiniteDrift finiteInteraction
  rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, hcard, ← Finset.mul_sum]
  ring

theorem huaPickrell_particleDrift_eq {n : ℕ} (s : ℂ)
    (x : HuaPickrell.Chamber n) (hx : HuaPickrell.Strict x) (i : Fin n) :
    HuaPickrell.particleDrift s n i x = hpFiniteDrift s x.1 i :=
  huaPickrell_particleDrift_eq_of_injective s x hx.injective i

/-- Coordinate permutation leaves the interacting sum unchanged. -/
theorem hpFiniteDrift_reverse {n : ℕ} (s : ℂ) (x : Fin n → ℝ) (i : Fin n) :
    hpFiniteDrift s (fun j => x j.rev) i = hpFiniteDrift s x i.rev := by
  unfold hpFiniteDrift finiteInteraction
  congr 2
  apply Finset.sum_equiv (Fin.revPerm (n := n))
  · intro j
    simp [Finset.mem_erase, Fin.rev_injective.eq_iff]
  · intro j _
    rfl

/-- Exact native-to-paper raw drift at the reversed particle label. -/
theorem huaPickrell_drift_eq {n : ℕ} (s : ℂ) (x : HuaPickrell.Chamber n)
    (hx : HuaPickrell.Strict x) (i : Fin n) :
    hpFiniteDrift s (huaPickrellChamberToW x).1 i = HuaPickrell.particleDrift s n i.rev x := by
  rw [huaPickrell_particleDrift_eq s x hx]
  exact hpFiniteDrift_reverse s x.1 i

end GLNSpde
