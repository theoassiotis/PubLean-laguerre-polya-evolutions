module

public import OrbitalBeta.Foundations.OmegaChart
public import OrbitalBeta.Foundations.RowPolynomial



@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

def reflectRow {N : ℕ} (b : Row N) : Row N :=
  ⟨fun i => -b.val i.rev, fun _ _ hij => neg_le_neg (b.property (Fin.rev_le_rev.mpr hij))⟩

@[simp] theorem reflectRow_val {N : ℕ} (b : Row N) (i : Fin N) :
    (reflectRow b).val i = -b.val i.rev := rfl

@[simp] theorem reflectRow_involutive {N : ℕ} (b : Row N) : reflectRow (reflectRow b) = b := by
  apply Subtype.ext
  funext i
  simp only [reflectRow_val,Fin.rev_rev,neg_neg]

theorem continuous_reflectRow (N : ℕ) : Continuous (reflectRow : Row N → Row N) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i =>
    (((continuous_apply i.rev).comp continuous_subtype_val).neg)

theorem measurable_reflectRow (N : ℕ) : Measurable (reflectRow : Row N → Row N) :=
  (continuous_reflectRow N).measurable

theorem interlaces_reflectRow {N : ℕ} {a : Row N} {b : Row (N+1)} (h : Interlaces a b) :
    Interlaces (reflectRow a) (reflectRow b) := by
  intro i
  have hi := h i.rev
  simpa only [reflectRow_val,Fin.rev_succ,Fin.rev_castSucc] using
    And.intro (neg_le_neg hi.2) (neg_le_neg hi.1)

theorem rowSum_reflectRow {N : ℕ} (b : Row N) : rowSum (reflectRow b) = -rowSum b := by
  simp only [rowSum,reflectRow_val,Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm b.val

def reflectArray (a : Draft.Array) : Draft.Array := fun n => reflectRow (a n)

@[simp] theorem reflectArray_involutive (a : Draft.Array) : reflectArray (reflectArray a) = a := by
  funext n
  exact reflectRow_involutive (a n)

theorem measurable_reflectArray : Measurable reflectArray :=
  Measurable.of_eval fun n => (measurable_reflectRow (n+1)).comp (measurable_pi_apply n)

theorem diagonal_reflectArray (a : Draft.Array) (n : ℕ) :
    diagonal (reflectArray a) n = -diagonal a n := by
  cases n with
  | zero => exact rowSum_reflectRow (a 0)
  | succ n => simp only [diagonal,reflectArray,rowSum_reflectRow]; ring

def reflectOmega (ω : Omega) : Omega where
  alphaPlus := ω.alphaMinus
  alphaMinus := ω.alphaPlus
  gamma1 := -ω.gamma1
  gamma2 := ω.gamma2
  plus_nonneg := ω.minus_nonneg
  minus_nonneg := ω.plus_nonneg
  plus_antitone := ω.minus_antitone
  minus_antitone := ω.plus_antitone
  plus_sq_summable := ω.minus_sq_summable
  minus_sq_summable := ω.plus_sq_summable
  gamma2_nonneg := ω.gamma2_nonneg

@[simp] theorem reflectOmega_delta (ω : Omega) : (reflectOmega ω).delta = ω.delta := by
  simp only [Omega.delta,reflectOmega]
  ring

@[simp] theorem reflectOmega_involutive (ω : Omega) : reflectOmega (reflectOmega ω) = ω := by
  cases ω
  simp only [reflectOmega,neg_neg]

end OrbitalBeta.Foundations
