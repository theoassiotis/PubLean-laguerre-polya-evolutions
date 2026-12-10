module

public import OV.CoherentArrays

/-! # Finite row collections and finite coordinate products -/

@[expose] public section

open MeasureTheory Set

namespace OV.Orbital

/-- The ambient product before imposing interlacing. -/
abbrev RawRows := (N : ℕ) → Tuple N

namespace Rows

theorem row_succ {K N : ℕ} (h : K ≤ N) :
    row (N := N + 1) K (by omega) = row (N := N) K h ∘ Prod.snd := by
  rw [row, restrict_succ h, ← Function.comp_assoc]
  rfl

@[simp] theorem row_self (N : ℕ) : row (N := N) N le_rfl = top N := by
  simp [row]

theorem row_restrict {K M N : ℕ} (hKM : K ≤ M) (hMN : M ≤ N) :
    row (N := M) K hKM ∘ restrict N M hMN = row K (hKM.trans hMN) := by
  rw [row, row, Function.comp_assoc, restrict_comp]

/-- Finite restriction of arbitrary raw rows, without interlacing assumptions. -/
def ofRaw : (N : ℕ) → RawRows → Rows N
  | 0 => fun r => r 0
  | N + 1 => fun r => (r (N + 1), ofRaw N r)

theorem measurable_ofRaw (N : ℕ) : Measurable (ofRaw N) := by
  induction N with
  | zero => exact measurable_pi_apply 0
  | succ N ih => exact (measurable_pi_apply (N + 1)).prodMk ih

@[simp] theorem top_ofRaw (N : ℕ) (r : RawRows) : top N (ofRaw N r) = r N := by
  cases N <;> rfl

theorem restrict_ofRaw {K N : ℕ} (h : K ≤ N) (r : RawRows) :
    restrict N K h (ofRaw N r) = ofRaw K r := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst K
    rfl
  | succ N ih =>
    by_cases he : K = N + 1
    · subst K
      simp
    · rw [restrict_succ (by omega : K ≤ N)]
      exact ih (by omega)

@[simp] theorem row_ofRaw {K N : ℕ} (h : K ≤ N) (r : RawRows) :
    row K h (ofRaw N r) = r K := by
  rw [row, Function.comp_apply, restrict_ofRaw, top_ofRaw]

@[simp] theorem ofRaw_array (N : ℕ) (a : InterlacingArray) :
    ofRaw N a.row = ofArray N a := by
  induction N with
  | zero => rfl
  | succ N ih => exact congrArg (fun r => (a.row (N + 1), r)) ih

/-- Read an arbitrary finite subset of levels from a sufficiently long collection. -/
def select (N : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ N) :
    Rows N → (i : S) → Tuple i := fun r i => row i.val (hS i.val i.property) r

theorem measurable_select (N : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ N) :
    Measurable (select N S hS) :=
  Measurable.of_eval (fun i => measurable_row i.val (hS i.val i.property))

theorem select_restrict {M N : ℕ} (hMN : M ≤ N) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i ≤ M) :
    select M S hS ∘ restrict N M hMN = select N S (fun i hi => (hS i hi).trans hMN) := by
  funext r i
  exact congrFun (row_restrict (hS i.val i.property) hMN) r

theorem select_ofRaw (N : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ N) (r : RawRows) :
    select N S hS (ofRaw N r) = S.restrict r := by
  funext i
  exact row_ofRaw _ r

/-- Assemble nested rows from the product of all coordinates through `N`. -/
def assemble : (N : ℕ) → ((i : Finset.range (N + 1)) → Tuple i) → Rows N
  | 0 => fun r => r ⟨0, by simp⟩
  | N + 1 => fun r => (r ⟨N + 1, by simp⟩,
      assemble N (fun i => r ⟨i.val, by simpa using Nat.lt_succ_of_lt (Finset.mem_range.mp i.property)⟩))

theorem measurable_assemble (N : ℕ) : Measurable (assemble N) := by
  induction N with
  | zero => exact measurable_pi_apply _
  | succ N ih =>
    exact (measurable_pi_apply _).prodMk
      (ih.comp (Measurable.of_eval (fun _ => measurable_pi_apply _)))

theorem assemble_select (N : ℕ) (r : Rows N) :
    assemble N (select N (Finset.range (N + 1)) (fun _ hi =>
      Nat.le_of_lt_succ (Finset.mem_range.mp hi)) r) = r := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (row (N + 1) le_rfl r, assemble N _) = r
    rw [row_self]
    have he : (fun i : Finset.range (N + 1) =>
        row (N := N + 1) i.val (by have := Finset.mem_range.mp i.property; omega) r) =
        select N (Finset.range (N + 1)) (fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi)) r.2 := by
      funext i
      exact congrFun (row_succ (Nat.le_of_lt_succ (Finset.mem_range.mp i.property))) r
    change (r.1, assemble N (fun i : Finset.range (N + 1) =>
      row (N := N + 1) i.val (by have := Finset.mem_range.mp i.property; omega) r)) = r
    rw [he, ih r.2]

theorem assemble_restrict (N : ℕ) (r : RawRows) :
    assemble N ((Finset.range (N + 1)).restrict r) = ofRaw N r := by
  rw [← select_ofRaw N (Finset.range (N + 1))
    (fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi)), assemble_select]

/-- Interlacing of a finite block implies the inequality for any adjacent pair in it. -/
theorem interlaces_row {N : ℕ} {r : Rows N} (hr : Interlacing N r) {K : ℕ} (h : K + 1 ≤ N) :
    Interlaces (row K (by omega) r) (row (K + 1) h r) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases he : K = N
    · subst K
      rw [row_self, row_succ le_rfl]
      simpa only [Function.comp_apply, row_self, top] using hr.1
    · have hk : K + 1 ≤ N := by omega
      rw [row_succ (by omega : K ≤ N), row_succ hk]
      exact ih hr.2 hk

end Rows
end OV.Orbital
