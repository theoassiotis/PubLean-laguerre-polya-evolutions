module

public import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.CompactSystem

@[expose] public section

open Set MeasureTheory

namespace LaguerreGeneral.Internal.GaussianProjectiveExtension

/-- Compact finite-dimensional constraints have the countable finite-intersection property,
even though their cylinders need not themselves be compact. -/
theorem isCompactSystem_closedCompactCylinders_real (ι : Type*) :
    IsCompactSystem (closedCompactCylinders (fun _ : ι => ℝ)) := by
  classical
  refine IsCompactSystem.of_nonempty_iInter fun C hC hne => ?_
  let I := fun n => closedCompactCylinders.finset (hC n)
  let K := fun n => closedCompactCylinders.set (hC n)
  let e := fun {J : Finset ι} (x : J → ℝ) => fun i => (x i : OnePoint ℝ)
  let D : ℕ → Set (ι → OnePoint ℝ) := fun n => cylinder (I n) (e '' K n)
  have hDclosed (n : ℕ) : IsClosed (D n) := by
    exact (((closedCompactCylinders.isCompact (hC n)).image
      (continuous_pi fun _ => OnePoint.continuous_coe.comp (continuous_apply _))).isClosed).preimage
      (by fun_prop)
  have hDne (n : ℕ) : (dissipate D n).Nonempty := by
    obtain ⟨x, hx⟩ := hne n
    refine ⟨fun i => (x i : OnePoint ℝ), ?_⟩
    simp only [dissipate, mem_iInter] at hx ⊢
    intro j hj
    refine ⟨(I j).restrict x, ?_, rfl⟩
    have := hx j hj
    rwa [closedCompactCylinders.eq_cylinder (hC j)] at this
  have hD : (⋂ n, D n).Nonempty := by
    rw [← iInter_dissipate]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (dissipate D) (fun n => antitone_dissipate (Nat.le_succ n)) hDne
      (isCompact_univ.of_isClosed_subset (by simpa using hDclosed 0) (subset_univ _))
      (fun n => isClosed_biInter fun j _ => hDclosed j)
  obtain ⟨x, hx⟩ := hD
  refine ⟨fun i => (x i).elim 0 id, ?_⟩
  simp only [mem_iInter] at hx ⊢
  intro n
  rw [closedCompactCylinders.eq_cylinder (hC n)]
  obtain ⟨y, hy, heq⟩ := hx n
  have hres : (I n).restrict (fun i => (x i).elim 0 id) = y := by
    funext i
    have hi := congrFun heq i
    change (y i : OnePoint ℝ) = x i at hi
    simp [← hi]
  change (I n).restrict (fun i => (x i).elim 0 id) ∈ K n
  rwa [hres]

end LaguerreGeneral.Internal.GaussianProjectiveExtension
