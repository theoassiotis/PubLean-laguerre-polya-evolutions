module

public import GLNSpde.Finite.ClosedGLMarkov

/-! The strict all-time support of the actual finite GL law at simple
positive starts. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace GLNSpde
open Draft

theorem isOpen_glStrictFiniteChamber (N : ℕ) :
    IsOpen {x : WPlus N | StrictAnti x.val ∧ ∀ i, 0 < x.val i} := by
  have hc (i : Fin N) : Continuous (fun x : WPlus N => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have he : {x : WPlus N | StrictAnti x.val ∧ ∀ i, 0 < x.val i} =
      (⋂ (i : Fin N) (j : Ioi i), {x : WPlus N | x.val j.val < x.val i}) ∩
        ⋂ i : Fin N, {x : WPlus N | 0 < x.val i} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨fun i j => h.1 j.property, h.2⟩,
      fun h => ⟨fun i j hij => h.1 i ⟨j, hij⟩, h.2⟩⟩
  rw [he]
  exact (isOpen_iInter_of_finite fun (i : Fin N) =>
    isOpen_iInter_of_finite fun (j : Ioi i) => isOpen_lt (hc j.val) (hc i)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i))

theorem measurableSet_glStrictFinitePaths (N : ℕ) :
    MeasurableSet {p : Path (WPlus N) | ∀ t, StrictAnti (p t).val ∧ ∀ l, 0 < (p t).val l} := by
  let U : Set (WPlus N) := {x | StrictAnti x.val ∧ ∀ i, 0 < x.val i}
  have he : {p : Path (WPlus N) | ∀ t, StrictAnti (p t).val ∧ ∀ l, 0 < (p t).val l} =
      ⋂ m : ℕ, {p : Path (WPlus N) | MapsTo p (Icc (0 : Time) (m : Time)) U} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h _ t _
      exact h t
    · intro h t
      obtain ⟨m, hm⟩ := exists_nat_ge t
      exact h m ⟨zero_le, hm⟩
  rw [he]
  exact MeasurableSet.iInter fun _ =>
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (isOpen_glStrictFiniteChamber N)).measurableSet

/-- Strict positive initial rows remain strictly ordered and positive at
all times on one event under the actual closed finite GL path law. -/
theorem closedGLFiniteLaw_strict_positive_everywhere (θ : ℝ) {N : ℕ} (x : StrictWPlus N) :
    ∀ᵐ p ∂(closedGLFiniteLaw θ x.val : Measure (Path (WPlus N))),
      ∀ t : Time, StrictAnti (p t).val ∧ ∀ l, 0 < (p t).val l := by
  let z := (positiveLogChamberHomeomorph N).symm x
  let P := strictLogPathMeasure θ z
  let Y (p : StrictLogPathSpace N) := expReverseLogPath (strictLogPath p)
  have hY : Measurable Y := (measurable_expReverseLogPath _).comp strictLogPath_measurable
  rw [closedGLFiniteLaw_eq_strict]
  change ∀ᵐ p : Path (WPlus N) ∂P.map Y, _
  exact (ae_map_iff hY.aemeasurable (measurableSet_glStrictFinitePaths N)).mpr
    (ae_of_all _ fun w t => (expReverseRow (strictLogPath w t)).property)

end GLNSpde
