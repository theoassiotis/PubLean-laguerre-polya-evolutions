import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! A finite vector of integer counts admits an injective positive
real linear statistic. This permits determination by nonnegative marks. -/

open Function MeasureTheory Set

namespace ISDE

open Polynomial

theorem exists_pos_injective_natWeightedSum (d : ℕ) :
    ∃ w : Fin d → ℝ, (∀ i, 0 < w i) ∧
      Injective (fun m : Fin d → ℕ => ∑ i, w i * (m i : ℝ)) := by
  let P (m : Fin d → ℕ) : ℝ[X] := ∑ i : Fin d, monomial i.val (m i : ℝ)
  have hP (m : Fin d → ℕ) (i : Fin d) : (P m).coeff i.val = (m i : ℝ) := by
    simp only [P, finsetSum_coeff, coeff_monomial, Fin.val_inj]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    · simp
  have hinj : Injective P := by
    intro m m' h
    funext i
    have hi : (m i : ℝ) = (m' i : ℝ) := by rw [← hP m i, ← hP m' i, h]
    exact_mod_cast hi
  let A := {p : (Fin d → ℕ) × (Fin d → ℕ) // p.1 ≠ p.2}
  let bad : Set ℝ := ⋃ p : A, {t | IsRoot (P p.val.1 - P p.val.2) t}
  have hbad : bad.Countable := by
    apply Set.countable_iUnion
    intro p
    exact (finite_setOfPred_isRoot (sub_ne_zero.mpr (hinj.ne p.property))).countable
  have hI : ¬ Ioo (0 : ℝ) 1 ⊆ bad := by
    intro h
    have hc := hbad.mono h
    simpa using (show ¬ (1 : ℝ) ≤ 0 from by norm_num) (by simpa using hc)
  obtain ⟨t, ht, htn⟩ := not_subset.mp hI
  refine ⟨fun i => t^i.val, fun i => pow_pos ht.1 _, ?_⟩
  intro m m' h
  by_contra hn
  apply htn
  apply mem_iUnion.mpr
  refine ⟨⟨(m,m'), hn⟩, ?_⟩
  change (P m - P m').eval t = 0
  simp only [eval_sub, P, eval_finsetSum, eval_monomial]
  simpa only [mul_comm, sub_eq_zero] using h

/-- Equality of one positive weighted count law suffices for equality of
all the components jointly, for the weights provided above. -/
theorem exists_pos_natWeightedSum_map_injective (d : ℕ) :
    ∃ w : Fin d → ℝ, (∀ i, 0 < w i) ∧
      MeasurableEmbedding (fun m : Fin d → ℕ => ∑ i, w i * (m i : ℝ)) := by
  obtain ⟨w, hw, h⟩ := exists_pos_injective_natWeightedSum d
  exact ⟨w, hw, (measurable_of_countable _).measurableEmbedding h⟩

theorem exists_pos_natWeightedSum_map_injective_fintype (ι : Type*) [Fintype ι] :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      MeasurableEmbedding (fun m : ι → ℕ => ∑ i, w i * (m i : ℝ)) := by
  let E := Fintype.equivFin ι
  obtain ⟨w, hw, h⟩ := exists_pos_injective_natWeightedSum (Fintype.card ι)
  refine ⟨w ∘ E, fun i => hw (E i), (measurable_of_countable _).measurableEmbedding ?_⟩
  intro a b hab
  have he (m : ι → ℕ) : (∑ i, w (E i) * (m i : ℝ)) =
      ∑ j, w j * (m (E.symm j) : ℝ) :=
    Fintype.sum_equiv E _ _ (fun i => by rw [Equiv.symm_apply_apply])
  change (∑ i, w (E i) * (a i : ℝ)) = ∑ i, w (E i) * (b i : ℝ) at hab
  rw [he, he] at hab
  have hcomp := h hab
  funext i
  simpa using congrFun hcomp (E i)

end ISDE
