module

public import InverseWishart.PositiveProduct
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Symmetric densities on the ordered positive chamber in Sections 2 and 4. -/

@[expose] public section

open scoped BigOperators Classical
open Equiv Set MeasureTheory

namespace InverseWishart

private theorem measurableSet_strictAnti (n : ℕ) :
    MeasurableSet {x : Fin n → Positive | StrictAnti x} := by
  have h : {x : Fin n → Positive | StrictAnti x} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {x | (x j).val < (x i).val} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, StrictAnti]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt
      (measurable_subtype_coe.comp (measurable_pi_apply j))
      (measurable_subtype_coe.comp (measurable_pi_apply i))

/-- A symmetric integrable function vanishing at ties has (n!) times its ordered integral. -/
theorem integral_eq_factorial_mul_integral_antitone {n : ℕ}
    (f : (Fin n → Positive) → ℝ)
    (hf : Integrable f (Measure.pi fun _ : Fin n => positiveLebesgue))
    (hsym : ∀ (σ : Perm (Fin n)) (x : Fin n → Positive), f (x ∘ σ) = f x)
    (htie : ∀ x, ¬Function.Injective x → f x = 0) :
    (∫ x, f x ∂(Measure.pi fun _ : Fin n => positiveLebesgue)) =
      (n.factorial : ℝ) *
        ∫ x in {x : Fin n → Positive | Antitone x}, f x
          ∂(Measure.pi fun _ : Fin n => positiveLebesgue) := by
  let μ := Measure.pi fun _ : Fin n => positiveLebesgue
  let C : Set (Fin n → Positive) := {x | StrictAnti x}
  let e (σ : Perm (Fin n)) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => Positive) σ.symm
  have he (σ : Perm (Fin n)) (x : Fin n → Positive) : e σ x = x ∘ σ := by
    funext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  let S (σ : Perm (Fin n)) := e σ ⁻¹' C
  have hm (σ : Perm (Fin n)) : MeasurePreserving (e σ) μ μ :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => positiveLebesgue) σ.symm
  have hs (σ : Perm (Fin n)) : MeasurableSet (S σ) :=
    (measurableSet_strictAnti n).preimage (hm σ).measurable
  have hinj {x : Fin n → Positive} {σ : Perm (Fin n)} (hx : Function.Injective (x ∘ σ)) :
      Function.Injective x := by
    intro a b hab
    have h := hx (a₁ := σ.symm a) (a₂ := σ.symm b) (by simpa using hab)
    exact σ.symm.injective h
  have hd : Pairwise (fun σ τ => Disjoint (S σ) (S τ)) := by
    intro σ τ hst
    rw [Set.disjoint_left]
    intro x hx hy
    have hx' : StrictAnti (x ∘ σ) := by simpa only [S, mem_preimage, C, mem_ofPred_eq, he] using hx
    have hy' : StrictAnti (x ∘ τ) := by simpa only [S, mem_preimage, C, mem_ofPred_eq, he] using hy
    have hi : Function.Injective x := hinj hx'.injective
    apply hst
    apply Equiv.ext
    intro i
    exact hi (congrFun (Tuple.unique_antitone hx'.antitone hy'.antitone) i)
  have hU : (⋃ σ, S σ) = {x : Fin n → Positive | Function.Injective x} := by
    ext x
    simp only [mem_iUnion, S, mem_preimage, C, mem_ofPred_eq, he]
    constructor
    · rintro ⟨σ, hσ⟩
      exact hinj hσ.injective
    · intro hx
      let σ := Tuple.sort (fun i => OrderDual.toDual (x i))
      have ha : Antitone (x ∘ σ) := Tuple.monotone_sort (fun i => OrderDual.toDual (x i))
      exact ⟨σ, ha.strictAnti_of_injective (hx.comp σ.injective)⟩
  have hi (σ : Perm (Fin n)) :
      (∫ x in S σ, f x ∂μ) = ∫ x in C, f x ∂μ := by
    calc
      _ = ∫ x in S σ, f (e σ x) ∂μ := by simp only [he, hsym]
      _ = _ := (hm σ).setIntegral_preimage_emb (e σ).measurableEmbedding f C
  have hstrict : (∫ x in C, f x ∂μ) =
      ∫ x in {x : Fin n → Positive | Antitone x}, f x ∂μ := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_antitone.measurableSet
    · exact fun _ hx => StrictAnti.antitone hx
    · intro x hx
      exact htie x (fun hj => hx.2 (Antitone.strictAnti_of_injective hx.1 hj))
  calc
    (∫ x, f x ∂μ) = ∫ x in ⋃ σ, S σ, f x ∂μ := by
      rw [hU]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => htie x hx)).symm
    _ = ∑ σ, ∫ x in S σ, f x ∂μ :=
      integral_iUnion_fintype hs hd (fun _ => hf.integrableOn)
    _ = (n.factorial : ℝ) * ∫ x in {x : Fin n → Positive | Antitone x}, f x ∂μ := by
      simp [hi, hstrict, Fintype.card_perm, nsmul_eq_mul]

end InverseWishart
