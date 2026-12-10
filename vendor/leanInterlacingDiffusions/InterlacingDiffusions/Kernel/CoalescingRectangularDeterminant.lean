module

public import InterlacingDiffusions.Kernel.FlowRectangularIncrement
public import InterlacingDiffusions.Kernel.BlockFormula
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-! The determinant's rectangular finite differences use its actual row
and column multilinearity. Differentiability and law inputs are separate. -/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped BigOperators

namespace InterlacingDiffusions

private theorem det_partial_row_difference {K : Type*} [DecidableEq K] [Fintype K]
    (A B : Matrix K K ℝ) (S : Finset K) :
    (of (S.piecewise (A - B) A)).det =
      ∑ s ∈ S.powerset, (-1 : ℝ) ^ s.card * (of (s.piecewise B A)).det := by
  let L := (Matrix.detRowAlternating : (K → ℝ) [⋀^K]→ₗ[ℝ] ℝ).toMultilinearMap
  have h := L.map_piecewise_add (fun i j => -B i j) (fun i j => A i j) S
  have hm : (S.piecewise ((fun i j => -B i j) + (fun i j => A i j)) (fun i j => A i j)) =
      S.piecewise (A - B) A := by
    funext i j
    by_cases hi : i ∈ S
    · simp [Finset.piecewise, hi, Matrix.sub_apply]
      ring
    · simp [Finset.piecewise, hi]
  rw [hm] at h
  change L (S.piecewise (A - B) A) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro s _
  have hs := L.map_piecewise_smul (fun _ => (-1 : ℝ)) (s.piecewise B A) s
  have hs' : (s.piecewise (fun i => (-1 : ℝ) • s.piecewise B A i) (s.piecewise B A)) =
      s.piecewise (-B) A := by
    funext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, Matrix.neg_apply]
  rw [hs', Finset.prod_const, smul_eq_mul] at hs
  exact hs

private theorem det_partial_row_difference_sum {K J : Type*} [DecidableEq K] [Fintype K]
    [DecidableEq J] [Fintype J] (A B : Matrix K K ℝ) (e : J ↪ K) :
    (of ((Finset.univ.map e).piecewise (A - B) A)).det =
      ∑ s : Finset J, (-1 : ℝ) ^ s.card * (of ((s.map e).piecewise B A)).det := by
  rw [det_partial_row_difference]
  simp only [Finset.map_eq_image, Finset.powerset_image, Finset.powerset_univ]
  have hi : Function.Injective (fun s : Finset J => s.image e) := by
    intro s t h
    apply (Finset.map_injective e)
    simpa only [Finset.map_eq_image] using h
  rw [Finset.sum_image hi.injOn]
  apply Finset.sum_congr rfl
  intro s _
  have heq : s.image e = s.map e := (Finset.map_eq_image _ _).symm
  have hcard : (s.image e).card = s.card := by rw [heq, Finset.card_map]
  change (-1 : ℝ) ^ (s.image e).card * _ = _
  rw [hcard]
  exact congrArg (fun u : Finset K => (-1 : ℝ) ^ s.card *
    (of (u.piecewise (fun i j => B i j) (fun i j => A i j))).det) heq

private theorem det_partial_column_difference_sum {K J : Type*} [DecidableEq K] [Fintype K]
    [DecidableEq J] [Fintype J] (A B : Matrix K K ℝ) (e : J ↪ K) :
    ((of ((Finset.univ.map e).piecewise (Aᵀ - Bᵀ) Aᵀ))ᵀ).det =
      ∑ s : Finset J, (-1 : ℝ) ^ s.card * ((of ((s.map e).piecewise Bᵀ Aᵀ))ᵀ).det := by
  simpa only [Matrix.det_transpose] using det_partial_row_difference_sum Aᵀ Bᵀ e

/-- Simultaneous row and column regrouping of the scalar flow CDF matrix. -/
def groupedFlowCDFMatrix {ι κ : Type*} (shift : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (F : ℝ → ℝ → ℝ) (x xp : ι → ℝ) (y yp : κ → ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fun i j => F (Sum.elim x y i) (Sum.elim xp yp j) - shift i j

/-- Actual terminal-X finite differences in the grouped CDF matrix. -/
def flowCDFColumnDifferences {ι κ : Type*} (shift : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (F : ℝ → ℝ → ℝ) (x lX uX : ι → ℝ) (y yp : κ → ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fun i j => match j with
  | .inl j => F (Sum.elim x y i) (uX j) - F (Sum.elim x y i) (lX j)
  | .inr j => F (Sum.elim x y i) (yp j) - shift i (.inr j)

/-- The exact grouped matrix of the rectangle differences. C uses both
a negative starting-Y difference and a positive terminal-X difference. -/
def flowCDFRectangleMatrix {ι κ : Type*} (shift : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (F : ℝ → ℝ → ℝ) (x lX uX : ι → ℝ) (lY uY yp : κ → ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fun i j => match i with
  | .inl i => flowCDFColumnDifferences shift F x lX uX lY yp (.inl i) j
  | .inr i => flowCDFColumnDifferences shift F x lX uX lY yp (.inr i) j -
      flowCDFColumnDifferences shift F x lX uX uY yp (.inr i) j

private theorem det_flowCDFColumnDifferences {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (shift : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (F : ℝ → ℝ → ℝ) (x lX uX : ι → ℝ) (y yp : κ → ℝ) :
    (flowCDFColumnDifferences shift F x lX uX y yp).det =
      ∑ s : Finset ι, (-1 : ℝ) ^ s.card * (groupedFlowCDFMatrix shift F x
        (s.piecewise lX uX) y yp).det := by
  let M := groupedFlowCDFMatrix shift F x
  have h := det_partial_column_difference_sum (M uX y yp) (M lX y yp) (Function.Embedding.inl : ι ↪ ι ⊕ κ)
  have hL : ((of ((Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)).piecewise
      ((M uX y yp)ᵀ - (M lX y yp)ᵀ) (M uX y yp)ᵀ))ᵀ) =
        flowCDFColumnDifferences shift F x lX uX y yp := by
    ext i j
    cases j with
    | inl j =>
      simp [M, groupedFlowCDFMatrix, flowCDFColumnDifferences, Finset.piecewise,
        Finset.mem_map]
    | inr j => simp [M, groupedFlowCDFMatrix, flowCDFColumnDifferences, Finset.piecewise,
        Finset.mem_map]
  rw [hL] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro s _
  congr 2
  ext i j
  cases j with
  | inl j => by_cases hj : j ∈ s <;>
      simp [M, groupedFlowCDFMatrix, Finset.piecewise, Finset.mem_map, hj]
  | inr j => simp [M, groupedFlowCDFMatrix, Finset.piecewise, Finset.mem_map]

/-- The signed corner sum of the grouped CDF determinants is precisely the
determinant of the actual rectangular differences. -/
theorem finiteMixedDifference_flowCDF_det {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (shift : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (F : ℝ → ℝ → ℝ) (x lX uX : ι → ℝ) (lY uY yp : κ → ℝ) :
    finiteMixedDifference (fun s : Finset (ι ⊕ κ) => (groupedFlowCDFMatrix shift F x
      (s.toLeft.piecewise lX uX) (s.toRight.piecewise uY lY) yp).det) =
      (flowCDFRectangleMatrix shift F x lX uX lY uY yp).det := by
  let M := fun y => flowCDFColumnDifferences shift F x lX uX y yp
  let emb : κ ↪ ι ⊕ κ := Function.Embedding.inr
  have h := det_partial_row_difference_sum (M lY) (M uY) emb
  have hL : (of ((Finset.univ.map emb).piecewise (M lY - M uY) (M lY))) =
      flowCDFRectangleMatrix shift F x lX uX lY uY yp := by
    ext i j
    cases i <;> simp [M, emb, flowCDFRectangleMatrix, Finset.piecewise, Finset.mem_map]
  rw [hL] at h
  have hRows : (flowCDFRectangleMatrix shift F x lX uX lY uY yp).det =
      ∑ s : Finset κ, (-1 : ℝ) ^ s.card * (M (s.piecewise uY lY)).det := by
    rw [h]
    apply Finset.sum_congr rfl
    intro s _
    congr 2
    ext i j
    cases i with
    | inl i => simp [M, emb, flowCDFColumnDifferences, Finset.piecewise, Finset.mem_map]
    | inr i => by_cases hi : i ∈ s <;>
        cases j <;> simp [M, emb, flowCDFColumnDifferences, Finset.piecewise, Finset.mem_map, hi]
  rw [hRows]
  simp_rw [M, det_flowCDFColumnDifferences shift F x lX uX _ yp, Finset.mul_sum]
  rw [finiteMixedDifference, Finset.powerset_univ]
  let G : Finset ι × Finset κ → ℝ := fun p => (-1 : ℝ) ^ (p.1.card + p.2.card) *
    (groupedFlowCDFMatrix shift F x (p.1.piecewise lX uX) (p.2.piecewise uY lY) yp).det
  calc
    (∑ s : Finset (ι ⊕ κ), (-1 : ℝ) ^ s.card * (groupedFlowCDFMatrix shift F x
        (s.toLeft.piecewise lX uX) (s.toRight.piecewise uY lY) yp).det) =
        ∑ p : Finset ι × Finset κ, G p :=
      Fintype.sum_equiv Finset.sumEquiv.toEquiv _ G (fun s => by
        change (-1 : ℝ) ^ s.card * _ = (-1 : ℝ) ^ (s.toLeft.card + s.toRight.card) * _
        rw [Finset.card_toLeft_add_card_toRight]
        rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      simp only [G, pow_add]
      ring

/-- If the actual joint flow identifies the corner CDFs in the rectangle,
the determinant of the mixed differences is nonnegative. -/
theorem flowCDFRectangle_det_nonneg_of_corner_laws
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure P]
    (Φ : ℝ → Ω → ℝ) (shift : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (F : ℝ → ℝ → ℝ) (x lX uX : ι → ℝ) (lY uY yp : κ → ℝ)
    (hX : ∀ i, lX i ≤ uX i) (hY : ∀ j, lY j ≤ uY j)
    (hMeas : ∀ u v : ℝ, MeasurableSet {ω | Φ u ω ≤ v})
    (hMono : ∀ᵐ ω ∂P, Monotone (fun z => Φ z ω))
    (hCorner : ∀ s : Finset (ι ⊕ κ), (groupedFlowCDFMatrix shift F x
      (s.toLeft.piecewise lX uX) (s.toRight.piecewise uY lY) yp).det =
        P.real {ω | (∀ i, Φ (x i) ω ≤ s.toLeft.piecewise lX uX i) ∧
          (∀ j, Φ (s.toRight.piecewise uY lY j) ω ≤ yp j)}) :
    0 ≤ (flowCDFRectangleMatrix shift F x lX uX lY uY yp).det := by
  rw [← finiteMixedDifference_flowCDF_det]
  simp only [hCorner, Finset.piecewise, Finset.mem_toLeft, Finset.mem_toRight]
  rw [flow_mixedDifference_eq_rectangle_probability P Φ x lX uX yp lY uY hX hY hMeas hMono]
  exact ENNReal.toReal_nonneg

end InterlacingDiffusions
