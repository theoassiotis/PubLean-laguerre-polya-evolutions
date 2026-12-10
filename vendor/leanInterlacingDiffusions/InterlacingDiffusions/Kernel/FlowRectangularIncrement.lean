module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! The mixed rectangle increment in the positivity argument. A single
monotone random map supplies every corner event. Expanding the joint
rectangle indicator proves its probability identity. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators

namespace InterlacingDiffusions

/-- The signed corner sum with the lower event selected on the subset `s`. -/
def finiteMixedDifference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset ι).powerset, (-1 : ℝ) ^ s.card * f s

private theorem prod_sub_eq_cornerSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) :
    (∏ i, (a i - b i)) = finiteMixedDifference (fun s => ∏ i, if i ∈ s then b i else a i) := by
  rw [Finset.prod_sub, finiteMixedDifference]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  have hsplit : (∏ i, if i ∈ s then b i else a i) =
      (∏ i ∈ (Finset.univ : Finset ι) \ s, a i) * ∏ i ∈ s, b i := by
    rw [← Finset.prod_sdiff (f := fun i => if i ∈ s then b i else a i) hsub]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [(Finset.mem_sdiff.mp hi).2]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [hi]
  rw [hsplit, mul_assoc]

private theorem indicator_iInter_eq_prod {Ω ι : Type*} [Fintype ι]
    (A : ι → Set Ω) (ω : Ω) :
    (⋂ i, A i).indicator (fun _ => (1 : ℝ)) ω = ∏ i, (A i).indicator (fun _ => 1) ω := by
  classical
  simp only [Set.indicator, mem_iInter, Fintype.prod_boole]

private theorem indicator_sdiff_eq_sub {Ω : Type*} {A B : Set Ω} {ω : Ω}
    (hsub : ω ∈ B → ω ∈ A) :
    (A \ B).indicator (fun _ => (1 : ℝ)) ω =
      A.indicator (fun _ => 1) ω - B.indicator (fun _ => 1) ω := by
  by_cases hb : ω ∈ B
  · simp [Set.indicator, hb, hsub hb]
  · by_cases ha : ω ∈ A <;> simp [Set.indicator, hb, ha]

/-- The signed corner probability sum is the actual joint probability of
the rectangle differences. Nested events are required on a common
full-measure set. -/
theorem finiteMixedDifference_eq_measureReal_inter_sdiff
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsFiniteMeasure P] (A B : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hsub : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → ω ∈ A i) :
    finiteMixedDifference (fun s => P.real (⋂ i, if i ∈ s then B i else A i)) =
      P.real (⋂ i, A i \ B i) := by
  let C : Finset ι → Set Ω := fun s => ⋂ i, if i ∈ s then B i else A i
  let Q : Set Ω := ⋂ i, A i \ B i
  have hC (s : Finset ι) : MeasurableSet (C s) := by
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ s <;> simp [hi,hA,hB]
  have hQ : MeasurableSet Q := MeasurableSet.iInter (fun i => (hA i).diff (hB i))
  let G : Finset ι → Ω → ℝ := fun s ω => (-1 : ℝ) ^ s.card *
    (C s).indicator (fun _ => 1) ω
  have hG (s : Finset ι) : Integrable (G s) P :=
    ((integrable_const (1 : ℝ)).indicator (hC s)).const_mul _
  calc
    finiteMixedDifference (fun s => P.real (C s)) =
        ∑ s ∈ (Finset.univ : Finset ι).powerset, ∫ ω, G s ω ∂P := by
      unfold finiteMixedDifference
      apply Finset.sum_congr rfl
      intro s _
      have hI : (∫ ω, (C s).indicator (fun _ => (1 : ℝ)) ω ∂P) = P.real (C s) :=
        integral_indicator_one (hC s)
      rw [show (∫ ω, G s ω ∂P) = (-1 : ℝ) ^ s.card *
            (∫ ω, (C s).indicator (fun _ => 1) ω ∂P) from integral_const_mul _ _,
        hI]
    _ = ∫ ω, ∑ s ∈ (Finset.univ : Finset ι).powerset, G s ω ∂P :=
      (integral_finsetSum _ (fun s _ => hG s)).symm
    _ = ∫ ω, Q.indicator (fun _ => (1 : ℝ)) ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hsub] with ω hw
      rw [show Q.indicator (fun _ => (1 : ℝ)) ω =
        ∏ i, (A i \ B i).indicator (fun _ => 1) ω from indicator_iInter_eq_prod _ _]
      simp_rw [indicator_sdiff_eq_sub (hw _), prod_sub_eq_cornerSum, finiteMixedDifference]
      apply Finset.sum_congr rfl
      intro s _
      unfold G
      rw [show (C s).indicator (fun _ => (1 : ℝ)) ω =
        ∏ i, (if i ∈ s then B i else A i).indicator (fun _ => 1) ω
        from indicator_iInter_eq_prod _ _]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]
    _ = P.real Q := integral_indicator_one hQ

/-- The mixed increment from Section 2.1 is an actual rectangle
probability. Terminal X thresholds increase, while initial Y arguments
decrease. A shared monotonically ordered flow supplies all corners. -/
theorem flow_mixedDifference_eq_rectangle_probability
    {Ω ι κ E : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [LinearOrder E]
    (P : Measure Ω) [IsFiniteMeasure P] (Φ : E → Ω → E)
    (x lX uX : ι → E) (yTerminal lY uY : κ → E)
    (hX : ∀ i, lX i ≤ uX i) (hY : ∀ j, lY j ≤ uY j)
    (hMeas : ∀ start target : E, MeasurableSet {ω | Φ start ω ≤ target})
    (hMono : ∀ᵐ ω ∂P, Monotone (fun z => Φ z ω)) :
    finiteMixedDifference (fun s : Finset (ι ⊕ κ) => P.real
      {ω | (∀ i, Φ (x i) ω ≤ (if Sum.inl i ∈ s then lX i else uX i)) ∧
        (∀ j, Φ (if Sum.inr j ∈ s then uY j else lY j) ω ≤ yTerminal j)}) =
      P.real {ω | (∀ i, lX i < Φ (x i) ω ∧ Φ (x i) ω ≤ uX i) ∧
        (∀ j, Φ (lY j) ω ≤ yTerminal j ∧ yTerminal j < Φ (uY j) ω)} := by
  let A : (ι ⊕ κ) → Set Ω := Sum.elim
    (fun i => {ω | Φ (x i) ω ≤ uX i}) (fun j => {ω | Φ (lY j) ω ≤ yTerminal j})
  let B : (ι ⊕ κ) → Set Ω := Sum.elim
    (fun i => {ω | Φ (x i) ω ≤ lX i}) (fun j => {ω | Φ (uY j) ω ≤ yTerminal j})
  have hA (k : ι ⊕ κ) : MeasurableSet (A k) := by
    rcases k with i | j
    exacts [hMeas (x i) (uX i), hMeas (lY j) (yTerminal j)]
  have hB (k : ι ⊕ κ) : MeasurableSet (B k) := by
    rcases k with i | j
    exacts [hMeas (x i) (lX i), hMeas (uY j) (yTerminal j)]
  have hsub : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → ω ∈ A i := by
    filter_upwards [hMono] with ω hw i hi
    rcases i with i | j
    · exact (show Φ (x i) ω ≤ lX i from hi).trans (hX i)
    · exact (hw (hY j)).trans (show Φ (uY j) ω ≤ yTerminal j from hi)
  have hCorner (s : Finset (ι ⊕ κ)) :
      (⋂ k, if k ∈ s then B k else A k) =
        {ω | (∀ i, Φ (x i) ω ≤ (if Sum.inl i ∈ s then lX i else uX i)) ∧
          (∀ j, Φ (if Sum.inr j ∈ s then uY j else lY j) ω ≤ yTerminal j)} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, Sum.forall]
    constructor <;> rintro ⟨hl,hr⟩
    · refine ⟨fun i => ?_, fun j => ?_⟩
      · by_cases hi : Sum.inl i ∈ s <;> simpa [hi,A,B] using hl i
      · by_cases hj : Sum.inr j ∈ s <;> simpa [hj,A,B] using hr j
    · refine ⟨fun i => ?_, fun j => ?_⟩
      · by_cases hi : Sum.inl i ∈ s <;> simpa [hi,A,B] using hl i
      · by_cases hj : Sum.inr j ∈ s <;> simpa [hj,A,B] using hr j
  have hBox :
      (⋂ k, A k \ B k) =
        {ω | (∀ i, lX i < Φ (x i) ω ∧ Φ (x i) ω ≤ uX i) ∧
          (∀ j, Φ (lY j) ω ≤ yTerminal j ∧ yTerminal j < Φ (uY j) ω)} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, Sum.forall, Set.mem_sdiff, A,B,Sum.elim_inl,Sum.elim_inr,
      not_le]
    constructor <;> rintro ⟨hleft,hright⟩ <;> exact ⟨fun i => (hleft i).symm, hright⟩
  simpa only [hCorner, hBox] using finiteMixedDifference_eq_measureReal_inter_sdiff P A B hA hB hsub

end InterlacingDiffusions
