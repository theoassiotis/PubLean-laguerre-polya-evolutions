module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeRectangle
public import Mathlib.Data.Finset.Sort

/-! Compactly sorted candidate ranks discharge the common finite sample
requirements when the two levels stay in one fixed source chamber. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Ordered terminal windows give ordered thresholds at every corner. -/
theorem flowCDFCornerThresholds_monotone_of_separation
    {α β : Type*} [DecidableEq α] {m : ℕ} (r : Fin m ≃ α ⊕ β)
    (lX uX : α → ℝ) (yp : β → ℝ) (hX : ∀ i, lX i ≤ uX i)
    (hSep : ∀ ⦃i j⦄, i < j →
      Sum.elim uX yp (r i) ≤ Sum.elim lX yp (r j)) (s : Finset (α ⊕ β)) :
    Monotone (flowCDFCornerThresholds r lX uX yp s) := by
  have hBounds (k : Fin m) :
      Sum.elim lX yp (r k) ≤ flowCDFCornerThresholds r lX uX yp s k ∧
        flowCDFCornerThresholds r lX uX yp s k ≤ Sum.elim uX yp (r k) := by
    unfold flowCDFCornerThresholds
    cases hk : r k with
    | inl i =>
      by_cases hi : i ∈ s.toLeft
      · simpa only [comp_apply,hk,Sum.elim_inl,Finset.piecewise,ite_eq_left hi] using ⟨le_rfl,hX i⟩
      · simpa only [comp_apply,hk,Sum.elim_inl,Finset.piecewise,ite_eq_right hi] using ⟨hX i,le_rfl⟩
    | inr i => simp only [comp_apply,hk,Sum.elim_inr,le_refl,and_self]
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (hBounds i).2.trans ((hSep h).trans (hBounds j).1)

namespace Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

/-- The genuine full absorbed scalar CDF gives a positive rectangle
determinant whenever the ordered source and terminal windows are separated.
All finite candidate starts are sorted into one common sample. -/
theorem absorbedRealCDFRectangle_det_mem_Icc_of_rank_separation
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {m : ℕ}
    (t : ℝ≥0) (r : Fin m ≃ α ⊕ β) (x : α → I) (lY uY : β → I)
    (lX uX : α → ℝ) (yp : β → ℝ)
    (hX : ∀ i, lX i ≤ uX i) (hY : ∀ i, lY i ≤ uY i)
    (hSource : ∀ ⦃i j⦄, i < j →
      Sum.elim x uY (r i) < Sum.elim x lY (r j))
    (hTarget : ∀ ⦃i j⦄, i < j →
      Sum.elim uX yp (r i) ≤ Sum.elim lX yp (r j))
    (hL : ∀ i, lX i ∈ I) (hU : ∀ i, uX i ∈ I) (hP : ∀ i, yp i ∈ I) :
    (flowCDFRectangleMatrix (flowRankShift (fun k => (r.symm k).val))
      (F.absorbedRealCDF t) (fun i => (x i).val) lX uX
      (fun i => (lY i).val) (fun i => (uY i).val) yp).det ∈ Icc (0 : ℝ) 1 := by
  classical
  let S := (Finset.univ.image x ∪ Finset.univ.image lY) ∪ Finset.univ.image uY
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let Z (k : Fin S.card) := (e k).val
  have hXm (i : α) : x i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hLm (i : β) : lY i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hUm (i : β) : uY i ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let X (i : α) := e.symm ⟨x i,hXm i⟩
  let L (i : β) := e.symm ⟨lY i,hLm i⟩
  let U (i : β) := e.symm ⟨uY i,hUm i⟩
  have hZX (i : α) : Z (X i) = x i := congrArg Subtype.val (e.apply_symm_apply ⟨x i,hXm i⟩)
  have hZL (i : β) : Z (L i) = lY i := congrArg Subtype.val (e.apply_symm_apply ⟨lY i,hLm i⟩)
  have hZU (i : β) : Z (U i) = uY i := congrArg Subtype.val (e.apply_symm_apply ⟨uY i,hUm i⟩)
  have hZ : StrictMono Z := fun _ _ hij => e.strictMono hij
  have hLU (i : β) : L i ≤ U i := by
    apply hZ.le_iff_le.mp
    simpa only [hZL,hZU] using hY i
  have hRank (s : Finset (α ⊕ β)) : StrictMono (flowCDFCornerIndices r X L U s) := by
    have hBounds (k : Fin m) :
        Sum.elim x lY (r k) ≤ Z (flowCDFCornerIndices r X L U s k) ∧
          Z (flowCDFCornerIndices r X L U s k) ≤ Sum.elim x uY (r k) := by
      unfold flowCDFCornerIndices
      cases hk : r k with
      | inl i => simp only [comp_apply,hk,Sum.elim_inl,hZX,le_refl,and_self]
      | inr i =>
        by_cases hi : i ∈ s.toRight
        · simpa only [comp_apply,hk,Sum.elim_inr,Finset.piecewise,ite_eq_left hi,hZU] using ⟨hY i,le_rfl⟩
        · simpa only [comp_apply,hk,Sum.elim_inr,Finset.piecewise,ite_eq_right hi,hZL] using ⟨le_rfl,hY i⟩
    intro i j hij
    apply hZ.lt_iff_lt.mp
    exact (hBounds i).2.trans_lt ((hSource hij).trans_le (hBounds j).1)
  have h := F.absorbedRealCDFRectangle_det_mem_Icc R hc hnull Z
    (fun _ _ hij => hZ.monotone hij) t r X L U lX uX yp hX hLU hRank
    (flowCDFCornerThresholds_monotone_of_separation r lX uX yp hX hTarget) hL hU hP
  simpa only [hZX,hZL,hZU] using h

end Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions
