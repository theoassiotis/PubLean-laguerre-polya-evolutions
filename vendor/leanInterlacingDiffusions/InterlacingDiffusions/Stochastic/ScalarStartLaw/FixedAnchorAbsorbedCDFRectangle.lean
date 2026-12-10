module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedCDFRestriction
public import InterlacingDiffusions.Kernel.FlowBlockPositivity

/-! The physical compact coalescing sample gives the mixed rectangle
probability, using only finite joint laws and ordered finite restrictions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- One source corner chooses the upper start in each selected Y rank.
The order of both levels is enumerated by the same rank equivalence. -/
def flowCDFCornerIndices {ι κ : Type*} [DecidableEq κ] {m N : ℕ}
    (r : Fin m ≃ ι ⊕ κ) (x : ι → Fin N) (lY uY : κ → Fin N)
    (s : Finset (ι ⊕ κ)) : Fin m → Fin N :=
  Sum.elim x (s.toRight.piecewise uY lY) ∘ r

/-- Terminal X thresholds decrease in the selected corner, while
terminal Y thresholds are shared by all corners. -/
def flowCDFCornerThresholds {ι κ : Type*} [DecidableEq ι] {m : ℕ}
    (r : Fin m ≃ ι ⊕ κ) (lX uX : ι → ℝ) (yp : κ → ℝ)
    (s : Finset (ι ⊕ κ)) : Fin m → ℝ :=
  Sum.elim (s.toLeft.piecewise lX uX) yp ∘ r

namespace Stochastic.ScalarStartLaw.RegularCompactAbsorbedFamily

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {l u : ℝ}
    (G : RegularCompactAbsorbedFamily P B hB ℱ hBa hind a b l u)

/-- Finite mixed differences of the full scalar CDF have the exact joint
rectangle probability in one actual compact absorbing coalescing sample.
The rank hypotheses ensure that every corner stays in the same chamber. -/
theorem coalescingCDFRectangle_eq_probability
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {m N : ℕ}
    (j : Fin N ↪ ι) (z : Fin N → ℝ) (hz : Monotone z) (hlu : l ≤ u)
    (hzm : ∀ i, z i ∈ Icc l u) (t : ℝ≥0)
    (r : Fin m ≃ α ⊕ β) (x : α → Fin N) (lY uY : β → Fin N)
    (lX uX : α → ℝ) (yp : β → ℝ)
    (hX : ∀ i, lX i ≤ uX i) (hY : ∀ i, lY i ≤ uY i)
    (hRank : ∀ s, StrictMono (flowCDFCornerIndices r x lY uY s))
    (hTarget : ∀ s, Monotone (flowCDFCornerThresholds r lX uX yp s))
    (hTargetMem : ∀ s i, flowCDFCornerThresholds r lX uX yp s i ∈ Icc l u) :
    let V := coalescingPaths (fun k => G.path (j k) (z k)) t
    (flowCDFRectangleMatrix (flowRankShift (fun k => (r.symm k).val))
      (fullScalarCDF G.fullLaw t) (z ∘ x) lX uX (z ∘ lY) (z ∘ uY) yp).det =
      P.real {ω | (∀ i, lX i < V ω (x i) ∧ V ω (x i) ≤ uX i) ∧
        (∀ i, V ω (lY i) ≤ yp i ∧ yp i < V ω (uY i))} := by
  let X := fun k => G.path (j k) (z k)
  let V := coalescingPaths X t
  let shift := flowRankShift (fun k => (r.symm k).val)
  let F := fullScalarCDF G.fullLaw t
  let A : (α ⊕ β) → Set Ω := Sum.elim
    (fun i => {ω | V ω (x i) ≤ uX i}) (fun i => {ω | V ω (lY i) ≤ yp i})
  let C : (α ⊕ β) → Set Ω := Sum.elim
    (fun i => {ω | V ω (x i) ≤ lX i}) (fun i => {ω | V ω (uY i) ≤ yp i})
  have hVa : Measurable V := ((coalescingPaths_stronglyAdapted ℱ X
    (fun k => G.adapted (j k) (z k)) (fun k => G.continuous_path (j k) (z k)) t).mono
    (ℱ.le t)).measurable
  have hVM (k : Fin N) (v : ℝ) : MeasurableSet {ω | V ω k ≤ v} :=
    measurableSet_le ((measurable_pi_apply k).comp hVa) measurable_const
  have hA (q : α ⊕ β) : MeasurableSet (A q) := by
    rcases q with i | i
    · exact hVM (x i) (uX i)
    · exact hVM (lY i) (yp i)
  have hC (q : α ⊕ β) : MeasurableSet (C q) := by
    rcases q with i | i
    · exact hVM (x i) (lX i)
    · exact hVM (uY i) (yp i)
  have hOrd (ω : Ω) : Monotone (V ω) :=
    coalescingPaths_monotone X (fun k => G.continuous_path (j k) (z k)) ω
      (fun i k hik => by simpa only [X,G.initial] using hz hik) t
  have hNested : ∀ᵐ ω ∂P, ∀ k, ω ∈ C k → ω ∈ A k := Eventually.of_forall fun ω q hq => by
    rcases q with i | i
    · exact (show V ω (x i) ≤ lX i from hq).trans (hX i)
    · exact (hOrd ω (hY i)).trans (show V ω (uY i) ≤ yp i from hq)
  have hCorner (s : Finset (α ⊕ β)) :
      (groupedFlowCDFMatrix shift F (z ∘ x) (s.toLeft.piecewise lX uX)
        (s.toRight.piecewise (z ∘ uY) (z ∘ lY)) yp).det =
      P.real (⋂ k, if k ∈ s then C k else A k) := by
    let e : Fin m ↪o Fin N := OrderEmbedding.ofStrictMono
      (flowCDFCornerIndices r x lY uY s) (hRank s)
    let v := flowCDFCornerThresholds r lX uX yp s
    have hCDF := G.restricted_coalescingCDF j z hz hlu hzm t e v (hTargetMem s) (hTarget s)
    let M := groupedFlowCDFMatrix shift F (z ∘ x) (s.toLeft.piecewise lX uX)
      (s.toRight.piecewise (z ∘ uY) (z ∘ lY)) yp
    have hArg (i : Fin m) :
        Sum.elim (z ∘ x) (s.toRight.piecewise (z ∘ uY) (z ∘ lY)) (r i) = z (e i) := by
      change _ = z (flowCDFCornerIndices r x lY uY s i)
      cases h : r i with
      | inl k => simp only [h,Sum.elim_inl,flowCDFCornerIndices,comp_apply]
      | inr k =>
        by_cases hk : k ∈ s.toRight <;>
          simp only [h,Sum.elim_inr,flowCDFCornerIndices,comp_apply,Finset.piecewise,hk,
            ite_true,ite_false]
    have hMat : M.submatrix r r = coalescingCDFMatrix F (z ∘ e) v := by
      ext i k
      simp only [M,Matrix.submatrix_apply,groupedFlowCDFMatrix,hArg,coalescingCDFMatrix,
        comp_apply]
      change F (z (e i)) (v k) - shift (r i) (r k) = _
      simp only [shift,flowRankShift,Equiv.symm_apply_apply,Fin.lt_def]
    have hDet : M.det = coalescingCDFDet F (z ∘ e) v :=
      (Matrix.det_submatrix_equiv_self r M).symm.trans (congrArg Matrix.det hMat)
    rw [show (groupedFlowCDFMatrix shift F (z ∘ x) (s.toLeft.piecewise lX uX)
      (s.toRight.piecewise (z ∘ uY) (z ∘ lY)) yp).det = M.det from rfl,hDet,hCDF]
    congr 1
    ext ω
    simp only [mem_ofPred_eq,mem_iInter]
    have hEval (k : Fin m) :
        V ω (e k) ≤ v k ↔ ω ∈ (if r k ∈ s then C (r k) else A (r k)) := by
      change V ω (flowCDFCornerIndices r x lY uY s k) ≤ flowCDFCornerThresholds r lX uX yp s k ↔ _
      cases h : r k with
      | inl i =>
        by_cases hi : Sum.inl i ∈ s <;>
          simp only [h,hi,ite_true,ite_false,flowCDFCornerIndices,flowCDFCornerThresholds,
            comp_apply,Sum.elim_inl,Finset.piecewise,Finset.mem_toLeft,C,A,mem_ofPred_eq]
      | inr i =>
        by_cases hi : Sum.inr i ∈ s <;>
          simp only [h,hi,ite_true,ite_false,flowCDFCornerIndices,flowCDFCornerThresholds,
            comp_apply,Sum.elim_inr,Finset.piecewise,Finset.mem_toRight,C,A,mem_ofPred_eq]
    exact ⟨fun h k => by simpa only [Equiv.apply_symm_apply] using (hEval (r.symm k)).mp (h _),
      fun h k => (hEval k).mpr (h (r k))⟩
  have hBox : (⋂ k, A k \ C k) =
      {ω | (∀ i, lX i < V ω (x i) ∧ V ω (x i) ≤ uX i) ∧
        (∀ i, V ω (lY i) ≤ yp i ∧ yp i < V ω (uY i))} := by
    ext ω
    simp only [mem_iInter,mem_ofPred_eq,Sum.forall,Set.mem_sdiff,A,C,Sum.elim_inl,Sum.elim_inr,not_le]
    constructor <;> rintro ⟨hL,hR⟩ <;> exact ⟨fun i => (hL i).symm,hR⟩
  change (flowCDFRectangleMatrix shift F (z ∘ x) lX uX (z ∘ lY) (z ∘ uY) yp).det = _
  rw [← finiteMixedDifference_flowCDF_det]
  simp_rw [hCorner]
  rw [finiteMixedDifference_eq_measureReal_inter_sdiff P A C hA hC hNested,hBox]

end Stochastic.ScalarStartLaw.RegularCompactAbsorbedFamily
end InterlacingDiffusions
