module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCDFRestrictionPivot
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Fin.Basic

/-! Ordered finite restriction follows from the source CDF itself.
For an omitted rank, use the next retained upper threshold, or top if
there is no remaining constraint. -/

@[expose] public section
noncomputable section
open Set Function Filter MeasureTheory

namespace InterlacingDiffusions

/-- The strongest available upper threshold at or to the right of a rank.
An empty set of future constraints gives top. -/
def completeRankCDFThresholds {β : Type*} [CompleteLinearOrder β] {m N : ℕ}
    (e : Fin m ↪o Fin N) (v : Fin m → β) (j : Fin N) : β :=
  ⨅ i : {i : Fin m // j ≤ e i}, v i.val

theorem completeRankCDFThresholds_monotone {β : Type*} [CompleteLinearOrder β] {m N : ℕ}
    (e : Fin m ↪o Fin N) (v : Fin m → β) : Monotone (completeRankCDFThresholds e v) := by
  intro j k hjk
  apply le_iInf
  intro i
  exact iInf_le (fun i : {i : Fin m // j ≤ e i} => v i.val) ⟨i.val,hjk.trans i.property⟩

theorem completeRankCDFThresholds_apply_retained {β : Type*} [CompleteLinearOrder β] {m N : ℕ}
    (e : Fin m ↪o Fin N) (v : Fin m → β) (hv : Monotone v) (i : Fin m) :
    completeRankCDFThresholds e v (e i) = v i := by
  apply le_antisymm
  · exact iInf_le (fun j : {j : Fin m // e i ≤ e j} => v j.val) ⟨i,le_rfl⟩
  · apply le_iInf
    intro j
    exact hv (e.le_iff_le.mp j.property)

private theorem completeRankCDFThresholds_eq_next_of_omitted
    {β : Type*} [CompleteLinearOrder β] {m N : ℕ}
    (e : Fin m ↪o Fin (N+1)) (v : Fin m → β) (p : Fin N)
    (hp : ∀ i, e i ≠ p.castSucc) :
    completeRankCDFThresholds e v p.castSucc = completeRankCDFThresholds e v p.succ := by
  apply le_antisymm (completeRankCDFThresholds_monotone e v Fin.castSucc_lt_succ.le)
  apply le_iInf
  intro i
  have hi : p.succ ≤ e i.val := Fin.castSucc_lt_iff_succ_le.mp (lt_of_le_of_ne i.property (hp i.val).symm)
  exact iInf_le (fun j : {j : Fin m // p.succ ≤ e j} => v j.val) ⟨i.val,hi⟩

private theorem completeRankCDFThresholds_last_of_omitted
    {β : Type*} [CompleteLinearOrder β] {m N : ℕ}
    (e : Fin m ↪o Fin (N+1)) (v : Fin m → β)
    (hp : ∀ i, e i ≠ Fin.last N) :
    completeRankCDFThresholds e v (Fin.last N) = ⊤ := by
  apply top_unique
  apply le_iInf
  intro i
  exact (hp i.val (le_antisymm (Fin.le_last _) i.property)).elim

private theorem completeRankCDFThresholds_eq_of_succAbove
    {β : Type*} [CompleteLinearOrder β] {m N : ℕ}
    (p : Fin (N+1)) (e : Fin m ↪o Fin (N+1)) (e' : Fin m ↪o Fin N)
    (he : ∀ i, p.succAbove (e' i) = e i) (v : Fin m → β) (j : Fin N) :
    completeRankCDFThresholds e v (p.succAbove j) = completeRankCDFThresholds e' v j := by
  have hiff (i : Fin m) : p.succAbove j ≤ e i ↔ j ≤ e' i := by
    rw [← he i,Fin.succAbove_le_succAbove_iff]
  apply le_antisymm
  · apply le_iInf
    intro i
    exact iInf_le (fun i : {i : Fin m // p.succAbove j ≤ e i} => v i.val)
      ⟨i.val,(hiff i.val).mpr i.property⟩
  · apply le_iInf
    intro i
    exact iInf_le (fun i : {i : Fin m // j ≤ e' i} => v i.val)
      ⟨i.val,(hiff i.val).mp i.property⟩

private theorem rankCDFDet_completeRankCDFThresholds_surjective
    {β : Type*} [CompleteLinearOrder β] {m N : ℕ}
    (F : Fin N → β → ℝ) (e : Fin m ↪o Fin N) (he : Surjective e)
    (v : Fin m → β) (hv : Monotone v) :
    rankCDFDet F (completeRankCDFThresholds e v) = rankCDFDet (F ∘ e) v := by
  let E := Equiv.ofBijective e ⟨e.injective,he⟩
  have hM : (rankCDFMatrix F (completeRankCDFThresholds e v)).submatrix E E =
      rankCDFMatrix (F ∘ e) v := by
    ext i j
    change F (e i) (completeRankCDFThresholds e v (e j)) - (if e i < e j then 1 else 0) =
      F (e i) (v j) - (if i < j then 1 else 0)
    simp only [completeRankCDFThresholds_apply_retained e v hv,e.lt_iff_lt]
  exact (Matrix.det_submatrix_equiv_self E _).symm.trans (congrArg Matrix.det hM)

private theorem rankCDFDet_completeRankCDFThresholds_delete
    {β : Type*} [CompleteLinearOrder β] {m N : ℕ}
    (F : Fin (N+1) → β → ℝ) (hTop : ∀ i, F i ⊤ = 1)
    (e : Fin m ↪o Fin (N+1)) (v : Fin m → β) (p : Fin (N+1))
    (hp : ∀ i, e i ≠ p) :
    rankCDFDet F (completeRankCDFThresholds e v) =
      rankCDFDet (F ∘ p.succAbove) (completeRankCDFThresholds e v ∘ p.succAbove) := by
  by_cases h : p = Fin.last N
  · subst p
    apply rankCDFDet_delete_last_of_mass_one
    rw [completeRankCDFThresholds_last_of_omitted e v hp]
    exact hTop
  · let q := p.castPred h
    have hq : q.castSucc = p := Fin.castSucc_castPred p h
    have hq' : ∀ i, e i ≠ q.castSucc := fun i => hq ▸ hp i
    have hSame := completeRankCDFThresholds_eq_next_of_omitted e v q hq'
    simpa only [hq] using rankCDFDet_delete_of_eq_successor F _ q hSame

/-- The source determinant restricted to any ordered subset of its ranks.
Equal adjacent terminal cutoffs and a full-mass last cutoff suffice to
eliminate every omitted rank. -/
theorem rankCDFDet_completeRankCDFThresholds {β : Type*} [CompleteLinearOrder β] {m N : ℕ}
    (F : Fin N → β → ℝ) (hTop : ∀ i, F i ⊤ = 1)
    (e : Fin m ↪o Fin N) (v : Fin m → β) (hv : Monotone v) :
    rankCDFDet F (completeRankCDFThresholds e v) = rankCDFDet (F ∘ e) v := by
  induction N generalizing m with
  | zero =>
    exact rankCDFDet_completeRankCDFThresholds_surjective F e (fun j => Fin.elim0 j) v hv
  | succ N ih =>
    by_cases hs : Surjective e
    · exact rankCDFDet_completeRankCDFThresholds_surjective F e hs v hv
    obtain ⟨p,hp⟩ := not_forall.mp hs
    have hp' (i : Fin m) : e i ≠ p := fun h => hp ⟨i,h⟩
    choose f hf using fun i => Fin.exists_succAbove_eq (hp' i)
    have hfm : StrictMono f := by
      intro i j hij
      exact Fin.succAbove_lt_succAbove_iff.mp (by rw [hf i,hf j]; exact e.strictMono hij)
    let e' : Fin m ↪o Fin N := OrderEmbedding.ofStrictMono f hfm
    have hV : completeRankCDFThresholds e v ∘ p.succAbove = completeRankCDFThresholds e' v := by
      funext j
      exact completeRankCDFThresholds_eq_of_succAbove p e e' hf v j
    have hF : (F ∘ p.succAbove) ∘ e' = F ∘ e := by
      funext i
      exact congrArg F (hf i)
    rw [rankCDFDet_completeRankCDFThresholds_delete F hTop e v p hp',hV,
      ih (F ∘ p.succAbove) (fun i => hTop (p.succAbove i)) e' v hv,hF]

/-- If the source determinant is the full joint CDF of a common ordered
sample, it also gives the CDF of every ordered subfamily of that same
sample. This yields consistent corner probabilities on a single basis. -/
theorem rankCDFDet_restrict_ordered_sample
    {β Ω : Type*} [CompleteLinearOrder β] [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (F : Fin N → β → ℝ) (hTop : ∀ i, F i ⊤ = 1) (X : Fin N → Ω → β)
    (hX : ∀ᵐ ω ∂P, Monotone (fun i => X i ω))
    (hLaw : ∀ w : Fin N → β, Monotone w →
      rankCDFDet F w = P.real {ω | ∀ i, X i ω ≤ w i})
    (e : Fin m ↪o Fin N) (v : Fin m → β) (hv : Monotone v) :
    rankCDFDet (F ∘ e) v = P.real {ω | ∀ i, X (e i) ω ≤ v i} := by
  rw [← rankCDFDet_completeRankCDFThresholds F hTop e v hv,
    hLaw _ (completeRankCDFThresholds_monotone e v)]
  apply measureReal_congr
  filter_upwards [hX] with ω hω
  apply propext
  constructor
  · intro hw i
    exact (hw (e i)).trans_eq (completeRankCDFThresholds_apply_retained e v hv i)
  · intro h i
    apply le_iInf
    intro j
    exact (hω j.property).trans (h j.val)

end InterlacingDiffusions
