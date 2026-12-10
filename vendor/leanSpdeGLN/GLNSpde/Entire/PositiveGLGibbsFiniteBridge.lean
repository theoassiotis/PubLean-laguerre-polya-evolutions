import GLNSpde.Entire.PositiveGLGibbsFiniteReindex

/-! The finite residual reconstruction gives the exact receiving
conditional probability on decreasing edge-log bridge paths. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde
open Draft

/-- Taking ordered indices in reverse changes a strict increase into a
strict decrease. A common translation preserves every strict comparison. -/
private theorem strictMono_iff_strictAnti_reverseShiftBlock
    {n m k : ℕ} (hmk : m+k ≤ n) (z : Fin n → ℝ) (c : ℝ) :
    StrictMono (fun i : interiorBridgeBlock n m k => z i.val) ↔
      StrictAnti (fun i : Fin k => z (interiorBridgeBlockIndex hmk i.rev).val - c) := by
  let e := interiorBridgeBlockIndex hmk
  have he (i j : Fin k) : (e i).val < (e j).val ↔ i < j := by
    change m + i.val < m + j.val ↔ i.val < j.val
    omega
  constructor
  · intro h i j hij
    exact sub_lt_sub_right (h (show e j.rev < e i.rev from
      (he _ _).mpr (Fin.rev_lt_rev.mpr hij))) c
  · intro h u v huv
    obtain ⟨i, rfl⟩ := e.surjective u
    obtain ⟨j, rfl⟩ := e.surjective v
    have hij := (he i j).mp huv
    have h' := h (show j.rev < i.rev from Fin.rev_lt_rev.mpr hij)
    simp only [Fin.rev_rev] at h'
    exact (sub_lt_sub_iff_right c).mp h'

/-- The lower receiving wall, at rank `l+k`, is the last increasing
coordinate below the source block. The upper receiving wall, when present,
is the first increasing coordinate above that block. -/
private theorem reverseShiftBridgeBlock_preimage_avoiding
    {n l k : ℕ} (hrank : l+k < n) (hmk : n-(l+k)+k ≤ n)
    (θ : ℝ) (x : Fin n → ℝ) {a b : Time} (p : LogRowPath n)
    (y : Path UpsilonPlus) (c : ℝ)
    (hcoord : ∀ (i : Fin n) t, logCoordinate y i.val t = p t i.rev - c)
    (r : interiorBridgeBlock n (n-(l+k)) k → Path ℝ) :
    let m := n-(l+k)
    let S := interiorBridgeBlock n m k
    let X := globalInteriorBridgeFullExterior θ x S a b p
    (X, r) ∈ interiorGLBridgeBlockAvoidance hmk θ x a b ↔
      reverseShiftBridgeBlock c
        (interiorBridgeBlockWindow hmk a b (interiorGLBridgeReconstruction θ x S a (X, r))) ∈
      avoiding y l k a b := by
  dsimp only
  let m := n-(l+k)
  let S := interiorBridgeBlock n m k
  let X := globalInteriorBridgeFullExterior θ x S a b p
  let Y := interiorGLBridgeReconstruction θ x S a (X, r)
  let q := reverseShiftBridgeBlock c (interiorBridgeBlockWindow hmk a b Y)
  have hm : 0 < m := by dsimp [m]; omega
  have hTop : m+k < n ↔ 0 < l := by
    dsimp [m]
    omega
  let jL : Fin n := ⟨m-1, by dsimp [m]; omega⟩
  have hjL : jL ∉ S := by
    change ¬ (m ≤ m-1 ∧ m-1 < m+k)
    omega
  have hjLrev : jL = (⟨l+k, hrank⟩ : Fin n).rev := by
    apply Fin.ext
    simp only [jL, m, Fin.val_rev]
    omega
  let jU (h : 0 < l) : Fin n := ⟨m+k, hTop.mpr h⟩
  have hjU (h : 0 < l) : jU h ∉ S := by
    change ¬ (m ≤ m+k ∧ m+k < m+k)
    omega
  have hjUrev (h : 0 < l) :
      jU h = (⟨l-1, by omega⟩ : Fin n).rev := by
    apply Fin.ext
    simp only [jU, m, Fin.val_rev]
    omega
  have hExterior (j : Fin n) (hj : j ∉ S) (t : Time) :
      interiorGLRowFromBrownian θ x X t j = p t j := by
    change interiorGLRowFromBrownian θ x
      (interiorBridgeErasedRow S a b (interiorGLBrownianCoordinates θ x p)) t j = _
    rw [interiorGLRowFromBrownian_erased_unselected θ x S a b _ j hj,
      interiorGLRowFromBrownian_inverse]
  have hL (t : Window a b) : logCoordinate y (l+k) t.val =
      interiorGLRowFromBrownian θ x X t.val jL - c := by
    rw [hExterior jL hjL, hjLrev]
    exact hcoord ⟨l+k, hrank⟩ t.val
  have hU (h : 0 < l) (t : Window a b) : logCoordinate y (l-1) t.val =
      interiorGLRowFromBrownian θ x X t.val (jU h) - c := by
    rw [hExterior _ (hjU h), hjUrev h]
    exact hcoord ⟨l-1, by omega⟩ t.val
  let e := interiorBridgeBlockIndex hmk
  have hq (i : Fin k) (t : Window a b) : q i t = Y t.val (e i.rev).val - c := rfl
  have hqInv (i : S) (t : Window a b) :
      q (e.symm i).rev t = Y t.val i.val - c := by
    rw [hq, Fin.rev_rev, e.apply_symm_apply]
  change _ ↔ q ∈ avoiding y l k a b
  constructor
  · intro h t
    have h' := h t
    refine ⟨(strictMono_iff_strictAnti_reverseShiftBlock hmk (Y t.val) c).mp h'.1, ?_, ?_⟩
    · intro i hl
      rw [hU hl t, hq]
      exact sub_lt_sub_right (h'.2.2 (hTop.mpr hl) (e i.rev)) c
    · intro i
      rw [hL t, hq]
      exact sub_lt_sub_right (h'.2.1 hm (e i.rev)) c
  · intro h t
    have h' := h t
    refine ⟨(strictMono_iff_strictAnti_reverseShiftBlock hmk (Y t.val) c).mpr h'.1, ?_, ?_⟩
    · intro hm' i
      have hlt := h'.2.2 (e.symm i).rev
      rw [hL t, hqInv] at hlt
      exact (sub_lt_sub_iff_right c).mp hlt
    · intro hmk' i
      have hl := hTop.mp hmk'
      have hlt := h'.2.1 (e.symm i).rev hl
      rw [hU hl t, hqInv] at hlt
      exact (sub_lt_sub_iff_right c).mp hlt

/-- Given the receiving log coordinates of the finite path, the exact
conditioned reference measure is the pushforward of the finite source
residual law restricted to its own avoiding event. -/
theorem finiteGibbsConditionalLaw_reverseShift
    {n l k : ℕ} (hrank : l + k < n) (hmk : n-(l+k)+k ≤ n)
    (θ : ℝ) (x : Fin n → ℝ) {a b : Time} (hab : a < b) (p : LogRowPath n)
    (y : Path UpsilonPlus) (c : ℝ)
    (hcoord : ∀ (i : Fin n) t, logCoordinate y i.val t = p t i.rev - c)
    (hL : ∀ t : Window a b, 0 < (y t.val).val.1 (l+k))
    (hU : 0 < l → ∀ t : Window a b, 0 < (y t.val).val.1 (l-1)) :
    let S := interiorBridgeBlock n (n-(l+k)) k
    let X := globalInteriorBridgeFullExterior θ x S a b p
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    let A := fun r => reverseShiftBridgeBlock c (interiorBridgeBlockWindow hmk a b
      (interiorGLBridgeReconstruction θ x S a (X, r)))
    let E := {r | (X, r) ∈ interiorGLBridgeBlockAvoidance hmk θ x a b}
    (ProbabilityTheory.cond μ E).map A =
      ProbabilityTheory.cond (bridgeLaw interiorBridgeWienerLaw y l k a b) (avoiding y l k a b) := by
  let S := interiorBridgeBlock n (n-(l+k)) k
  let X := globalInteriorBridgeFullExterior θ x S a b p
  let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
  let A₀ (r : S → Path ℝ) := interiorBridgeBlockWindow hmk a b
      (interiorGLBridgeReconstruction θ x S a (X, r))
  let A := reverseShiftBridgeBlock c ∘ A₀
  let E : Set (S → Path ℝ) := {r | (X, r) ∈ interiorGLBridgeBlockAvoidance hmk θ x a b}
  let F := avoiding y l k a b
  have hA₀ : Measurable A₀ :=
    (measurable_interiorBridgeBlockWindow hmk a b).comp
      ((measurable_interiorGLBridgeReconstruction θ x S a).comp
        (measurable_const.prodMk measurable_id))
  have hA : Measurable A := (measurable_reverseShiftBridgeBlock c).comp hA₀
  have hF : MeasurableSet F := by
    have he : F = {q | bridgeStrictAvoidance (glGibbsWall y (l+k) a b)
      (if l = 0 then none else some (glGibbsWall y (l-1) a b)) q} :=
      Set.ext fun q => (glGibbsStrictAvoidance_iff_of_walls_pos y l k a b hL hU q).symm
    rw [he]
    exact (isOpen_bridgeStrictAvoidance _ _).measurableSet
  have hE : E = A ⁻¹' F := by
    ext r
    exact reverseShiftBridgeBlock_preimage_avoiding hrank hmk θ x p y c hcoord r
  have hidx (i : Fin k) :
      (interiorBridgeBlockIndex hmk i.rev).val = (⟨l+i.val, by omega⟩ : Fin n).rev := by
    simpa only [Fin.rev_rev] using congrArg Fin.rev (rev_interiorBridgeBlockIndex hrank.le hmk i)
  have hMap : μ.map A = bridgeLaw interiorBridgeWienerLaw y l k a b := by
    rw [← Measure.map_map (measurable_reverseShiftBridgeBlock c) hA₀]
    rw [show μ.map A₀ = bridges interiorBridgeWienerLaw a b
      (fun i => p a (interiorBridgeBlockIndex hmk i).val)
      (fun i => p b (interiorBridgeBlockIndex hmk i).val) from
      globalInteriorBridge_reference_block hmk θ x hab p, bridges_map_reverseShift]
    unfold bridgeLaw
    congr 1
    · funext i
      rw [hidx i]
      exact (hcoord (⟨l+i.val, by omega⟩ : Fin n) a).symm
    · funext i
      rw [hidx i]
      exact (hcoord (⟨l+i.val, by omega⟩ : Fin n) b).symm
  change (ProbabilityTheory.cond μ E).map A = ProbabilityTheory.cond _ F
  rw [← hMap, ProbabilityTheory.cond, ProbabilityTheory.cond, hE,
    Measure.map_smul _ hA.aemeasurable, ← Measure.restrict_map hA hF,
    Measure.map_apply hA hF]

end GLNSpde
