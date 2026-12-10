import ISDE.HuaPickrellCountLaw
import ISDE.HuaPickrellLaplaceFunctional
import ISDE.Probability.MomentGeneratingFunctionUniqueness
import ISDE.Probability.PositiveCountEncoding

/-! The factorial correlations determine the signed point law. Positive
marks recover each finite vector of compact-interval counts, which in turn
recovers the entire ordered law. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENat ENNReal Topology

namespace ISDE

open OrbitalBeta.Draft

private def sideValue (negative : Bool) (x : ℝ) : ℝ :=
  if negative then -x else x

private theorem measurable_sideValue (negative : Bool) : Measurable (sideValue negative) := by
  cases negative
  · exact measurable_id
  · exact measurable_id.neg

private def sideWindow (N : ℕ) (p : HuaPickrellCountIndex) : Set ℝ :=
  sideValue p.1 ⁻¹' Ioc (p.2.val : ℝ) (N : ℝ)

private theorem measurableSet_sideWindow (N : ℕ) (p : HuaPickrellCountIndex) :
    MeasurableSet (sideWindow N p) := (measurable_sideValue p.1) measurableSet_Ioc

private def sideClosedWindow (N : ℕ) (p : HuaPickrellCountIndex) : Set ℝ :=
  sideValue p.1 ⁻¹' Icc (p.2.val : ℝ) (N : ℝ)

private theorem isCompact_sideClosedWindow (N : ℕ) (p : HuaPickrellCountIndex) :
    IsCompact (sideClosedWindow N p) := by
  rcases p with ⟨b, q⟩
  cases b
  · exact isCompact_Icc
  · rw [show sideClosedWindow N (true, q) = Icc (-(N : ℝ)) (-(q.val : ℝ)) by
        ext x; simp [sideClosedWindow, sideValue, le_neg, neg_le, and_comm]]
    exact isCompact_Icc

private theorem sideClosedWindow_subset_punctured (N : ℕ) (p : HuaPickrellCountIndex) :
    sideClosedWindow N p ⊆ huaPickrellPointSpace := by
  have hp : 0 < (p.2.val : ℝ) := by exact_mod_cast p.2.property
  intro x hx
  change x ≠ 0
  rintro rfl
  have hzero : sideValue p.1 0 = 0 := by simp [sideValue]
  exact (not_le.mpr hp) (hzero ▸ hx.1)

private theorem sideWindow_subset_closed (N : ℕ) (p : HuaPickrellCountIndex) :
    sideWindow N p ⊆ sideClosedWindow N p := preimage_mono Ioc_subset_Icc_self

private theorem encard_signed_sideWindow (ω : Omega) (N : ℕ) (p : HuaPickrellCountIndex) :
    {i : ℕ ⊕ ℕ | huaPickrellSignedPoint ω i ∈ sideWindow N p}.encard =
      huaPickrellCompactCount (huaPickrellOrderedRows ω) N p := by
  rcases p with ⟨b, q⟩
  have hq : 0 < (q.val : ℝ) := by exact_mod_cast q.property
  cases b
  · let S : Set ℕ := {i | ω.alphaPlus i ∈ Ioc (q.val : ℝ) (N : ℝ)}
    have hS : {i : ℕ ⊕ ℕ | huaPickrellSignedPoint ω i ∈ sideWindow N (false, q)} =
        Sum.inl '' S := by
      ext i
      cases i with
      | inl i => simp [sideWindow, sideValue, huaPickrellSignedPoint, S]
      | inr i =>
        have hi : -(ω.alphaMinus i) ≤ 0 := neg_nonpos.mpr (ω.minus_nonneg i)
        simp [sideWindow, sideValue, huaPickrellSignedPoint, not_lt_of_ge (hi.trans hq.le)]
    rw [hS, Sum.inl_injective.encard_image]
    rfl
  · let S : Set ℕ := {i | ω.alphaMinus i ∈ Ioc (q.val : ℝ) (N : ℝ)}
    have hS : {i : ℕ ⊕ ℕ | huaPickrellSignedPoint ω i ∈ sideWindow N (true, q)} =
        Sum.inr '' S := by
      ext i
      cases i with
      | inl i =>
        have hi : -(ω.alphaPlus i) ≤ 0 := neg_nonpos.mpr (ω.plus_nonneg i)
        simp [sideWindow, sideValue, huaPickrellSignedPoint, not_lt_of_ge (hi.trans hq.le)]
      | inr i => simp [sideWindow, sideValue, huaPickrellSignedPoint, S]
    rw [hS, Sum.inr_injective.encard_image]
    rfl

open scoped Classical in
private theorem compactCount_eq_card_active_filter (ω : Omega) (N : ℕ) (p : HuaPickrellCountIndex)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace)
    (hsubset : sideWindow N p ⊆ K) :
    huaPickrellCompactCount (huaPickrellOrderedRows ω) N p =
      (((huaPickrellActiveLabels hK hpunct ω).filter
        (fun i => huaPickrellSignedPoint ω i ∈ sideWindow N p)).card : ℕ∞) := by
  classical
  rw [← encard_signed_sideWindow, ← encard_coe_eq_coe_finsetCard]
  congr 1
  ext i
  simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_huaPickrellActiveLabels]
  exact ⟨fun h => ⟨hsubset h, h⟩, And.right⟩

private noncomputable def compactCountVec (I : Finset HuaPickrellCountIndex) (N : ℕ)
    (ω : Omega) (p : I) : ℕ :=
  (huaPickrellCompactCount (huaPickrellOrderedRows ω) N p.val).toNat

private theorem measurable_compactCountVec (I : Finset HuaPickrellCountIndex) (N : ℕ) :
    Measurable (compactCountVec I N) :=
  Measurable.of_eval fun p => (measurable_of_countable ENat.toNat).comp
    ((measurable_huaPickrellCompactCount N p.val).comp measurable_huaPickrellOrderedRows)

private theorem eq_countVec_of_isDeterminantal {s : ℝ}
    {μ ν : ProbabilityMeasure Omega}
    (hμ : IsHuaPickrellDeterminantal s μ.toMeasure)
    (hν : IsHuaPickrellDeterminantal s ν.toMeasure) (I : Finset HuaPickrellCountIndex) (N : ℕ) :
    (μ.map (fun ω (p : I) => huaPickrellCompactCount (huaPickrellOrderedRows ω) N p.val)) =
      ν.map (fun ω (p : I) => huaPickrellCompactCount (huaPickrellOrderedRows ω) N p.val) := by
  classical
  obtain ⟨w, hw, henc⟩ := exists_pos_natWeightedSum_map_injective_fintype I
  let K : Set ℝ := ⋃ p : I, sideClosedWindow N p.val
  have hK : IsCompact K := isCompact_iUnion fun p => isCompact_sideClosedWindow N p.val
  have hpunct : K ⊆ huaPickrellPointSpace := iUnion_subset fun p =>
    sideClosedWindow_subset_punctured N p.val
  have hsub (p : I) : sideWindow N p.val ⊆ K := (sideWindow_subset_closed N p.val).trans
    (subset_iUnion (fun p : I => sideClosedWindow N p.val) p)
  let f (z : ℝ) := ∑ p : I, (sideWindow N p.val).indicator (fun _ => w p) z
  have hf : Measurable f := Finset.measurable_fun_sum _ fun p _ =>
    measurable_const.indicator (measurableSet_sideWindow N p.val)
  have hf₀ : ∀ z, 0 ≤ f z := fun z => Finset.sum_nonneg fun p _ =>
    indicator_nonneg (fun _ _ => (hw p).le) _
  have hfs : ∀ z ∉ K, f z = 0 := by
    intro z hz
    apply Finset.sum_eq_zero
    intro p _
    exact indicator_of_notMem (fun h => hz (hsub p h)) _
  have hD : ∀ z, f z ≤ ∑ p : I, w p := fun z => Finset.sum_le_sum fun p _ =>
    indicator_le_self' (fun _ _ => (hw p).le) z
  let Y := huaPickrellPointTestSum hK hpunct f
  have hY : Measurable Y := measurable_huaPickrellPointTestSum hK hpunct hf hfs
  have hY₀ : ∀ ω, 0 ≤ Y ω := fun ω => Finset.sum_nonneg fun i _ => hf₀ _
  have hYEq (ω : Omega) : Y ω = ∑ p : I, w p * (compactCountVec I N ω p : ℝ) := by
    unfold Y huaPickrellPointTestSum f
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    have hcount := compactCount_eq_card_active_filter ω N p.val hK hpunct (hsub p)
    unfold compactCountVec
    rw [hcount, ENat.toNat_natCast]
    simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_comm _ _
  obtain ⟨δ, hδ, hmgf⟩ := integral_huaPickrellPointTestSum_exp_eq_nhds_right
    hμ hν hK hpunct hf hf₀ hfs (∑ p : I, w p) hD
  have hneg (m : ProbabilityMeasure Omega) {t : ℝ} (ht : t ≤ 0) :
      Integrable (fun ω => Real.exp (t * Y ω)) m.toMeasure :=
    (integrable_const (1 : ℝ)).mono_nonneg
      (by fun_prop) (ae_of_all _ fun ω => (Real.exp_pos _).le)
      (ae_of_all _ fun ω => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (hY₀ ω)))
  have hMap : μ.toMeasure.map Y = ν.toMeasure.map Y := by
    apply map_eq_of_mgf_eq_on_positive_interval hY.aemeasurable hY.aemeasurable hδ
    · intro t ht
      rcases le_or_gt t 0 with h | h
      · exact hneg μ h
      · exact (hmgf t h.le ht.2).1
    · intro t ht
      rcases le_or_gt t 0 with h | h
      · exact hneg ν h
      · exact (hmgf t h.le ht.2).2.1
    · intro t ht
      exact (hmgf t ht.1.le ht.2).2.2
  let enc (m : I → ℕ) := ∑ p : I, w p * (m p : ℝ)
  have hy : Y = enc ∘ compactCountVec I N := funext hYEq
  rw [hy, ← Measure.map_map henc.measurable (measurable_compactCountVec I N),
    ← Measure.map_map henc.measurable (measurable_compactCountVec I N)] at hMap
  have hNat := henc.map_injective hMap
  let castVec (v : I → ℕ) := fun p => (v p : ℕ∞)
  have hcast : Measurable castVec := measurable_of_countable _
  have hrestore (ω : Omega) :
      castVec (compactCountVec I N ω) = fun p => huaPickrellCompactCount (huaPickrellOrderedRows ω) N p.val := by
    funext p
    dsimp [castVec, compactCountVec]
    rw [compactCount_eq_card_active_filter ω N p.val hK hpunct (hsub p), ENat.toNat_natCast]
  apply ProbabilityMeasure.toMeasure_injective
  have he : castVec ∘ compactCountVec I N =
      (fun ω (p : I) => huaPickrellCompactCount (huaPickrellOrderedRows ω) N p.val) :=
    funext hrestore
  simp only [ProbabilityMeasure.toMeasure_map, ← he]
  rw [← Measure.map_map hcast (measurable_compactCountVec I N),
    ← Measure.map_map hcast (measurable_compactCountVec I N), hNat]

/-- A complete determinantal specification determines the joint law of
the two ordered signed rows. -/
theorem huaPickrellOrderedRows_map_eq_of_isDeterminantal {s : ℝ}
    {μ ν : ProbabilityMeasure Omega}
    (hμ : IsHuaPickrellDeterminantal s μ.toMeasure)
    (hν : IsHuaPickrellDeterminantal s ν.toMeasure) :
    μ.map huaPickrellOrderedRows = ν.map huaPickrellOrderedRows := by
  apply eq_of_joint_huaPickrellCompactCount
  intro I N
  apply ProbabilityMeasure.toMeasure_injective
  let count (x : WPlus × WPlus) (p : I) := huaPickrellCompactCount x N p.val
  have hm : Measurable count :=
    Measurable.of_eval fun p => measurable_huaPickrellCompactCount N p.val
  change (μ.toMeasure.map huaPickrellOrderedRows).map count =
    (ν.toMeasure.map huaPickrellOrderedRows).map count
  rw [Measure.map_map hm measurable_huaPickrellOrderedRows,
    Measure.map_map hm measurable_huaPickrellOrderedRows]
  exact congrArg ProbabilityMeasure.toMeasure (eq_countVec_of_isDeterminantal hμ hν I N)

theorem huaPickrellParticleProjection_map_eq_of_isDeterminantal {s : ℝ}
    {μ ν : ProbabilityMeasure Omega}
    (hμ : IsHuaPickrellDeterminantal s μ.toMeasure)
    (hν : IsHuaPickrellDeterminantal s ν.toMeasure) :
    μ.toMeasure.map huaPickrellParticleProjection = ν.toMeasure.map huaPickrellParticleProjection := by
  let p (x : WPlus × WPlus) := (x.1.val, x.2.val)
  have hp : Measurable p := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  have he := congrArg (fun m : ProbabilityMeasure (WPlus × WPlus) => m.toMeasure.map p)
    (huaPickrellOrderedRows_map_eq_of_isDeterminantal hμ hν)
  change (μ.toMeasure.map huaPickrellOrderedRows).map p =
    (ν.toMeasure.map huaPickrellOrderedRows).map p at he
  rw [Measure.map_map hp measurable_huaPickrellOrderedRows,
    Measure.map_map hp measurable_huaPickrellOrderedRows] at he
  exact he

end ISDE
