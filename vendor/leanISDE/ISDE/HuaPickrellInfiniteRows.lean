import ISDE.HuaPickrellBesselAnalysis
import ISDE.HuaPickrellCountLaw
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Probability.Moments.Variance

/-! The count argument in Qiu, arXiv:1410.1167v1, Proposition 2.9.
Diverging diagonal mass in compact windows gives infinitely many labels in
the corresponding signed row, by the first two factorial moments. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

noncomputable section

private def windowTuples (k : ℕ) (W : Set ℝ) : Set (Fin k → ℝ) :=
  {y | ∀ i, y i ∈ W}

private theorem measurableSet_windowTuples {k : ℕ} {W : Set ℝ} (hW : MeasurableSet W) :
    MeasurableSet (windowTuples k W) := by
  rw [show windowTuples k W = ⋂ i, (fun y : Fin k → ℝ => y i) ⁻¹' W by
    ext y
    simp [windowTuples]]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hW

private def windowTupleTest (k : ℕ) (W : Set ℝ) : (Fin k → ℝ) → ℝ≥0∞ :=
  (windowTuples k W).indicator 1

private def windowMark (W : Set ℝ) (ω : Omega) (i : ℕ ⊕ ℕ) : ℝ≥0∞ :=
  W.indicator 1 (huaPickrellSignedPoint ω i)

/-- The number of signed particle labels in a window, counting multiplicity. -/
def huaPickrellWindowCount (W : Set ℝ) (ω : Omega) : ℝ≥0∞ :=
  ∑' i : ℕ ⊕ ℕ, windowMark W ω i

private theorem measurable_huaPickrellWindowCount {W : Set ℝ} (hW : MeasurableSet W) :
    Measurable (huaPickrellWindowCount W) :=
  Measurable.tsum fun i => (measurable_const.indicator hW).comp (measurable_huaPickrellSignedPoint i)

private theorem windowTupleTest_zeroed {k : ℕ} {W : Set ℝ} (hW : W ⊆ huaPickrellPointSpace)
    (y : Fin k → ℝ) :
    (windowTuples k huaPickrellPointSpace).indicator (windowTupleTest k W) y =
      windowTupleTest k W y := by
  by_cases hy : y ∈ windowTuples k huaPickrellPointSpace
  · exact indicator_of_mem hy _
  · have hy' : y ∉ windowTuples k W := fun h => hy (fun i => hW (h i))
    simp [hy, hy', windowTupleTest]

private def oneEmbeddingEquiv (α : Type*) : (Fin 1 ↪ α) ≃ α where
  toFun e := e 0
  invFun a := ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩
  left_inv e := by
    apply Embedding.ext
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  right_inv _ := rfl

private theorem factorial_one_eq_windowCount {W : Set ℝ} (hW : W ⊆ huaPickrellPointSpace)
    (ω : Omega) :
    huaPickrellFactorialStatistic (windowTupleTest 1 W) ω = huaPickrellWindowCount W ω := by
  unfold huaPickrellFactorialStatistic huaPickrellWindowCount
  calc
    _ = ∑' e : Fin 1 ↪ (ℕ ⊕ ℕ), windowMark W ω (e 0) := by
      apply tsum_congr
      intro e
      rw [show {y : Fin 1 → ℝ | ∀ i, y i ∈ huaPickrellPointSpace} =
        windowTuples 1 huaPickrellPointSpace from rfl, windowTupleTest_zeroed hW]
      by_cases he : huaPickrellSignedPoint ω (e 0) ∈ W <;>
        simp [windowTupleTest, windowTuples, windowMark, Fin.forall_fin_one, he]
    _ = _ := (oneEmbeddingEquiv (ℕ ⊕ ℕ)).tsum_eq (windowMark W ω)

private theorem factorial_two_eq_ordered_markedPairs {W : Set ℝ} (hW : W ⊆ huaPickrellPointSpace)
    (ω : Omega) :
    huaPickrellFactorialStatistic (windowTupleTest 2 W) ω =
      ∑' e : Fin 2 ↪ (ℕ ⊕ ℕ), windowMark W ω (e 0) * windowMark W ω (e 1) := by
  unfold huaPickrellFactorialStatistic
  apply tsum_congr
  intro e
  rw [show {y : Fin 2 → ℝ | ∀ i, y i ∈ huaPickrellPointSpace} =
      windowTuples 2 huaPickrellPointSpace from rfl, windowTupleTest_zeroed hW]
  by_cases h₀ : huaPickrellSignedPoint ω (e 0) ∈ W <;>
    by_cases h₁ : huaPickrellSignedPoint ω (e 1) ∈ W <;>
    simp [windowTupleTest, windowTuples, windowMark, Fin.forall_fin_two, h₀, h₁]

private def diagPairEquiv (α : Type*) : α ≃ {p : α × α // p.1 = p.2} where
  toFun a := ⟨(a, a), rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property)

private theorem tsum_marked_sq {α : Type*} (a : α → ℝ≥0∞) (ha : ∀ i, a i * a i = a i) :
    (∑' i, a i) ^ 2 = (∑' i, a i) + ∑' e : Fin 2 ↪ α, a (e 0) * a (e 1) := by
  classical
  let E : (α ⊕ (Fin 2 ↪ α)) ≃ (α × α) :=
    ((diagPairEquiv α).sumCongr Function.Embedding.twoEmbeddingEquiv).trans
      (Equiv.sumCompl (fun p : α × α => p.1 = p.2))
  calc
    _ = ∑' p : α × α, a p.1 * a p.2 := by
      rw [pow_two, ENNReal.tsum_prod (f := fun i j => a i * a j)]
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = ∑' v : α ⊕ (Fin 2 ↪ α), a (E v).1 * a (E v).2 :=
      (E.tsum_eq (fun p => a p.1 * a p.2)).symm
    _ = _ := by
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
      change (∑' i, a i * a i) + (∑' e : Fin 2 ↪ α, a (e 0) * a (e 1)) = _
      simp_rw [ha]

private theorem windowCount_sq_eq {W : Set ℝ} (hW : W ⊆ huaPickrellPointSpace) (ω : Omega) :
    (huaPickrellWindowCount W ω)^2 =
      huaPickrellWindowCount W ω + huaPickrellFactorialStatistic (windowTupleTest 2 W) ω := by
  rw [factorial_two_eq_ordered_markedPairs hW]
  exact tsum_marked_sq (windowMark W ω) (fun i => by
    by_cases hi : huaPickrellSignedPoint ω i ∈ W <;> simp [windowMark, hi])

private theorem lintegral_windowFactorial {s : ℝ} {μ : Measure Omega}
    (hμ : IsHuaPickrellDeterminantal s μ) (k : ℕ) {W : Set ℝ} (hW : MeasurableSet W)
    (hP : W ⊆ huaPickrellPointSpace) :
    (∫⁻ ω, huaPickrellFactorialStatistic (windowTupleTest (k+1) W) ω ∂μ) =
      ∫⁻ y in windowTuples (k+1) W, ENNReal.ofReal (huaPickrellCorrelation s y) := by
  let B := windowTuples (k+1) W
  let P := windowTuples (k+1) huaPickrellPointSpace
  have hB : MeasurableSet B := measurableSet_windowTuples hW
  have hBP : B ⊆ P := fun _ hy i => hP (hy i)
  have hpoint (y : Fin (k+1) → ℝ) :
      windowTupleTest (k+1) W y * ENNReal.ofReal (huaPickrellCorrelation s y) =
        B.indicator (fun x => ENNReal.ofReal (huaPickrellCorrelation s x)) y := by
    by_cases hy : y ∈ B <;> simp [windowTupleTest, hy, B] at *
  have hf : Measurable (windowTupleTest (k+1) W) := measurable_const.indicator hB
  rw [(hμ k).2 _ hf]
  change (∫⁻ y in P, windowTupleTest (k+1) W y * ENNReal.ofReal (huaPickrellCorrelation s y)) = _
  simp_rw [hpoint]
  rw [lintegral_indicator hB, Measure.restrict_restrict_of_subset hBP]

private theorem measurePreserving_restrict_preimage {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y)
    (he : MeasurePreserving e μ ν) {A : Set Y} (hA : MeasurableSet A) :
    MeasurePreserving e (μ.restrict (e ⁻¹' A)) (ν.restrict A) :=
  ⟨e.measurable, by rw [← Measure.restrict_map e.measurable hA, he.map_eq]⟩

private theorem measurePreserving_windowOne {W : Set ℝ} (hW : MeasurableSet W) :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (volume.restrict (windowTuples 1 W)) (volume.restrict W) := by
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' W = windowTuples 1 W := by
    ext y
    change y 0 ∈ W ↔ ∀ i : Fin 1, y i ∈ W
    rw [Fin.forall_fin_one]
  rw [← hpre]
  exact measurePreserving_restrict_preimage _ (volume_preserving_funUnique (Fin 1) ℝ) hW

private theorem measurePreserving_windowTwo {W : Set ℝ} (hW : MeasurableSet W) :
    MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _)
      (volume.restrict (windowTuples 2 W)) ((volume.restrict W).prod (volume.restrict W)) := by
  have hpre : (@MeasurableEquiv.finTwoArrow ℝ _) ⁻¹' (W ×ˢ W) = windowTuples 2 W := by
    ext y
    change ((y 0, y 1) ∈ W ×ˢ W) ↔ ∀ i : Fin 2, y i ∈ W
    rw [Set.mem_prod, Fin.forall_fin_two]
  rw [← hpre, Measure.prod_restrict]
  exact measurePreserving_restrict_preimage _ (volume_preserving_finTwoArrow ℝ) (hW.prod hW)

private theorem huaPickrellBesselKernel_symm (s x y : ℝ) :
    huaPickrellBesselKernel s x y = huaPickrellBesselKernel s y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [huaPickrellBesselKernel_of_ne s x y h, huaPickrellBesselKernel_of_ne s y x h.symm]
    congr 1
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm]
    ring

private theorem huaPickrellCorrelation_one (s : ℝ) (y : Fin 1 → ℝ) :
    huaPickrellCorrelation s y = huaPickrellBesselKernel s (y 0) (y 0) := by
  exact Matrix.det_fin_one (Matrix.of (fun i j => huaPickrellBesselKernel s (y i) (y j)))

private theorem huaPickrellCorrelation_two (s : ℝ) (y : Fin 2 → ℝ) :
    huaPickrellCorrelation s y =
      huaPickrellBesselKernel s (y 0) (y 0) * huaPickrellBesselKernel s (y 1) (y 1) -
        (huaPickrellBesselKernel s (y 0) (y 1)) ^ 2 := by
  change (Matrix.of (fun i j : Fin 2 => huaPickrellBesselKernel s (y i) (y j))).det = _
  rw [Matrix.det_fin_two]
  change _ * _ - huaPickrellBesselKernel s (y 0) (y 1) * huaPickrellBesselKernel s (y 1) (y 0) = _
  rw [huaPickrellBesselKernel_symm s (y 1) (y 0), pow_two]
  rfl

private theorem continuousOn_huaPickrellBesselDiagonal (s : ℝ) {W : Set ℝ}
    (hP : W ⊆ huaPickrellPointSpace) : ContinuousOn (fun x => huaPickrellBesselKernel s x x) W := by
  have hdiag : Continuous (fun x : ℝ => (x, x)) := continuous_id.prodMk continuous_id
  exact (continuousOn_huaPickrellBesselKernel s).comp hdiag.continuousOn (fun _ hx => ⟨hP hx, hP hx⟩)

private theorem ae_nonneg_huaPickrellBesselDiagonal {s : ℝ} {μ : Measure Omega}
    (hμ : IsHuaPickrellDeterminantal s μ) {W : Set ℝ} (hW : MeasurableSet W)
    (hP : W ⊆ huaPickrellPointSpace) :
    ∀ᵐ x ∂volume.restrict W, 0 ≤ huaPickrellBesselKernel s x x := by
  let E := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hMap := measurePreserving_windowOne hW
  rw [← hMap.map_eq, E.measurableEmbedding.ae_map_iff]
  have hSub : windowTuples 1 W ⊆ windowTuples 1 huaPickrellPointSpace :=
    fun _ hy i => hP (hy i)
  have hLe : (volume : Measure (Fin 1 → ℝ)).restrict (windowTuples 1 W) ≤
      volume.restrict (windowTuples 1 huaPickrellPointSpace) :=
    Measure.restrict_mono hSub le_rfl
  filter_upwards [(ae_mono hLe) ((hμ 0).1)] with y hy
  change 0 ≤ huaPickrellBesselKernel s (y 0) (y 0)
  rwa [huaPickrellCorrelation_one] at hy

private theorem lintegral_huaPickrellWindowCount {s : ℝ} {μ : Measure Omega}
    (hμ : IsHuaPickrellDeterminantal s μ) {W : Set ℝ} (hW : MeasurableSet W)
    (hP : W ⊆ huaPickrellPointSpace) :
    (∫⁻ ω, huaPickrellWindowCount W ω ∂μ) =
      ∫⁻ x in W, ENNReal.ofReal (huaPickrellBesselKernel s x x) := by
  have h := lintegral_windowFactorial hμ 0 hW hP
  simp_rw [factorial_one_eq_windowCount hP, huaPickrellCorrelation_one] at h
  calc
    _ = ∫⁻ y in windowTuples 1 W, ENNReal.ofReal (huaPickrellBesselKernel s (y 0) (y 0)) := h
    _ = _ := (MeasurePreserving.lintegral_map_equiv
      (fun x => ENNReal.ofReal (huaPickrellBesselKernel s x x))
      (MeasurableEquiv.funUnique (Fin 1) ℝ) (measurePreserving_windowOne hW)).symm

private theorem lintegral_huaPickrellWindowPairs_le {s : ℝ} {μ : Measure Omega}
    (hμ : IsHuaPickrellDeterminantal s μ) {W : Set ℝ} (hW : MeasurableSet W)
    (hP : W ⊆ huaPickrellPointSpace) :
    (∫⁻ ω, huaPickrellFactorialStatistic (windowTupleTest 2 W) ω ∂μ) ≤
      (∫⁻ x in W, ENNReal.ofReal (huaPickrellBesselKernel s x x)) ^ 2 := by
  let v := (volume : Measure ℝ).restrict W
  let F (p : ℝ × ℝ) := ENNReal.ofReal
    (huaPickrellBesselKernel s p.1 p.1 * huaPickrellBesselKernel s p.2 p.2 -
      (huaPickrellBesselKernel s p.1 p.2) ^ 2)
  let D (x : ℝ) := ENNReal.ofReal (huaPickrellBesselKernel s x x)
  have hD : AEMeasurable D v :=
    (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_huaPickrellBesselDiagonal s hP)).aemeasurable hW
  have hd := ae_nonneg_huaPickrellBesselDiagonal hμ hW hP
  have hd₁ : ∀ᵐ p ∂v.prod v, 0 ≤ huaPickrellBesselKernel s p.1 p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hd
  calc
    _ = ∫⁻ y in windowTuples 2 W, ENNReal.ofReal (huaPickrellCorrelation s y) :=
      lintegral_windowFactorial hμ 1 hW hP
    _ = ∫⁻ p, F p ∂v.prod v := by
      rw [MeasurePreserving.lintegral_map_equiv F (@MeasurableEquiv.finTwoArrow ℝ _)
        (measurePreserving_windowTwo hW)]
      simp_rw [huaPickrellCorrelation_two, MeasurableEquiv.finTwoArrow_apply, F]
    _ ≤ ∫⁻ p : ℝ × ℝ, D p.1 * D p.2 ∂v.prod v := by
      apply lintegral_mono_ae
      filter_upwards [hd₁] with p hp
      change F p ≤ ENNReal.ofReal (huaPickrellBesselKernel s p.1 p.1) *
        ENNReal.ofReal (huaPickrellBesselKernel s p.2 p.2)
      rw [← ENNReal.ofReal_mul hp]
      exact ENNReal.ofReal_mono (sub_le_self _ (sq_nonneg _))
    _ = _ := by rw [lintegral_prod_mul hD hD, pow_two]

/-- The compact window count has the diagonal trace as its mean and variance at most that mean. -/
theorem IsHuaPickrellDeterminantal.windowCount_moments {s : ℝ} {μ : Measure Omega}
    [IsProbabilityMeasure μ] (hμ : IsHuaPickrellDeterminantal s μ) {W : Set ℝ} (hW : IsCompact W)
    (hP : W ⊆ huaPickrellPointSpace) :
    MemLp (fun ω => (huaPickrellWindowCount W ω).toReal) 2 μ ∧
      (∫ ω, (huaPickrellWindowCount W ω).toReal ∂μ) = ∫ x in W, huaPickrellBesselKernel s x x ∧
      variance (fun ω => (huaPickrellWindowCount W ω).toReal) μ ≤
        ∫ x in W, huaPickrellBesselKernel s x x := by
  let N := huaPickrellWindowCount W
  let X (ω : Omega) := (N ω).toReal
  let m := ∫ x in W, huaPickrellBesselKernel s x x
  let v := (volume : Measure ℝ).restrict W
  have hN : Measurable N := measurable_huaPickrellWindowCount hW.measurableSet
  have hX : Measurable X := hN.ennreal_toReal
  have hd := ae_nonneg_huaPickrellBesselDiagonal hμ hW.measurableSet hP
  have hm : 0 ≤ m := integral_nonneg_of_ae hd
  have hIntDiag : Integrable (fun x => huaPickrellBesselKernel s x x) v :=
    (continuousOn_huaPickrellBesselDiagonal s hP).integrableOn_compact hW
  have hDiagENN : (∫⁻ x in W, ENNReal.ofReal (huaPickrellBesselKernel s x x)) = ENNReal.ofReal m :=
    (ofReal_integral_eq_lintegral_ofReal hIntDiag hd).symm
  have hNMean : (∫⁻ ω, N ω ∂μ) = ENNReal.ofReal m :=
    (lintegral_huaPickrellWindowCount hμ hW.measurableSet hP).trans hDiagENN
  have hNSq : (∫⁻ ω, (N ω)^2 ∂μ) ≤ ENNReal.ofReal (m + m^2) := by
    have hpt (ω : Omega) := windowCount_sq_eq hP ω
    change (∫⁻ ω, (huaPickrellWindowCount W ω)^2 ∂μ) ≤ _
    simp_rw [hpt]
    rw [lintegral_add_left hN, hNMean]
    have hPair := lintegral_huaPickrellWindowPairs_le hμ hW.measurableSet hP
    rw [hDiagENN] at hPair
    calc
      _ ≤ ENNReal.ofReal m + (ENNReal.ofReal m)^2 := add_le_add (le_refl _) hPair
      _ = _ := by rw [ENNReal.ofReal_add hm (sq_nonneg _), ENNReal.ofReal_pow hm]
  have hFinite : ∀ᵐ ω ∂μ, N ω < ∞ := ae_lt_top hN (hNMean.trans_ne ENNReal.ofReal_ne_top)
  have hAE : ∀ᵐ ω ∂μ, ENNReal.ofReal (X ω) = N ω := by
    filter_upwards [hFinite] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hAESq : ∀ᵐ ω ∂μ, ENNReal.ofReal (X ω ^ 2) = (N ω)^2 := by
    filter_upwards [hAE] with ω hω
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, hω]
  have hSqENN : (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ) ≤ ENNReal.ofReal (m + m^2) := by
    rw [lintegral_congr_ae hAESq]
    exact hNSq
  have hSqI : Integrable (fun ω => X ω ^ 2) μ :=
    ⟨(hX.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun ω => sq_nonneg (X ω)))).mpr
        (hSqENN.trans_lt ENNReal.ofReal_lt_top)⟩
  have hLp : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hSqI
  have hMean : (∫ ω, X ω ∂μ) = m := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun _ => ENNReal.toReal_nonneg)
      hX.aestronglyMeasurable, lintegral_congr_ae hAE, hNMean, ENNReal.toReal_ofReal hm]
  have hSqMean : (∫ ω, X ω ^ 2 ∂μ) ≤ m + m ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun _ => sq_nonneg _)
      (hX.pow_const 2).aestronglyMeasurable, ← ENNReal.toReal_ofReal (add_nonneg hm (sq_nonneg m))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hSqENN
  refine ⟨hLp, hMean, ?_⟩
  change variance X μ ≤ m
  rw [variance_eq_sub hLp, hMean]
  change (∫ ω, X ω ^ 2 ∂μ) - m ^ 2 ≤ m
  linarith

private def labelForSign (negative : Bool) (i : ℕ) : ℕ ⊕ ℕ :=
  if negative then Sum.inr i else Sum.inl i

private theorem windowCount_eq_tsum_sign (negative : Bool) {W : Set ℝ}
    (hW : W ⊆ (if negative then Iio (0 : ℝ) else Ioi 0)) (ω : Omega) :
    huaPickrellWindowCount W ω = ∑' i, windowMark W ω (labelForSign negative i) := by
  unfold huaPickrellWindowCount
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  cases negative
  · have hz (i : ℕ) : windowMark W ω (Sum.inr i) = 0 := by
      apply indicator_of_notMem
      intro hi
      have h := hW hi
      change 0 < -ω.alphaMinus i at h
      linarith [ω.minus_nonneg i]
    simp [labelForSign, hz]
  · have hz (i : ℕ) : windowMark W ω (Sum.inl i) = 0 := by
      apply indicator_of_notMem
      intro hi
      have h := hW hi
      change ω.alphaPlus i < 0 at h
      linarith [ω.plus_nonneg i]
    simp [labelForSign, hz]

private theorem windowCount_le_index_of_not_pos (negative : Bool) {W : Set ℝ}
    (hW : W ⊆ (if negative then Iio (0 : ℝ) else Ioi 0)) (ω : Omega) (i : ℕ)
    (hi : ¬ 0 < (huaPickrellRowAtSign (huaPickrellOrderedRows ω) negative).val i) :
    huaPickrellWindowCount W ω ≤ (i : ℝ≥0∞) := by
  let a := huaPickrellRowAtSign (huaPickrellOrderedRows ω) negative
  have hz (j : ℕ) (hj : j ∉ Finset.range i) : windowMark W ω (labelForSign negative j) = 0 := by
    apply indicator_of_notMem
    intro hMem
    have hji : i ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    have hn : a.val j ≤ 0 := (a.property.1 hji).trans (le_of_not_gt hi)
    have hj := hW hMem
    cases negative
    · change 0 < ω.alphaPlus j at hj
      exact hj.not_ge hn
    · change -ω.alphaMinus j < 0 at hj
      change ω.alphaMinus j ≤ 0 at hn
      linarith
  rw [windowCount_eq_tsum_sign negative hW, tsum_eq_sum hz]
  calc
    _ ≤ ∑ _j ∈ Finset.range i, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => by
      by_cases hj : huaPickrellSignedPoint ω (labelForSign negative j) ∈ W <;> simp [windowMark, hj]
    _ = _ := by simp

/-- If the diagonal trace diverges along compact windows on one side, every coordinate of
that signed row is strictly positive almost surely. The windows may be chosen independently. -/
theorem IsHuaPickrellDeterminantal.ae_row_pos_of_windowMean_tendsto {s : ℝ} {μ : Measure Omega}
    [IsProbabilityMeasure μ] (hμ : IsHuaPickrellDeterminantal s μ) (negative : Bool)
    (W : ℕ → Set ℝ) (hW : ∀ n, IsCompact (W n))
    (hSide : ∀ n, W n ⊆ (if negative then Iio (0 : ℝ) else Ioi 0))
    (hDiv : Tendsto (fun n => ∫ x in W n, huaPickrellBesselKernel s x x) atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ i, 0 < (huaPickrellRowAtSign (huaPickrellOrderedRows ω) negative).val i := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  let A : Set Omega := {ω | ¬ 0 < (huaPickrellRowAtSign (huaPickrellOrderedRows ω) negative).val i}
  let m (n : ℕ) := ∫ x in W n, huaPickrellBesselKernel s x x
  have hP (n : ℕ) : W n ⊆ huaPickrellPointSpace := by
    intro x hx
    have h := hSide n hx
    cases negative
    · exact ne_of_gt h
    · exact ne_of_lt h
  have hBound : ∀ᶠ n in atTop, μ A ≤ ENNReal.ofReal (4 / m n) := by
    filter_upwards [hDiv.eventually_gt_atTop (2 * ((i : ℝ) + 1))] with n hn
    change 2 * ((i : ℝ) + 1) < m n at hn
    have hmn : 0 < m n := by linarith [show 0 ≤ (i : ℝ) by positivity]
    obtain ⟨hLp, hMean, hVar⟩ := hμ.windowCount_moments (hW n) (hP n)
    let X (ω : Omega) := (huaPickrellWindowCount (W n) ω).toReal
    have hA : A ⊆ {ω | m n / 2 ≤ |X ω - (∫ η, X η ∂μ)|} := by
      intro ω hω
      have hN := windowCount_le_index_of_not_pos negative (hSide n) ω i hω
      have hX : X ω ≤ (i : ℝ) := by
        simpa only [X, ENNReal.toReal_natCast] using ENNReal.toReal_mono (by simp) hN
      change m n / 2 ≤ |X ω - (∫ η, X η ∂μ)|
      rw [hMean]
      change m n / 2 ≤ |X ω - m n|
      linarith [neg_le_abs (X ω - m n)]
    calc
      μ A ≤ μ {ω | m n / 2 ≤ |X ω - (∫ η, X η ∂μ)|} := measure_mono hA
      _ ≤ ENNReal.ofReal (variance X μ / (m n / 2)^2) :=
        meas_ge_le_variance_div_sq hLp (by positivity)
      _ ≤ ENNReal.ofReal (m n / (m n / 2)^2) := by
        apply ENNReal.ofReal_mono
        exact div_le_div_of_nonneg_right hVar (sq_nonneg _)
      _ = ENNReal.ofReal (4 / m n) := by
        congr 1
        field_simp [hmn.ne']
        ring
  have hLimitReal : Tendsto (fun n => (4 : ℝ) / m n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDiv
  have hLimit : Tendsto (fun n => ENNReal.ofReal (4 / m n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hLimitReal
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hLimit hBound) bot_le

/-- The positive-sign consequence of divergent window means. -/
theorem IsHuaPickrellDeterminantal.ae_alphaPlus_pos_of_windowMean_tendsto {s : ℝ} {μ : Measure Omega}
    [IsProbabilityMeasure μ] (hμ : IsHuaPickrellDeterminantal s μ)
    (W : ℕ → Set ℝ) (hW : ∀ n, IsCompact (W n)) (hSide : ∀ n, W n ⊆ Ioi (0 : ℝ))
    (hDiv : Tendsto (fun n => ∫ x in W n, huaPickrellBesselKernel s x x) atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ i, 0 < ω.alphaPlus i :=
  hμ.ae_row_pos_of_windowMean_tendsto false W hW hSide hDiv

/-- The negative-sign consequence of divergent window means, in absolute coordinates. -/
theorem IsHuaPickrellDeterminantal.ae_alphaMinus_pos_of_windowMean_tendsto {s : ℝ} {μ : Measure Omega}
    [IsProbabilityMeasure μ] (hμ : IsHuaPickrellDeterminantal s μ)
    (W : ℕ → Set ℝ) (hW : ∀ n, IsCompact (W n)) (hSide : ∀ n, W n ⊆ Iio (0 : ℝ))
    (hDiv : Tendsto (fun n => ∫ x in W n, huaPickrellBesselKernel s x x) atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ i, 0 < ω.alphaMinus i :=
  hμ.ae_row_pos_of_windowMean_tendsto true W hW hSide hDiv

end

end ISDE
