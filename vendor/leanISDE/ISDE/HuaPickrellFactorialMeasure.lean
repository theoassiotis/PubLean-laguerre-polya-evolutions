import ISDE.HuaPickrellEquilibriumLift
import ISDE.HuaPickrellBesselAnalysis
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.Topology.UrysohnsLemma

/-! Local continuous factorial tests determine the signed Hua–Pickrell
correlation measures on the punctured tuple space. -/

open Filter Function MeasureTheory Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

noncomputable section

private def puncturedTuples (k : ℕ) : Set (Fin k → ℝ) :=
  {y | ∀ i, y i ∈ huaPickrellPointSpace}

private abbrev PuncturedTuple (k : ℕ) := ↥(puncturedTuples k)

private theorem isOpen_puncturedTuples (k : ℕ) : IsOpen (puncturedTuples k) := by
  rw [show puncturedTuples k = Set.univ.pi (fun _ : Fin k => huaPickrellPointSpace) by
    ext y
    simp [puncturedTuples]]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_huaPickrellPointSpace

private theorem measurableEmbedding_puncturedVal (k : ℕ) :
    MeasurableEmbedding (Subtype.val : PuncturedTuple k → (Fin k → ℝ)) :=
  MeasurableEmbedding.subtype_coe (isOpen_puncturedTuples k).measurableSet

private def ambientFactorialMeasure (μ : Measure Omega) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.sum fun e : Fin k ↪ (ℕ ⊕ ℕ) =>
    μ.map (fun ω i => huaPickrellSignedPoint ω (e i))

private def puncturedFactorialMeasure (μ : Measure Omega) (k : ℕ) :
    Measure (PuncturedTuple k) :=
  (ambientFactorialMeasure μ k).comap Subtype.val

private theorem measurable_particleTuple {k : ℕ} (e : Fin k ↪ (ℕ ⊕ ℕ)) :
    Measurable (fun ω i => huaPickrellSignedPoint ω (e i)) :=
  Measurable.of_eval fun i => measurable_huaPickrellSignedPoint (e i)

private theorem lintegral_puncturedFactorialMeasure (μ : Measure Omega) {k : ℕ}
    (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y : PuncturedTuple k, f y.val ∂puncturedFactorialMeasure μ k) =
      ∫⁻ ω, huaPickrellFactorialStatistic f ω ∂μ := by
  let : Countable (Fin k ↪ (ℕ ⊕ ℕ)) := Function.Embedding.coe_injective.countable
  have hP := (isOpen_puncturedTuples k).measurableSet
  let F := (puncturedTuples k).indicator f
  have hF : Measurable F := hf.indicator hP
  have he (e : Fin k ↪ (ℕ ⊕ ℕ)) :
      Measurable (fun ω => F (fun i => huaPickrellSignedPoint ω (e i))) :=
    hF.comp (measurable_particleTuple e)
  rw [← (measurableEmbedding_puncturedVal k).lintegral_map f,
    puncturedFactorialMeasure, map_comap_subtype_coe hP, ← lintegral_indicator hP]
  change (∫⁻ y, F y ∂ambientFactorialMeasure μ k) = _
  rw [ambientFactorialMeasure, lintegral_sum_measure]
  change _ = ∫⁻ ω, ∑' e : Fin k ↪ (ℕ ⊕ ℕ), F (fun i => huaPickrellSignedPoint ω (e i)) ∂μ
  rw [lintegral_tsum (fun e => (he e).aemeasurable)]
  apply tsum_congr
  intro e
  exact lintegral_map hF (measurable_particleTuple e)

private def puncturedVolume (k : ℕ) : Measure (PuncturedTuple k) :=
  (volume : Measure (Fin k → ℝ)).comap Subtype.val

private instance puncturedVolume_finiteOnCompacts (k : ℕ) :
    IsFiniteMeasureOnCompacts (puncturedVolume k) :=
  IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val (measurableEmbedding_puncturedVal k)

private theorem continuous_puncturedCorrelation (s : ℝ) (k : ℕ) :
    Continuous (fun y : PuncturedTuple k => huaPickrellCorrelation s y.val) := by
  have h : Continuous (fun y : PuncturedTuple k =>
      Matrix.of (fun i j : Fin k => huaPickrellBesselKernel s (y.val i) (y.val j))) := by
    apply continuous_matrix
    intro i j
    have hi : Continuous (fun y : PuncturedTuple k => y.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hj : Continuous (fun y : PuncturedTuple k => y.val j) :=
      (continuous_apply j).comp continuous_subtype_val
    have hij : Continuous (fun y : PuncturedTuple k => (y.val i, y.val j)) := hi.prodMk hj
    change Continuous ((fun p : ℝ × ℝ => huaPickrellBesselKernel s p.1 p.2) ∘
      (fun y : PuncturedTuple k => (y.val i, y.val j)))
    apply continuous_iff_continuousAt.mpr
    intro y
    have hK : ContinuousAt (fun p : ℝ × ℝ => huaPickrellBesselKernel s p.1 p.2)
        ((fun y : PuncturedTuple k => (y.val i, y.val j)) y) :=
      continuousAt_huaPickrellBesselKernel s (y.property i) (y.property j)
    exact hK.comp (f := fun z : PuncturedTuple k => (z.val i, z.val j))
      (hij.continuousAt (x := y))
  exact h.matrix_det

private def puncturedDeterminantMeasure (s : ℝ) (k : ℕ) : Measure (PuncturedTuple k) :=
  (puncturedVolume k).withDensity (fun y => ENNReal.ofReal (huaPickrellCorrelation s y.val))

private theorem lintegral_puncturedDeterminantMeasure (s : ℝ) {k : ℕ}
    (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y : PuncturedTuple k, f y.val ∂puncturedDeterminantMeasure s k) =
      ∫⁻ y, f y * ENNReal.ofReal (huaPickrellCorrelation s y) ∂volume.restrict (puncturedTuples k) := by
  let F : PuncturedTuple k → ℝ≥0∞ := f ∘ Subtype.val
  have hF : Measurable F := hf.comp (measurableEmbedding_puncturedVal k).measurable
  calc
    _ = ∫⁻ y : PuncturedTuple k, ENNReal.ofReal (huaPickrellCorrelation s y.val) * f y.val
        ∂puncturedVolume k :=
      lintegral_withDensity_eq_lintegral_mul _
        (continuous_puncturedCorrelation s k).measurable.ennreal_ofReal hF
    _ = _ := by
      rw [← map_comap_subtype_coe (isOpen_puncturedTuples k).measurableSet volume,
        (measurableEmbedding_puncturedVal k).lintegral_map]
      apply lintegral_congr
      intro y
      exact mul_comm _ _

private instance puncturedDeterminantMeasure_finiteOnCompacts (s : ℝ) (k : ℕ) :
    IsFiniteMeasureOnCompacts (puncturedDeterminantMeasure s k) where
  lt_top_of_isCompact := by
    intro B hB
    obtain ⟨M, hM⟩ := (hB.image (continuous_puncturedCorrelation s k)).bddAbove
    rw [puncturedDeterminantMeasure, withDensity_apply _ hB.measurableSet]
    calc
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal M ∂puncturedVolume k := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hB.measurableSet] with y hy
        exact ENNReal.ofReal_mono (hM (mem_image_of_mem _ hy))
      _ = ENNReal.ofReal M * puncturedVolume k B := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.measure_lt_top

private theorem compact_puncturedTuples_box {k : ℕ} {B : Set (Fin k → ℝ)}
    (hB : IsCompact B) (hP : B ⊆ puncturedTuples k) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ huaPickrellPointSpace ∧
      ∀ y ∈ B, ∀ i, y i ∈ K := by
  let K := ⋃ i : Fin k, (fun y : Fin k → ℝ => y i) '' B
  refine ⟨K, isCompact_iUnion fun i => hB.image (continuous_apply i), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact hP hy i
  · intro y hy i
    exact Set.mem_iUnion.mpr ⟨i, mem_image_of_mem _ hy⟩

private theorem puncturedFactorialMeasure_eq_determinant {s : ℝ} {μ : Measure Omega} {k : ℕ}
    (hlocal : ∀ {K : Set ℝ}, IsCompact K → K ⊆ huaPickrellPointSpace →
      ∀ f : (Fin k → ℝ) → ℝ≥0∞, Continuous f → ∀ {C : ℝ≥0∞}, C ≠ ∞ →
        (∀ y, f y ≤ C) → (∀ y, (∃ j, y j ∉ K) → f y = 0) →
        (∫⁻ ω, huaPickrellFactorialStatistic f ω ∂μ) =
          ∫⁻ y, f y * ENNReal.ofReal (huaPickrellCorrelation s y)
            ∂volume.restrict (puncturedTuples k)) :
    puncturedFactorialMeasure μ k = puncturedDeterminantMeasure s k := by
  let μp := puncturedFactorialMeasure μ k
  let νp := puncturedDeterminantMeasure s k
  let val : PuncturedTuple k → (Fin k → ℝ) := Subtype.val
  have hOpen := isOpen_puncturedTuples k
  let : LocallyCompactSpace (PuncturedTuple k) := hOpen.locallyCompactSpace
  have hLocal {K : Set ℝ} (hK : IsCompact K) (hKP : K ⊆ huaPickrellPointSpace)
      (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Continuous f) {C : ℝ≥0∞} (hC : C ≠ ∞)
      (hbound : ∀ y, f y ≤ C) (hsupp : ∀ y, (∃ j, y j ∉ K) → f y = 0) :
      (∫⁻ y : PuncturedTuple k, f y.val ∂μp) = ∫⁻ y : PuncturedTuple k, f y.val ∂νp :=
    (lintegral_puncturedFactorialMeasure μ f hf.measurable).trans
      ((hlocal hK hKP f hf hC hbound hsupp).trans
        (lintegral_puncturedDeterminantMeasure s f hf.measurable).symm)
  have : IsFiniteMeasureOnCompacts μp := by
    constructor
    intro B hB
    let A := val '' B
    have hA : IsCompact A := hB.image continuous_subtype_val
    have hAP : A ⊆ puncturedTuples k := by
      rintro _ ⟨y, _, rfl⟩
      exact y.property
    obtain ⟨U, hU, _, hAU, hUP⟩ := exists_compact_closed_between hA hOpen hAP
    obtain ⟨K, hK, hKP, hUK⟩ := compact_puncturedTuples_box hU hUP
    obtain ⟨g, hzero, hone, h01⟩ := exists_continuous_zero_one_of_isCompact'
      hA isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hAU)
    let F (y : Fin k → ℝ) := ENNReal.ofReal (g y)
    have hF : Continuous F := ENNReal.continuous_ofReal.comp g.continuous
    have hBound (y : Fin k → ℝ) : F y ≤ 1 := by
      change ENNReal.ofReal (g y) ≤ 1
      exact ENNReal.ofReal_le_one.mpr (h01 y).2
    have hVanishing (y : Fin k → ℝ) (hy : y ∉ U) : F y = 0 := by
      have hg : g y = 0 := hzero (show y ∈ (interior U)ᶜ from fun h => hy (interior_subset h))
      simp [F, hg]
    have hSupp (y : Fin k → ℝ) (hy : ∃ i, y i ∉ K) : F y = 0 := by
      obtain ⟨i, hi⟩ := hy
      exact hVanishing y (fun hu => hi (hUK y hu i))
    have hUB : IsCompact (val ⁻¹' U) := by
      apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hU
      rwa [Subtype.range_coe]
    calc
      μp B = ∫⁻ y : PuncturedTuple k, B.indicator (fun _ => 1) y ∂μp :=
        (lintegral_indicator_one hB.measurableSet).symm
      _ ≤ ∫⁻ y : PuncturedTuple k, F y.val ∂μp := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ B
        · have hg : g y.val = 1 := hone (mem_image_of_mem val hy)
          simp [hy, F, hg]
        · simp [hy]
      _ = ∫⁻ y : PuncturedTuple k, F y.val ∂νp := hLocal hK hKP F hF ENNReal.one_ne_top hBound hSupp
      _ ≤ ∫⁻ y : PuncturedTuple k, (val ⁻¹' U).indicator (fun _ => 1) y ∂νp := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ val ⁻¹' U
        · simpa only [indicator_of_mem hy] using hBound y.val
        · simp only [indicator_of_notMem hy, hVanishing y.val hy, le_refl]
      _ = νp (val ⁻¹' U) := lintegral_indicator_one hUB.measurableSet
      _ < ∞ := hUB.measure_lt_top
  change μp = νp
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  let F₀ : (Fin k → ℝ) → ℝ≥0 := val.extend f 0
  let F (y : Fin k → ℝ) := (F₀ y : ℝ≥0∞)
  have hf₀ : Continuous F₀ :=
    HasCompactSupport.continuous_extend_zero hOpen f.continuous f.hasCompactSupport
  have hF : Continuous F := ENNReal.continuous_coe.comp hf₀
  let B := val '' tsupport (f : PuncturedTuple k → ℝ≥0)
  have hB : IsCompact B := f.hasCompactSupport.image continuous_subtype_val
  have hBP : B ⊆ puncturedTuples k := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  obtain ⟨K, hK, hKP, hBK⟩ := compact_puncturedTuples_box hB hBP
  have hSub : tsupport F₀ ⊆ B :=
    f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
  have hZero (y : Fin k → ℝ) (hy : y ∉ B) : F₀ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy' => hy (hSub hy'))
  have hF₀Val (y : PuncturedTuple k) : F₀ y.val = f y :=
    Subtype.val_injective.extend_apply _ _ _
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.isCompact_range f.continuous).bddAbove
  have hBound (y : Fin k → ℝ) : F y ≤ (C : ℝ≥0∞) := by
    change (F₀ y : ℝ≥0∞) ≤ _
    apply ENNReal.coe_le_coe.mpr
    by_cases hy : y ∈ puncturedTuples k
    · let z : PuncturedTuple k := ⟨y, hy⟩
      exact (hF₀Val z).trans_le (hC (Set.mem_range_self z))
    · rw [hZero y (fun h => hy (hBP h))]
      exact zero_le
  have hSupp (y : Fin k → ℝ) (hy : ∃ i, y i ∉ K) : F y = 0 := by
    obtain ⟨i, hi⟩ := hy
    simp [F, hZero y (fun hb => hi (hBK y hb i))]
  have hTest := hLocal hK hKP F hF (ENNReal.coe_ne_top (r := C)) hBound hSupp
  have hVal (y : PuncturedTuple k) : F y.val = (f y : ℝ≥0∞) := by simp [F, hF₀Val y]
  have hInt (m : Measure (PuncturedTuple k)) [IsFiniteMeasureOnCompacts m] :
      Integrable (fun y => (f y : ℝ)) m :=
    (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left f.hasCompactSupport rfl)
  simp_rw [hVal] at hTest
  rw [lintegral_coe_eq_integral _ (hInt μp), lintegral_coe_eq_integral _ (hInt νp)] at hTest
  have hNonneg (m : Measure (PuncturedTuple k)) : 0 ≤ ∫ y, (f y : ℝ) ∂m :=
    integral_nonneg fun y => (f y).property
  exact (ENNReal.ofReal_eq_ofReal_iff (hNonneg μp) (hNonneg νp)).mp hTest

/-- Nonnegative local continuous tuple tests suffice to identify the factorial correlations.
The a.e. nonnegativity of the determinant density is supplied separately. -/
theorem isHuaPickrellDeterminantal_of_localContinuousTests {s : ℝ} {μ : Measure Omega}
    (hlocal : ∀ {k : ℕ} {K : Set ℝ}, IsCompact K → K ⊆ huaPickrellPointSpace →
      ∀ f : (Fin k → ℝ) → ℝ≥0∞, Continuous f → ∀ {C : ℝ≥0∞}, C ≠ ∞ →
        (∀ y, f y ≤ C) → (∀ y, (∃ j, y j ∉ K) → f y = 0) →
        (∫⁻ ω, huaPickrellFactorialStatistic f ω ∂μ) =
          ∫⁻ y, f y * ENNReal.ofReal (huaPickrellCorrelation s y)
            ∂volume.restrict {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace})
    (hnonneg : ∀ k : ℕ, ∀ᵐ y
      ∂volume.restrict {y : Fin (k + 1) → ℝ | ∀ j, y j ∈ huaPickrellPointSpace},
        0 ≤ huaPickrellCorrelation s y) :
    IsHuaPickrellDeterminantal s μ := by
  intro k
  refine ⟨hnonneg k, ?_⟩
  intro f hf
  calc
    _ = ∫⁻ y : PuncturedTuple (k + 1), f y.val ∂puncturedFactorialMeasure μ (k + 1) :=
      (lintegral_puncturedFactorialMeasure μ f hf).symm
    _ = ∫⁻ y : PuncturedTuple (k + 1), f y.val ∂puncturedDeterminantMeasure s (k + 1) := by
      rw [puncturedFactorialMeasure_eq_determinant (hlocal (k := k + 1))]
    _ = _ := lintegral_puncturedDeterminantMeasure s f hf

end

end ISDE
