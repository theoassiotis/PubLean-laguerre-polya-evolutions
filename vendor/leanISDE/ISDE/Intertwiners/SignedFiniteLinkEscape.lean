import ISDE.Intertwiners.LinkFellerCriterion
import ISDE.Intertwiners.OrbitalContinuity

/-! Static escape infrastructure for the signed, theta-one Dixon--Anderson
links. All rows in this file are weakly ordered; repeated knots are allowed. -/

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped Topology ProbabilityTheory ENNReal

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

private theorem ae_gamma_linearCombination_ne_zero {n : ℕ}
    (a : Fin (n+1) → ℝ) (i : Fin (n+1)) (hi : a i ≠ 0) :
    ∀ᵐ g ∂Measure.pi (fun _ : Fin (n+1) => gammaMeasure 1 1),
      ∑ j, a j * g j ≠ 0 := by
  let : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) |
      a i * p.1 + ∑ j, a (i.succAbove j) * p.2 j ≠ 0} := by
    apply MeasurableSet.compl
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  have he : ∀ᵐ p ∂(gammaMeasure 1 1).prod
      (Measure.pi (fun _ : Fin n => gammaMeasure 1 1)),
      a i * p.1 + ∑ j, a (i.succAbove j) * p.2 j ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm hm).mpr
    apply ae_of_all
    intro g
    have hAc : gammaMeasure (1 : ℝ) 1 ≪ volume := withDensity_absolutelyContinuous _ _
    filter_upwards [(volume.ae_ne
      (-(∑ j, a (i.succAbove j) * g j) / a i)).filter_mono hAc.ae_le] with x hx
    intro h
    apply hx
    apply (eq_div_iff hi).mpr
    linarith
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => gammaMeasure (1 : ℝ) 1) i).quasiMeasurePreserving.ae he
  filter_upwards [h] with g hg
  simpa only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_symm_mk, Fin.removeNth,
    i.sum_univ_succAbove (fun j => a j * g j)] using hg

/-- A nonzero signed row has no atom at zero in its rank-one spline law.
This includes repeated knots and constant nonzero rows. -/
theorem rankOneSpline_singleton_zero {n : ℕ} (a : Fin (n+1) → ℝ)
    (ha : ∃ i, a i ≠ 0) : rankOneSpline a {0} = 0 := by
  obtain ⟨i,hi⟩ := ha
  rw [rankOneSpline, Measure.map_apply (measurable_weightedTrace _) (measurableSet_singleton 0)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  rw [dirichletWeights_eq_map_normalizedWeights]
  apply (ae_map_iff (measurable_normalizedWeights _).aemeasurable ?_).mpr
  · have h := ae_gamma_linearCombination_ne_zero a i hi
    have hsum := independentGamma_sum_pos (Nat.succ_pos n) thetaOne
    filter_upwards [h, hsum] with g hg hs
    change ¬ weightedTrace a (normalizedWeights g) = 0
    unfold weightedTrace normalizedWeights
    simp_rw [div_mul_eq_mul_div, mul_comm (g _) (a _)]
    rw [← sum_div]
    exact div_ne_zero hg hs.ne'
  · exact (measurableSet_eq_fun (measurable_weightedTrace _) measurable_const).compl

/-- Small-ball probabilities tend uniformly to zero on compact families of
nonzero weakly ordered rows. -/
theorem exists_uniform_rankOneSpline_small_ball {n : ℕ} (C : Set (Row (n+1)))
    (hC : IsCompact C) (hzero : ∀ a ∈ C, ∃ i, a.val i ≠ 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ C, rankOneSpline a.val (Icc (-δ) δ) < ε := by
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)
  let S (j : ℕ) : Set ℝ := Icc (-r j) (r j)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrmono : Antitone r := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  have hSmono : Antitone S := fun _ _ hij =>
    Icc_subset_Icc (neg_le_neg (hrmono hij)) (hrmono hij)
  have hS : (⋂ j, S j) = {0} := by
    ext x
    constructor
    · intro hx
      apply mem_singleton_iff.mpr
      by_contra hx0
      have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨j,hj⟩ := (ht.eventually_lt_const (abs_pos.mpr hx0)).exists
      have hbound := mem_iInter.mp hx j
      exact (not_lt_of_ge (abs_le.mpr hbound)) hj
    · rintro rfl
      exact mem_iInter.mpr fun j => ⟨by linarith [hr j], (hr j).le⟩
  let U (j : ℕ) := interior {a : Row (n+1) | rankOneSpline a.val (S j) < ε}
  have hcover : C ⊆ ⋃ j, U j := by
    intro a ha
    have ht := tendsto_measure_iInter_atTop (μ := rankOneSpline a.val)
      (fun j => (isClosed_Icc.measurableSet : MeasurableSet (S j)).nullMeasurableSet)
      hSmono ⟨0, measure_ne_top _ _⟩
    rw [hS, rankOneSpline_singleton_zero a.val (hzero a ha)] at ht
    obtain ⟨j,hj⟩ := (ht.eventually_lt_const hε).exists
    refine mem_iUnion.mpr ⟨j, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      ((continuous_toProbabilityMeasure_rankOneSpline n).tendsto a)
      (isClosed_Icc : IsClosed (S j))
    exact eventually_lt_of_limsup_lt (hp.trans_lt hj)
  have hUmono : Monotone U := by
    intro i j hij
    apply interior_mono
    intro a ha
    exact (measure_mono (hSmono hij)).trans_lt ha
  obtain ⟨j,hj⟩ := hC.elim_directed_cover U (fun _ => isOpen_interior) hcover
    hUmono.directed_le
  refine ⟨r j,hr j,fun a ha => ?_⟩
  exact (interior_subset : U j ⊆ {a : Row (n+1) | rankOneSpline a.val (S j) < ε}) (hj ha)

/-- A rank-one signed corner escapes every bounded interval when its
source row escapes compact sets. -/
theorem eventually_signed_rankOneSpline_Icc_small (n : ℕ) (R : ℝ)
    (hR : 0 ≤ R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ b : Row (n+1) in cocompact (Row (n+1)),
      rankOneSpline b.val (Icc (-R) R) < ε := by
  let C : Set (Row (n+1)) := {a | ‖a.val‖ = 1}
  have hC : IsCompact C := by
    have h : IsCompact ((Subtype.val : Row (n+1) → Fin (n+1) → ℝ) ⁻¹'
        Metric.sphere 0 1) :=
      (isClosed_row (n+1)).isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_sphere (0 : Fin (n+1) → ℝ) 1)
    have he : C = (Subtype.val : Row (n+1) → Fin (n+1) → ℝ) ⁻¹' Metric.sphere 0 1 := by
      ext a
      change ‖a.val‖ = 1 ↔ dist a.val 0 = 1
      rw [dist_zero_right]
    rw [he]
    exact h
  have hzero : ∀ a ∈ C, ∃ i, a.val i ≠ 0 := by
    intro a ha
    by_contra h
    push Not at h
    have hz : a.val = 0 := funext h
    change ‖a.val‖ = 1 at ha
    simp [hz] at ha
  obtain ⟨δ,hδ,hsmall⟩ := exists_uniform_rankOneSpline_small_ball C hC hzero hε
  let A := R / δ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : IsCompact {b : Row (n+1) | ‖b.val‖ ≤ A} := by
    have h : IsCompact ((Subtype.val : Row (n+1) → Fin (n+1) → ℝ) ⁻¹'
        Metric.closedBall 0 A) :=
      (isClosed_row (n+1)).isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_closedBall (0 : Fin (n+1) → ℝ) A)
    have he : {b : Row (n+1) | ‖b.val‖ ≤ A} =
        (Subtype.val : Row (n+1) → Fin (n+1) → ℝ) ⁻¹' Metric.closedBall 0 A := by
      ext a
      change ‖a.val‖ ≤ A ↔ dist a.val 0 ≤ A
      rw [dist_zero_right]
    rw [he]
    exact h
  filter_upwards [hK.compl_mem_cocompact] with b hb
  have hbig : A < ‖b.val‖ := not_le.mp hb
  have hnorm : 0 < ‖b.val‖ := hA.trans hbig
  let a : Row (n+1) := ⟨‖b.val‖⁻¹ • b.val,
    fun i j hij => mul_le_mul_of_nonneg_left (b.property hij) (inv_nonneg.mpr (norm_nonneg _))⟩
  have haC : a ∈ C := by
    change ‖‖b.val‖⁻¹ • b.val‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  have hbound : R / ‖b.val‖ ≤ δ := by
    apply (div_le_iff₀ hnorm).mpr
    have h := (div_lt_iff₀ hδ).mp (lt_trans (lt_add_one (R/δ)) hbig)
    linarith
  apply lt_of_le_of_lt _ (hsmall a haC)
  rw [rankOneSpline, rankOneSpline,
    Measure.map_apply (measurable_weightedTrace _) measurableSet_Icc,
    Measure.map_apply (measurable_weightedTrace _) measurableSet_Icc]
  apply measure_mono
  intro w hw
  change weightedTrace a.val w ∈ Icc (-δ) δ
  have he : weightedTrace a.val w = weightedTrace b.val w / ‖b.val‖ := by
    unfold weightedTrace
    dsimp [a]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  change -δ ≤ weightedTrace b.val w / ‖b.val‖ ∧ weightedTrace b.val w / ‖b.val‖ ≤ δ
  rw [← abs_le]
  calc |weightedTrace b.val w / ‖b.val‖|
      = |weightedTrace b.val w| / ‖b.val‖ := by rw [abs_div, abs_of_pos hnorm]
    _ ≤ R / ‖b.val‖ := div_le_div_of_nonneg_right (abs_le.mpr hw) hnorm.le
    _ ≤ δ := hbound

private theorem rankOneSpline_ae_mem_Icc {n : ℕ} (a : Row (n+1))
    (R : ℝ) (ha : ∀ i, |a.val i| ≤ R) :
    ∀ᵐ y ∂rankOneSpline a.val, y ∈ Icc (-R) R := by
  rw [rankOneSpline]
  apply (ae_map_iff (measurable_weightedTrace _).aemeasurable measurableSet_Icc).mpr
  filter_upwards [dirichletWeights_ae_pos (Nat.succ_pos n) thetaOne,
    dirichletWeights_ae_sum (Nat.succ_pos n) thetaOne] with w hw hs
  change -R ≤ weightedTrace a.val w ∧ weightedTrace a.val w ≤ R
  constructor
  · calc
      -R = ∑ i, w i * (-R) := by rw [← sum_mul, hs, one_mul]
      _ ≤ weightedTrace a.val w := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (ha i)).1 (hw i).le
  · calc
      weightedTrace a.val w ≤ ∑ i, w i * R := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (abs_le.mp (ha i)).2 (hw i).le
      _ = R := by rw [← sum_mul, hs, one_mul]

/-- The probability of a bounded signed lower corner is controlled by the
rank-one Dirichlet trace of the same upper row. -/
theorem signedDALink_rowBox_le_rankOneSpline (n : ℕ) (b : Row (n+2)) (R : ℝ) :
    dixonAnderson (.finite thetaOne) n b {a | ∀ i, |a.val i| ≤ R} ≤
      rankOneSpline b.val (Icc (-R) R) := by
  let μ := dixonAnderson (.finite thetaOne) n b
  let C : Set (Row (n+1)) := {a | ∀ i, |a.val i| ≤ R}
  have hC : MeasurableSet C := by
    simp only [C, ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have hx : Measurable (fun a : Row (n+1) => a.val i) :=
      (measurable_pi_apply i).comp measurable_subtype_coe
    exact measurableSet_le (continuous_abs.measurable.comp hx) measurable_const
  have he : rankOneSpline b.val (Icc (-R) R) =
      ∫⁻ a, rankOneSpline a.val (Icc (-R) R) ∂μ := by
    rw [← finiteBottomKernel_one_eq_rankOneSpline (n+1) b,
      finiteBottomKernel_succ, Kernel.comp_apply' _ _ _ measurableSet_Icc]
    simp_rw [finiteBottomKernel_one_eq_rankOneSpline]
    rfl
  rw [he]
  change μ C ≤ _
  rw [← lintegral_indicator_one hC]
  apply lintegral_mono
  intro a
  by_cases ha : a ∈ C
  · rw [indicator_of_mem ha]
    exact ((mem_ae_iff_prob_eq_one measurableSet_Icc).mp
      (rankOneSpline_ae_mem_Icc a R ha)).ge
  · rw [indicator_of_notMem ha]
    exact bot_le

/-- The actual adjacent signed Dixon--Anderson links preserve C₀, also
at rows with repeated coordinates. This is static theta-one link data. -/
theorem preservesC0_signedDALink (n : ℕ) :
    PreservesC0 (dixonAnderson (.finite thetaOne) n) := by
  apply preservesC0_of_compact_escape _ (dixonAnderson_feller (.finite thetaOne) n)
  intro C hC
  have ht : Continuous (fun a : Row (n+1) => ‖a.val‖) := continuous_subtype_val.norm
  obtain ⟨M,hM⟩ := hC.bddAbove_image ht.continuousOn
  let R := max M 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsub : C ⊆ {a : Row (n+1) | ∀ i, |a.val i| ≤ R} := by
    intro a ha i
    calc |a.val i| = ‖a.val i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖a.val‖ := norm_le_pi_norm _ _
      _ ≤ M := hM (mem_image_of_mem _ ha)
      _ ≤ R := le_max_left _ _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_signed_rankOneSpline_Icc_small (n+1) R hR
    (ENNReal.ofReal_pos.mpr hε)] with b hb
  change dist ((dixonAnderson (.finite thetaOne) n b) C).toReal 0 < ε
  rw [dist_zero_right, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hl := (measure_mono hsub).trans_lt
    ((signedDALink_rowBox_le_rankOneSpline n b R).trans_lt hb)
  have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hl
  rwa [ENNReal.toReal_ofReal hε.le] at h

end ISDE
