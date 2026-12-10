import ISDE.Intertwiners.LinkFellerCriterion
import ISDE.Intertwiners.OrbitalContinuity

/-! Escape of the lower corner laws for unbounded positive finite rows.
The rank-one spline is a positive Dirichlet-weighted average of its knots. -/

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped Topology ProbabilityTheory ENNReal

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

private theorem isCompact_top_sublevel (n : ℕ) (R : ℝ) :
    IsCompact {b : WFin (n+1) | b.val 0 ≤ R} := by
  let C : Set (Fin (n+1) → ℝ) := univ.pi (fun _ => Icc 0 R)
  have hc : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  have ht : IsCompact ((Subtype.val : WFin (n+1) → Fin (n+1) → ℝ) ⁻¹' C) :=
    isClosed_orderedNonnegative.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  convert ht using 1
  ext b
  change b.val 0 ≤ R ↔ b.val ∈ C
  constructor
  · intro h
    exact fun i _ => ⟨b.property.2 _, (b.property.1 (Fin.zero_le i)).trans h⟩
  · exact fun h => (h 0 (mem_univ 0)).2

private theorem rankOneSpline_ae_le_max {n : ℕ} (b : Row (n+1)) :
    ∀ᵐ y ∂rankOneSpline b.val, y ≤ b.val 0 := by
  rw [rankOneSpline]
  apply (ae_map_iff (measurable_weightedTrace _).aemeasurable measurableSet_Iic).mpr
  filter_upwards [dirichletWeights_ae_pos (Nat.succ_pos n) thetaOne,
    dirichletWeights_ae_sum (Nat.succ_pos n) thetaOne] with w hw hsum
  change weightedTrace b.val w ≤ b.val 0
  unfold weightedTrace
  calc
    _ ≤ ∑ i, w i * b.val 0 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b.property (Fin.zero_le i)) (hw i).le
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem positiveDALink_top_Iic_le (n : ℕ) (b : WFin (n+2)) (R : ℝ) :
    positiveDALink n b {a | a.val 0 ≤ R} ≤ rankOneSpline b.val (Iic R) := by
  let μ := dixonAnderson (.finite thetaOne) n (orbitalRow b)
  let C : Set (Row (n+1)) := {a | a.val 0 ≤ R}
  have hx : Measurable (fun a : Row (n+1) => a.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hC : MeasurableSet C := measurableSet_le hx measurable_const
  have h1 : positiveDALink n b {a | a.val 0 ≤ R} = μ C := by
    have h := congrArg (fun ν : Measure (Row (n+1)) => ν C) (map_positiveDALink n b)
    rw [Measure.map_apply continuous_orbitalRow.measurable hC] at h
    exact h
  have h2 : rankOneSpline b.val (Iic R) =
      ∫⁻ a, rankOneSpline a.val (Iic R) ∂μ := by
    change rankOneSpline (orbitalRow b).val (Iic R) = _
    rw [← finiteBottomKernel_one_eq_rankOneSpline (n+1) (orbitalRow b),
      finiteBottomKernel_succ, Kernel.comp_apply' _ _ _ measurableSet_Iic]
    simp_rw [finiteBottomKernel_one_eq_rankOneSpline]
    rfl
  rw [h1, h2, ← lintegral_indicator_one hC]
  apply lintegral_mono
  intro a
  by_cases ha : a ∈ C
  · rw [indicator_of_mem ha]
    exact (mem_ae_iff_prob_eq_one measurableSet_Iic).mp
      ((rankOneSpline_ae_le_max a).mono fun y hy => hy.trans ha) |>.ge
  · rw [indicator_of_notMem ha]
    exact bot_le

private theorem exists_delta_dirichletWeight_small (N : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ dirichletWeights (N+1) thetaOne {w | w 0 ≤ δ} < ε := by
  let μ := dirichletWeights (N+1) thetaOne
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let S (j : ℕ) : Set (Fin (N+1) → ℝ) := {w | w 0 ≤ r j}
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hmono : Antitone S := by
    intro i j hij w hw
    change w 0 ≤ r j at hw
    change w 0 ≤ r i
    exact hw.trans (one_div_le_one_div_of_le (show 0 < (i : ℝ) + 1 by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) _))
  have hm (j : ℕ) : MeasurableSet (S j) := measurableSet_le (measurable_pi_apply 0) measurable_const
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun j => (hm j).nullMeasurableSet) hmono
    ⟨0, measure_ne_top _ _⟩
  have hn : μ (⋂ j, S j) = 0 := by
    have hb : ∀ᵐ w ∂μ, w ∉ ⋂ j, S j := by
      filter_upwards [dirichletWeights_ae_pos (Nat.succ_pos N) thetaOne] with w hw
      intro h
      have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨j, hj⟩ := (ht.eventually_lt_const (hw 0)).exists
      exact (not_le_of_gt hj) (mem_iInter.mp h j)
    exact measure_eq_zero_iff_ae_notMem.mpr hb
  rw [hn] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨r j, hr j, hj⟩

private theorem eventually_rankOneSpline_Iic_small (N : ℕ) (R : ℝ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ b : WFin (N+1) in cocompact (WFin (N+1)),
      rankOneSpline b.val (Iic R) < ε := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_delta_dirichletWeight_small N hε
  let A := (max R 0 + 1) / δ
  filter_upwards [(isCompact_top_sublevel N A).compl_mem_cocompact] with b hb
  have hbig : A < b.val 0 := not_le.mp hb
  have hR : R < b.val 0 * δ := by
    have h := (div_lt_iff₀ hδ).mp hbig
    exact (lt_add_of_le_of_pos (le_max_left R 0) one_pos).trans h
  rw [rankOneSpline, Measure.map_apply (measurable_weightedTrace _) measurableSet_Iic]
  refine (measure_mono_ae ?_).trans_lt hsmall
  filter_upwards [dirichletWeights_ae_pos (Nat.succ_pos N) thetaOne] with w hw
  intro hy
  have hlow : w 0 * b.val 0 ≤ weightedTrace b.val w := by
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hw i).le (b.property.2 i)) (Finset.mem_univ 0)
  apply le_of_not_gt
  intro h
  have h' := mul_le_mul_of_nonneg_right h.le (b.property.2 0)
  rw [mul_comm (b.val 0) δ] at hR
  exact hR.not_ge (h'.trans (hlow.trans hy))

/-- Lemma 2.14 for the adjacent links on the finite positive chambers. -/
theorem preservesC0_positiveDALink (n : ℕ) : PreservesC0 (positiveDALink n) := by
  apply preservesC0_of_compact_escape _ (continuous_positiveDALink n)
  intro C hC
  have ht : Continuous (fun a : WFin (n+1) => a.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  obtain ⟨R, hR⟩ := hC.bddAbove_image ht.continuousOn
  have hsub : C ⊆ {a : WFin (n+1) | a.val 0 ≤ R} :=
    fun a ha => hR (mem_image_of_mem _ ha)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_rankOneSpline_Iic_small (n+1) R (ENNReal.ofReal_pos.mpr hε)] with b hb
  change dist (((positiveDALink n b) C).toReal) 0 < ε
  rw [dist_zero_right, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hl := (measure_mono hsub).trans_lt ((positiveDALink_top_Iic_le n b R).trans_lt hb)
  have h' := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hl
  rwa [ENNReal.toReal_ofReal hε.le] at h'

end ISDE
