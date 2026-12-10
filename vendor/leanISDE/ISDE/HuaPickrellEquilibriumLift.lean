import ISDE.HuaPickrellEquilibriumDefinition
import Mathlib.MeasureTheory.Constructions.Pi
import OrbitalBeta.Foundations.OmegaChart
import OrbitalBeta.Foundations.OVPointConfiguration

/-! The two signed point rows determine the enhanced state on Ω⁰. The
one-point correlation identity makes the strict and closed cutoffs equivalent
almost surely. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

theorem measurableSet_huaPickrellPointSpace : MeasurableSet huaPickrellPointSpace :=
  (measurableSet_singleton (0 : ℝ)).compl

theorem measurable_huaPickrellSignedPoint (i : ℕ ⊕ ℕ) :
    Measurable (fun ω => huaPickrellSignedPoint ω i) := by
  cases i with
  | inl i => exact measurable_alphaPlus_eval i
  | inr i => exact (measurable_alphaMinus_eval i).neg

theorem measurable_huaPickrellFactorialStatistic {k : ℕ} {f : (Fin k → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (huaPickrellFactorialStatistic f) := by
  let : Countable (Fin k ↪ (ℕ ⊕ ℕ)) := Function.Embedding.coe_injective.countable
  apply Measurable.tsum
  intro e
  refine (hf.indicator ?_).comp (measurable_pi_iff.mpr fun i =>
    measurable_huaPickrellSignedPoint (e i))
  rw [show {y : Fin k → ℝ | ∀ i, y i ∈ huaPickrellPointSpace} =
      ⋂ i, (fun y : Fin k → ℝ => y i) ⁻¹' huaPickrellPointSpace by ext y; simp]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_huaPickrellPointSpace

/-- Absolute continuity excludes any Lebesgue-null set of distinct-label
tuples of genuine (nonzero) points. -/
theorem IsHuaPickrellDeterminantal.ae_tuple_notMem_nullSet {s : ℝ} {μ : Measure Omega}
    (h : IsHuaPickrellDeterminantal s μ) {k : ℕ} {A : Set (Fin (k + 1) → ℝ)}
    (hA : MeasurableSet A) (hnull : volume A = 0) :
    ∀ᵐ ω ∂μ, ∀ e : Fin (k + 1) ↪ (ℕ ⊕ ℕ),
      (∀ j, huaPickrellSignedPoint ω (e j) ≠ 0) →
        (fun j => huaPickrellSignedPoint ω (e j)) ∉ A := by
  let f : (Fin (k + 1) → ℝ) → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hA
  have hnull' : (volume.restrict {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ huaPickrellPointSpace}) A = 0 :=
    (Measure.restrict_le_self _).trans_eq hnull |>.antisymm bot_le
  have hzero : ∫⁻ ω, huaPickrellFactorialStatistic f ω ∂μ = 0 := by
    rw [(h k).2 f hf]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hae : ∀ᵐ y ∂(volume.restrict {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ huaPickrellPointSpace}),
        y ∉ A := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull'
    filter_upwards [hae] with y hy
    change f y * ENNReal.ofReal (huaPickrellCorrelation s y) = 0
    rw [show f y = 0 from indicator_of_notMem hy _, zero_mul]
  filter_upwards [(lintegral_eq_zero_iff' (measurable_huaPickrellFactorialStatistic hf).aemeasurable).mp
    hzero] with ω hω
  intro e he hmem
  have hp : (fun j => huaPickrellSignedPoint ω (e j)) ∈
      {y : Fin (k + 1) → ℝ | ∀ j, y j ∈ huaPickrellPointSpace} := he
  have hterm := ENNReal.le_tsum (f := fun e : Fin (k + 1) ↪ (ℕ ⊕ ℕ) =>
    {y : Fin (k + 1) → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}.indicator f
      (fun j => huaPickrellSignedPoint ω (e j))) e
  change _ ≤ huaPickrellFactorialStatistic f ω at hterm
  rw [indicator_of_mem hp, hω] at hterm
  change A.indicator (fun _ => (1 : ℝ≥0∞)) (fun j => huaPickrellSignedPoint ω (e j)) ≤ 0 at hterm
  rw [indicator_of_mem hmem] at hterm
  exact (not_le_of_gt zero_lt_one) hterm

/-- Absolute continuity of the first factorial measure excludes every fixed
nonzero coordinate value, simultaneously for all labels. -/
theorem IsHuaPickrellDeterminantal.ae_signedPoint_ne {s : ℝ} {μ : Measure Omega}
    (h : IsHuaPickrellDeterminantal s μ) {r : ℝ} (hr : r ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ i, huaPickrellSignedPoint ω i ≠ r := by
  let y₀ : Fin 1 → ℝ := fun _ => r
  filter_upwards [h.ae_tuple_notMem_nullSet (measurableSet_singleton y₀)
    (measure_singleton y₀)] with ω hω
  intro i hi
  let e : Fin 1 ↪ (ℕ ⊕ ℕ) := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  exact hω e (fun _ => hi ▸ hr) (funext fun _ => hi)

/-- The second factorial measure excludes repetitions of nonzero points. -/
theorem IsHuaPickrellDeterminantal.ae_signedPoint_simple {s : ℝ} {μ : Measure Omega}
    (h : IsHuaPickrellDeterminantal s μ) :
    ∀ᵐ ω ∂μ, ∀ i j, huaPickrellSignedPoint ω i ≠ 0 →
      huaPickrellSignedPoint ω i = huaPickrellSignedPoint ω j → i = j := by
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hnull : volume D = 0 := by
    change (volume.prod volume) D = 0
    rw [Measure.prod_apply hD]
    have hsection (x : ℝ) : Prod.mk x ⁻¹' D = {x} := by
      ext y
      simp [D, eq_comm]
    simp_rw [hsection, measure_singleton, lintegral_zero]
  let E := @MeasurableEquiv.finTwoArrow ℝ _
  have hE := volume_preserving_finTwoArrow ℝ
  have hnull' : volume (E ⁻¹' D) = 0 := by
    rw [← Measure.map_apply E.measurable hD, hE.map_eq]
    exact hnull
  filter_upwards [h.ae_tuple_notMem_nullSet (k := 1) (E.measurable hD) hnull'] with ω hω
  intro i j hi hij
  by_contra hne
  let e : Fin 2 ↪ (ℕ ⊕ ℕ) :=
    ⟨![(i : ℕ ⊕ ℕ), j], by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hne hab).elim
      · exact (hne hab.symm).elim
      · rfl⟩
  apply hω e
  · intro a
    fin_cases a
    · exact hi
    · exact hij ▸ hi
  · exact hij

private theorem huaPickrellPrincipalValueRadius_pos (m : ℕ) :
    0 < huaPickrellPrincipalValueRadius m := by
  unfold huaPickrellPrincipalValueRadius
  positivity

/-- At every positive cutoff the two clipped rows have finite support.
Thus the split sums agree with the single sum of differences in Definition 5.2. -/
theorem huaPickrellClosedPrincipalValueCutoff_eq_tsum (ω : Omega) {r : ℝ} (hr : 0 < r) :
    huaPickrellClosedPrincipalValueCutoff r ω =
      ∑' i, ((if r ≤ ω.alphaPlus i then ω.alphaPlus i else 0) -
        (if r ≤ ω.alphaMinus i then ω.alphaMinus i else 0)) := by
  let f (x : ℝ) := if r ≤ |x| then x else 0
  have hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0 :=
    ⟨r, hr, fun x hx => if_neg (not_le.mpr hx)⟩
  have hs := summable_boundary_point_tests ω f hf
  have hp : Summable (fun i => if r ≤ ω.alphaPlus i then ω.alphaPlus i else 0) := by
    simpa only [f, abs_of_nonneg (ω.plus_nonneg _)] using hs.1
  have hm : Summable (fun i => if r ≤ ω.alphaMinus i then ω.alphaMinus i else 0) := by
    have he (i : ℕ) : -f (-ω.alphaMinus i) =
        if r ≤ ω.alphaMinus i then ω.alphaMinus i else 0 := by
      simp only [f, abs_neg, abs_of_nonneg (ω.minus_nonneg i)]
      split_ifs <;> simp
    simpa only [he] using hs.2.neg
  exact (hp.tsum_sub hm).symm

theorem IsHuaPickrellDeterminantal.ae_closedCutoff_eq_strict {s : ℝ} {μ : Measure Omega}
    (h : IsHuaPickrellDeterminantal s μ) :
    ∀ᵐ ω ∂μ, ∀ m,
      huaPickrellClosedPrincipalValueCutoff (huaPickrellPrincipalValueRadius m) ω =
      huaPickrellPrincipalValueCutoff (huaPickrellPrincipalValueRadius m) ω := by
  have he (m : ℕ) : ∀ᵐ ω ∂μ, (∀ i, ω.alphaPlus i ≠ huaPickrellPrincipalValueRadius m) ∧
      (∀ i, ω.alphaMinus i ≠ huaPickrellPrincipalValueRadius m) := by
    have hr := huaPickrellPrincipalValueRadius_pos m
    filter_upwards [h.ae_signedPoint_ne hr.ne', h.ae_signedPoint_ne (neg_ne_zero.mpr hr.ne')]
      with ω hp hm
    exact ⟨fun i => hp (Sum.inl i), fun i hi => hm (Sum.inr i) (congrArg Neg.neg hi)⟩
  filter_upwards [ae_all_iff.mpr he] with ω hω m
  obtain ⟨hp, hm⟩ := hω m
  unfold huaPickrellClosedPrincipalValueCutoff huaPickrellPrincipalValueCutoff
  simp only [le_iff_lt_or_eq, Ne.symm (hp _), Ne.symm (hm _), or_false]

theorem measurable_huaPickrellClosedPrincipalValueCutoff (r : ℝ) :
    Measurable (huaPickrellClosedPrincipalValueCutoff r) := by
  apply Measurable.sub <;> apply Measurable.tsum <;> intro i
  · exact (measurable_alphaPlus_eval i).ite
      (measurableSet_le measurable_const (measurable_alphaPlus_eval i)) measurable_const
  · exact (measurable_alphaMinus_eval i).ite
      (measurableSet_le measurable_const (measurable_alphaMinus_eval i)) measurable_const

theorem measurableSet_huaPickrellExactLift : MeasurableSet huaPickrellExactLift := by
  let f (n : ℕ) := huaPickrellClosedPrincipalValueCutoff (huaPickrellPrincipalValueRadius n)
  let C (q n : ℕ) := {ω : Omega | dist (f n ω) ω.gamma1 < ((q : ℝ) + 1)⁻¹}
  have hC (q n : ℕ) : MeasurableSet (C q n) :=
    measurableSet_lt ((measurable_huaPickrellClosedPrincipalValueCutoff _).dist measurable_gamma1)
      measurable_const
  have hEq : huaPickrellExactLift = {ω | ω.gamma2 = 0} ∩
      ⋂ q : ℕ, ⋃ M : ℕ, ⋂ n : ℕ, ⋂ (_ : M ≤ n), C q n := by
    ext ω
    change (ω.gamma2 = 0 ∧ Tendsto (fun n => f n ω) atTop (𝓝 ω.gamma1)) ↔ _
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion, C]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h q
      exact Metric.tendsto_atTop.mp h _ (by positivity)
    · intro h
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      have hlim : Tendsto (fun q : ℕ => ((q : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun q : ℕ => 1 / ((q : ℝ) + 1)) atTop (𝓝 0))
      obtain ⟨q, hq⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
      obtain ⟨M, hM⟩ := h q
      exact ⟨M, fun n hn => (hM n hn).trans hq⟩
  rw [hEq]
  exact (measurableSet_eq_fun measurable_gamma2 measurable_const).inter
    (MeasurableSet.iInter fun q => MeasurableSet.iUnion fun M =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hC q n)

theorem mem_huaPickrellExactLift_iff {ω : Omega} :
    ω ∈ huaPickrellExactLift ↔
      ω.delta = (∑' i, ((ω.alphaPlus i)^2 + (ω.alphaMinus i)^2)) ∧
      Tendsto (fun m => huaPickrellClosedPrincipalValueCutoff
        (huaPickrellPrincipalValueRadius m) ω) atTop (𝓝 ω.gamma1) := by
  change (ω.gamma2 = 0 ∧ _) ↔ (ω.delta = ∑' i, ((ω.alphaPlus i)^2 + (ω.alphaMinus i)^2)) ∧ _
  rw [ω.plus_sq_summable.tsum_add ω.minus_sq_summable]
  refine and_congr_left fun _ => ?_
  unfold Omega.delta
  constructor <;> intro h <;> linarith

theorem mem_huaPickrellExactLift_iff_single_sum {ω : Omega} :
    ω ∈ huaPickrellExactLift ↔
      ω.delta = (∑' i, ((ω.alphaPlus i)^2 + (ω.alphaMinus i)^2)) ∧
      Tendsto (fun m => ∑' i, (
        (if huaPickrellPrincipalValueRadius m ≤ ω.alphaPlus i then ω.alphaPlus i else 0) -
        (if huaPickrellPrincipalValueRadius m ≤ ω.alphaMinus i then ω.alphaMinus i else 0)))
        atTop (𝓝 ω.gamma1) := by
  rw [mem_huaPickrellExactLift_iff]
  simp_rw [huaPickrellClosedPrincipalValueCutoff_eq_tsum ω (huaPickrellPrincipalValueRadius_pos _)]

theorem huaPickrellParticleProjection_injOn_exactLift :
    InjOn huaPickrellParticleProjection huaPickrellExactLift := by
  intro ω hω η hη h
  have hp : ω.alphaPlus = η.alphaPlus := congrArg Prod.fst h
  have hm : ω.alphaMinus = η.alphaMinus := congrArg Prod.snd h
  have hcut (m : ℕ) : huaPickrellClosedPrincipalValueCutoff (huaPickrellPrincipalValueRadius m) ω =
      huaPickrellClosedPrincipalValueCutoff (huaPickrellPrincipalValueRadius m) η := by
    simp only [huaPickrellClosedPrincipalValueCutoff, hp, hm]
  exact omega_ext hp hm (tendsto_nhds_unique hω.2 (hη.2.congr fun m => (hcut m).symm))
    (hω.1.trans hη.1.symm)

/-- Once the particle law is specified, there is at most one enhanced
probability supported on the exact lift of Definition 5.2. -/
theorem huaPickrellExactLift_unique {μ ν : ProbabilityMeasure Omega}
    (hμ : ∀ᵐ ω ∂(μ : Measure Omega), ω ∈ huaPickrellExactLift)
    (hν : ∀ᵐ ω ∂(ν : Measure Omega), ω ∈ huaPickrellExactLift)
    (h : (μ : Measure Omega).map huaPickrellParticleProjection =
      (ν : Measure Omega).map huaPickrellParticleProjection) :
    μ = ν := by
  have hmeas := measurableSet_huaPickrellExactLift
  let π := huaPickrellParticleProjection
  have hπ : Measurable π := measurable_huaPickrellParticleProjection
  have hemb : MeasurableEmbedding (huaPickrellExactLift.domRestrict π) :=
    ((continuous_alphaPlus.prodMk continuous_alphaMinus).continuousOn :
      ContinuousOn π huaPickrellExactLift).measurableEmbedding hmeas
      huaPickrellParticleProjection_injOn_exactLift
  have hcoe : MeasurableEmbedding ((↑) : huaPickrellExactLift → Omega) :=
    MeasurableEmbedding.subtype_coe hmeas
  have hm (m : Measure Omega) (hm : ∀ᵐ ω ∂m, ω ∈ huaPickrellExactLift) :
      (m.comap ((↑) : huaPickrellExactLift → Omega)).map ((↑) : huaPickrellExactLift → Omega) = m := by
    rw [map_comap_subtype_coe hmeas, Measure.restrict_eq_self_of_ae_mem hm]
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hm _ hμ, ← hm _ hν]
  congr 1
  apply hemb.map_injective
  change (Measure.comap Subtype.val (μ : Measure Omega)).map (π ∘
    ((↑) : huaPickrellExactLift → Omega)) =
    (Measure.comap Subtype.val (ν : Measure Omega)).map (π ∘
      ((↑) : huaPickrellExactLift → Omega))
  rw [← Measure.map_map hπ hcoe.measurable, ← Measure.map_map hπ hcoe.measurable,
    hm _ hμ, hm _ hν]
  exact h

/-- The probability statement used to transfer Qiu's strict cutoff to
the closed cutoff of the pinned paper. -/
theorem ae_mem_huaPickrellExactLift {s : ℝ} {μ : Measure Omega}
    (h : IsHuaPickrellDeterminantal s μ) (hGaussian : ∀ᵐ ω ∂μ, ω.gamma2 = 0)
    (hPV : ∀ᵐ ω ∂μ, HuaPickrellPrincipalValueExact ω) :
    ∀ᵐ ω ∂μ, ω ∈ huaPickrellExactLift := by
  filter_upwards [h.ae_closedCutoff_eq_strict, hGaussian, hPV] with ω hCut hω hPVω
  exact ⟨hω, hPVω.congr fun m => (hCut m).symm⟩

end ISDE
