module

public import InterlacingDiffusions.Stochastic.GaussianSchauderKernel
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! A positive-probability small bridge event for the Gaussian Schauder process. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

attribute [local instance] gaussianSequenceMeasure_probability

private abbrev coefficientSpace (s : Set ℕ) : MeasurableSpace GaussianSequenceSample :=
  ⨆ j ∈ s, MeasurableSpace.comap (gaussianCoordinate j) inferInstance

private theorem coefficientSpace_mono {s t : Set ℕ} (h : s ⊆ t) :
    coefficientSpace s ≤ coefficientSpace t :=
  iSup₂_le fun j hj => le_iSup₂_of_le j (h hj) le_rfl

private theorem coefficientSpace_le (s : Set ℕ) :
    coefficientSpace s ≤ (inferInstance : MeasurableSpace GaussianSequenceSample) :=
  iSup₂_le fun j _ => (measurable_gaussianCoordinate j).comap_le

private theorem measurable_coefficient {s : Set ℕ} {j : ℕ} (hj : j ∈ s) :
    Measurable[coefficientSpace s] (gaussianCoordinate j) :=
  Measurable.of_comap_le (le_iSup₂_of_le j hj le_rfl)

private theorem indep_coefficientSpace {s t : Set ℕ} (h : Disjoint s t) :
    Indep (coefficientSpace s) (coefficientSpace t) gaussianSequenceMeasure :=
  indep_iSup_of_disjoint (fun j => (measurable_gaussianCoordinate j).comap_le)
    gaussianCoordinate_iIndepFun h

private def smallCoefficients (s : Finset ℕ) (δ : ℝ) : Set GaussianSequenceSample :=
  ⋂ j ∈ s, gaussianCoordinate j ⁻¹' Ioo (-δ) δ

private theorem smallCoefficients_measurable (s : Finset ℕ) (δ : ℝ) :
    MeasurableSet[coefficientSpace (s : Set ℕ)] (smallCoefficients s δ) :=
  MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj : j ∈ s =>
    measurable_coefficient (show j ∈ (s : Set ℕ) from hj) measurableSet_Ioo

private theorem smallCoefficients_pos (s : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < gaussianSequenceMeasure (smallCoefficients s δ) := by
  rw [smallCoefficients, gaussianCoordinate_iIndepFun.measure_inter_preimage_eq_mul s
    (sets := fun _ => Ioo (-δ) δ) (fun _ _ => measurableSet_Ioo)]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ hj
  have h := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero
  have hz : gaussianReal 0 1 (Ioo (-δ) δ) = 0 := by
    rw [← (gaussianCoordinate_hasLaw j).map_eq, Measure.map_apply]
    · exact hj
    · exact measurable_gaussianCoordinate j
    · exact measurableSet_Ioo
  have hv := h hz
  rw [Real.volume_Ioo] at hv
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hv

private def goodTail (N : ℕ) : Set GaussianSequenceSample :=
  {ω | ∀ m ≥ N, ∀ k : Fin (2 ^ m),
    |gaussianCoordinate (dyadicGaussianIndex m k) ω| < (m : ℝ)}

private theorem goodTail_mono : Monotone goodTail :=
  fun _ _ h _ hω m hm k => hω m (h.trans hm) k

private theorem goodTail_measurable (N : ℕ) :
    MeasurableSet[coefficientSpace (Ici (2 ^ N))] (goodTail N) := by
  simp only [goodTail, ofPred_forall]
  refine MeasurableSet.iInter fun m => .iInter fun hm => .iInter fun k => ?_
  have hk : dyadicGaussianIndex m k ∈ Ici (2 ^ N) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans (Nat.le_add_right _ _)
  exact measurableSet_lt (continuous_abs.measurable.comp (measurable_coefficient hk)) measurable_const

private theorem exists_goodTail_pos : ∃ N, 0 < gaussianSequenceMeasure (goodTail N) := by
  by_contra! h
  have hz : gaussianSequenceMeasure (⋃ N, goodTail N) = 0 :=
    measure_iUnion_null_iff.mpr (fun N => le_antisymm (h N) zero_le)
  have he : ∀ᵐ ω ∂gaussianSequenceMeasure, ω ∈ ⋃ N, goodTail N := by
    filter_upwards [gaussianCoefficients_eventually_bounded] with ω hω
    obtain ⟨N,hN⟩ := eventually_atTop.mp hω
    exact mem_iUnion.mpr ⟨N, hN⟩
  have hf : ∀ᵐ ω ∂gaussianSequenceMeasure, ω ∉ ⋃ N, goodTail N :=
    measure_eq_zero_iff_ae_notMem.mp hz
  exact eventually_const.mp ((he.and hf).mono fun _ h => h.2 h.1)

private theorem norm_gaussianSchauderLevel_le_const (m : ℕ) (ω : GaussianSequenceSample)
    {D : ℝ} (hD : 0 ≤ D)
    (hω : ∀ k : Fin (2 ^ m), ‖gaussianCoordinate (dyadicGaussianIndex m k) ω‖ ≤ D)
    (t : ℝ) : ‖gaussianSchauderLevel m t ω‖ ≤ schauderAmplitude m * D := by
  unfold gaussianSchauderLevel
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (schauderAmplitude_nonneg m)]
  exact mul_le_mul_of_nonneg_left (norm_sum_schauderHat_le _ _ D hD hω)
    (schauderAmplitude_nonneg m)

private theorem schauderMajorant_tail_tendsto :
    Tendsto (fun N : ℕ => ∑' m : ℕ, ((m + N : ℕ) : ℝ) * schauderAmplitude (m + N))
      atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun m => m * schauderAmplitude m
  have hb : Summable b := summable_schauderLevel_majorant
  have he (N : ℕ) : (∑' m, b (m + N)) = (∑' m, b m) - ∑ m ∈ Finset.range N, b m := by
    have h := hb.sum_add_tsum_nat_add N
    linarith only [h]
  change Tendsto (fun N : ℕ => ∑' m, b (m + N)) atTop (𝓝 0)
  simp_rw [he]
  simpa only [sub_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∑' m, b m) atTop (𝓝 (∑' m, b m))).sub
      hb.hasSum.tendsto_sum_nat

private theorem schauderBridge_small_of_coefficients (N : ℕ) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hLow : (∑ m ∈ Finset.range N, schauderAmplitude m) * δ < ε / 2)
    (hHigh : (∑' m : ℕ, ((m + N : ℕ) : ℝ) * schauderAmplitude (m + N)) < ε / 2)
    (ω : GaussianSequenceSample) (hωL : ω ∈ smallCoefficients (Finset.Ico 1 (2 ^ N)) δ)
    (hωR : ω ∈ goodTail N) (t : ℝ) :
    ‖∑' m, gaussianSchauderLevel m t ω‖ < ε := by
  let f : ℕ → ℝ := fun m => gaussianSchauderLevel m t ω
  let b : ℕ → ℝ := fun m => m * schauderAmplitude m
  have hb : Summable b := summable_schauderLevel_majorant
  have hf : Summable f := hb.of_norm_bounded_eventually_nat <|
    (eventually_ge_atTop N).mono fun m hm => norm_gaussianSchauderLevel_le m ω (hωR m hm) t
  have hLowBound : ‖∑ m ∈ Finset.range N, f m‖ ≤ (∑ m ∈ Finset.range N, schauderAmplitude m) * δ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hm' : m < N := Finset.mem_range.mp hm
    apply norm_gaussianSchauderLevel_le_const m ω hδ
    intro k
    have hj : dyadicGaussianIndex m k ∈ Finset.Ico 1 (2 ^ N) :=
      Finset.mem_Ico.mpr ⟨(Nat.one_le_pow m 2 (by decide)).trans (Nat.le_add_right _ _),
        dyadicGaussianIndex_lt hm' k⟩
    have hi := mem_iInter.mp (mem_iInter.mp hωL (dyadicGaussianIndex m k)) hj
    have hi' : gaussianCoordinate (dyadicGaussianIndex m k) ω ∈ Ioo (-δ) δ := hi
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hi'.1.le, hi'.2.le⟩
  have hft : Summable (fun m => ‖f (m + N)‖) :=
    hf.norm.comp_injective (add_left_injective N)
  have hbt : Summable (fun m => b (m + N)) := hb.comp_injective (add_left_injective N)
  have hTail : ‖∑' m, f (m + N)‖ ≤ ∑' m, b (m + N) :=
    (norm_tsum_le_tsum_norm hft).trans (hft.tsum_le_tsum
      (fun m => norm_gaussianSchauderLevel_le (m + N) ω (hωR _ (Nat.le_add_left _ _)) t) hbt)
  change ‖∑' m, f m‖ < ε
  rw [← hf.sum_add_tsum_nat_add N]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add (hLowBound.trans_lt hLow) (hTail.trans_lt hHigh)).trans_le (by linarith))

/-- A positive-probability event on which the entire unit Schauder bridge is
uniformly small. The event uses only nonzero-index coefficients and is
independent of any measurable event in the endpoint coefficient. -/
theorem exists_gaussianSchauderBridge_small_event (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Set GaussianSequenceSample, MeasurableSet S ∧ 0 < gaussianSequenceMeasure S ∧
      (∀ ω ∈ S, ∀ t : ℝ, ‖gaussianSchauderSeries t ω - t * gaussianCoordinate 0 ω‖ < ε) ∧
      ∀ A : Set ℝ, MeasurableSet A →
        gaussianSequenceMeasure (gaussianCoordinate 0 ⁻¹' A ∩ S) =
          gaussianSequenceMeasure (gaussianCoordinate 0 ⁻¹' A) * gaussianSequenceMeasure S := by
  obtain ⟨N₀,hN₀⟩ := exists_goodTail_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((schauderMajorant_tail_tendsto.eventually
    (gt_mem_nhds (by linarith : 0 < ε/2))))
  let M := max N N₀
  let B := ∑ m ∈ Finset.range M, schauderAmplitude m
  have hB : 0 ≤ B := Finset.sum_nonneg (fun m _ => schauderAmplitude_nonneg m)
  let δ := (ε / 2) / (B + 1)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  have hLow : B * δ < ε / 2 := by
    have h : δ * (B + 1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let s : Finset ℕ := Finset.Ico 1 (2 ^ M)
  let S := smallCoefficients s δ ∩ goodTail M
  have hLs := smallCoefficients_measurable s δ
  have hRs := goodTail_measurable M
  have hd : Disjoint (s : Set ℕ) (Ici (2 ^ M)) := by
    refine Set.disjoint_left.mpr fun j hj hj' => ?_
    exact (Finset.mem_Ico.mp (show j ∈ s from hj)).2.not_ge hj'
  have hπ : gaussianSequenceMeasure S =
      gaussianSequenceMeasure (smallCoefficients s δ) * gaussianSequenceMeasure (goodTail M) :=
    ((indep_coefficientSpace hd).indepSet_of_measurableSet hLs hRs).measure_inter_eq_mul
  let U : Set ℕ := {j | j ≠ 0}
  have hsu : (s : Set ℕ) ⊆ U := fun j hj =>
    Nat.ne_of_gt (Finset.mem_Ico.mp (show j ∈ s from hj)).1
  have htu : Ici (2 ^ M) ⊆ U := fun j hj =>
    Nat.ne_of_gt ((Nat.one_le_pow M 2 (by decide)).trans (show 2 ^ M ≤ j from hj))
  have hSm : MeasurableSet[coefficientSpace U] S :=
    (coefficientSpace_mono hsu _ hLs).inter (coefficientSpace_mono htu _ hRs)
  refine ⟨S, coefficientSpace_le U _ hSm, ?_, ?_, ?_⟩
  · rw [hπ]
    exact ENNReal.mul_pos (smallCoefficients_pos s hδ).ne'
      (hN₀.trans_le (measure_mono (goodTail_mono (le_max_right _ _)))).ne'
  · intro ω hω t
    rw [gaussianSchauderSeries, add_sub_cancel_left]
    exact schauderBridge_small_of_coefficients M hδ.le hLow (hN M (le_max_left _ _)) ω hω.1 hω.2 t
  · intro A hA
    have hd₀ : Disjoint ({0} : Set ℕ) U := by simp [U]
    exact ((indep_coefficientSpace hd₀).indepSet_of_measurableSet
      (measurable_coefficient (show 0 ∈ ({0} : Set ℕ) from rfl) hA) hSm).measure_inter_eq_mul

end InterlacingDiffusions.Stochastic
