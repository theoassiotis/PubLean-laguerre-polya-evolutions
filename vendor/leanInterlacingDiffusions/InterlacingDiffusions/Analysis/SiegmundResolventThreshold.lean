module

public import InterlacingDiffusions.Analysis.ScalarCDFContinuity
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Passage from compact resolvent tests to the threshold identity in Appendix 6.
Lebesgue-normalized approximations approach the threshold from below and
retain the inclusive right tail of the full dual resolvent. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped Topology

namespace InterlacingDiffusions

/-- The speed primitive over the actual interval to the left of the threshold. -/
def speedCumulativeAlong {E : Type*} [Preorder E] (ι : ℝ → E)
    (I : Set ℝ) (m f : ℝ → ℝ) (w : E) : ℝ :=
  ∫ z in I ∩ ι ⁻¹' Iic w, m z * f z

abbrev speedCumulative (I : Set ℝ) (m f : ℝ → ℝ) (w : ℝ) : ℝ :=
  speedCumulativeAlong id I m f w

private theorem exists_oneSided_bumps {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ n, Icc (x - d n) x ⊆ I) ∧
      ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n y, 0 ≤ g n y) ∧
        (∀ n, tsupport (g n) = Icc (x - d n) x) ∧ (∀ n, ∫ z, g n z = 1) := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds hx)
  let d : ℕ → ℝ := fun n => ε / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, div_eq_mul_inv, one_div, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
  have hl (n : ℕ) : d n ≤ ε := by
    dsimp [d]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs (n : ℕ) : Icc (x - d n) x ⊆ I := by
    apply Subset.trans _ hsub
    rw [Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by linarith [hl n]) (by linarith)
  let φ (n : ℕ) : ContDiffBump ((x - d n + x) / 2) :=
    { rIn := d n / 4
      rOut := d n / 2
      rIn_pos := by linarith [hp n]
      rIn_lt_rOut := by linarith [hp n] }
  refine ⟨d,hp,hd,hs,fun n => (φ n).normed volume,
    fun n => (φ n).continuous_normed, fun n => (φ n).nonneg_normed, ?_,
    fun n => (φ n).integral_normed⟩
  intro n
  rw [(φ n).tsupport_normed_eq, Real.Icc_eq_closedBall]
  congr 1
  change d n / 2 = (x - (x - d n)) / 2
  ring

private theorem oneSided_cumulative_tendsto {E : Type*} [TopologicalSpace E]
    [LinearOrder E] [OrderTopology E] [MeasurableSpace E] [BorelSpace E]
    (ι : ℝ → E) (hι : Continuous ι) (hιm : StrictMono ι)
    {I : Set ℝ} {x : ℝ} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hs : ∀ n, Icc (x - d n) x ⊆ I)
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, Continuous (g n)) (hgn : ∀ n z, 0 ≤ g n z)
    (hgK : ∀ n, tsupport (g n) = Icc (x - d n) x) (hg1 : ∀ n, ∫ z, g n z = 1)
    (ν : Measure E) [IsFiniteMeasure ν] :
    Tendsto (fun n => ∫ w, (∫ z in I ∩ ι ⁻¹' Iic w, g n z) ∂ν) atTop
      (𝓝 (ν.real (Ici (ι x)))) := by
  let C : ℕ → E → ℝ := fun n w => ∫ z in I ∩ ι ⁻¹' Iic w, g n z
  have hlim : Tendsto (fun n => ι (x - d n)) atTop (𝓝 (ι x)) :=
    hι.continuousAt.tendsto.comp (by simpa only [sub_zero] using tendsto_const_nhds.sub hd)
  have hi (n : ℕ) : Integrable (g n) volume :=
    (hg n).integrable_of_hasCompactSupport (by rw [HasCompactSupport, hgK n]; exact isCompact_Icc)
  have hC (n : ℕ) : Monotone (C n) := by
    intro u v huv
    apply setIntegral_mono_set (hi n).integrableOn (Eventually.of_forall (hgn n))
    exact Filter.Eventually.of_forall (inter_subset_inter_right I (preimage_mono (Iic_subset_Iic.mpr huv)))
  have hn (n : ℕ) (w : E) : 0 ≤ C n w :=
    setIntegral_nonneg_of_ae (Eventually.of_forall (hgn n))
  have hb (n : ℕ) (w : E) : C n w ≤ 1 := by
    rw [← hg1 n]
    exact setIntegral_le_integral (hi n) (Eventually.of_forall (hgn n))
  have hz (n : ℕ) (z : ℝ) (h : z ∉ Icc (x - d n) x) : g n z = 0 :=
    image_eq_zero_of_notMem_tsupport (by rwa [hgK n])
  rw [← integral_indicator_one measurableSet_Ici]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun n => (hC n).measurable.aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn n w)]
      exact hb n w
  · exact integrable_const _
  · exact Eventually.of_forall fun w => by
      by_cases hw : ι x ≤ w
      · rw [indicator_of_mem (show w ∈ Ici (ι x) from hw)]
        apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun n => by
          change 1 = C n w
          rw [← hg1 n]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := I ∩ ι ⁻¹' Iic w) fun z hz' =>
            hz n z (fun hzK => hz' ⟨hs n hzK, (hιm.monotone hzK.2).trans hw⟩)).symm
      · rw [indicator_of_notMem (show w ∉ Ici (ι x) from hw)]
        apply tendsto_const_nhds.congr'
        filter_upwards [hlim.eventually (lt_mem_nhds (lt_of_not_ge hw))] with n hn'
        change 0 = C n w
        symm
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro z hz'
        apply hz n z
        intro hK
        have hleft : x - d n ≤ z := hK.1
        have hright : ι z ≤ w := hz'.2
        exact (not_lt_of_ge ((hιm.monotone hleft).trans hright)) hn'

private theorem oneSided_average_tendsto {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I)
    {A : ℝ → ℝ} (hA : ContinuousOn A I) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hs : ∀ n, Icc (x - d n) x ⊆ I)
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, Continuous (g n)) (hgn : ∀ n z, 0 ≤ g n z)
    (hgK : ∀ n, tsupport (g n) = Icc (x - d n) x) (hg1 : ∀ n, ∫ z, g n z = 1) :
    Tendsto (fun n => ∫ z in I, g n z * A z) atTop (𝓝 (A x)) := by
  let K (n : ℕ) := Icc (x - d n) x
  have hz (n : ℕ) (z : ℝ) (h : z ∉ K n) : g n z = 0 :=
    image_eq_zero_of_notMem_tsupport (by rwa [hgK n])
  have hrew (n : ℕ) (a : ℝ → ℝ) :
      (∫ z in I, g n z * a z) = ∫ z in K n, g n z * a z := by
    have hB (J : Set ℝ) (hJ : K n ⊆ J) :
        (∫ z in J, g n z * a z) = ∫ z, g n z * a z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz' => by rw [hz n z (fun h => hz' (hJ h)), zero_mul])
    rw [hB I (hs n), hB (K n) Subset.rfl]
  have hmass (n : ℕ) : ∫ z in K n, g n z = 1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hz n)).trans (hg1 n)
  have hi (n : ℕ) : IntegrableOn (g n) (K n) :=
    (hg n).continuousOn.integrableOn_compact isCompact_Icc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδA⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (hI.mem_nhds hx))
    (ε / 2) (by positivity)
  filter_upwards [hd.eventually (gt_mem_nhds hδ)] with n hn
  have hsmall (z : ℝ) (hzK : z ∈ K n) : |A z - A x| ≤ ε / 2 := by
    have hdist : dist z x < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hzK.2)]
      linarith [hzK.1]
    simpa only [Real.dist_eq] using (hδA hdist).le
  have hiA : IntegrableOn (fun z => g n z * A z) (K n) :=
    ((hg n).continuousOn.mul (hA.mono (hs n))).integrableOn_compact isCompact_Icc
  have hiB : IntegrableOn (fun z => g n z * A x) (K n) := (hi n).mul_const _
  have hb : |∫ z in K n, (g n z * A z - g n z * A x)| ≤ ε / 2 := by
    calc
      |∫ z in K n, (g n z * A z - g n z * A x)| ≤
          ∫ z in K n, |g n z * A z - g n z * A x| :=
        by simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict (K n))
            (fun z => g n z * A z - g n z * A x))
      _ ≤ ∫ z in K n, g n z * (ε / 2) := by
        apply setIntegral_mono_on (hiA.sub hiB).abs ((hi n).mul_const _) measurableSet_Icc
        intro z hzK
        change |g n z * A z - g n z * A x| ≤ g n z * (ε / 2)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hgn n z)]
        exact mul_le_mul_of_nonneg_left (hsmall z hzK) (hgn n z)
      _ = ε / 2 := by rw [integral_mul_const, hmass n, one_mul]
  change dist (∫ z in I, g n z * A z) (A x) < ε
  rw [Real.dist_eq, hrew, ← one_mul (A x), ← hmass n, ← integral_mul_const,
    ← integral_sub hiA hiB]
  exact hb.trans_lt (by linarith)

/-- The resolvent speed-primitive identity for all compact tests determines
the actual cumulative identity at each interior point. Here `A` is the
original resolvent's left cumulative and `ν` the full dual resolvent
measure from the second coordinate. The dual right tail keeps its atoms. -/
theorem cumulative_eq_of_speed_primitive_order_tests {E : Type*} [TopologicalSpace E]
    [LinearOrder E] [OrderTopology E] [MeasurableSpace E] [BorelSpace E]
    (ι : ℝ → E) (hι : Continuous ι) (hιm : StrictMono ι)
    {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I)
    (m A : ℝ → ℝ) (hm : ContinuousOn m I) (hm0 : ∀ z ∈ I, 0 < m z)
    (hA : ContinuousOn A I) (ν : Measure E) [IsFiniteMeasure ν]
    (hTest : ∀ f : ℝ → ℝ, ContinuousOn f I → HasCompactSupport f → tsupport f ⊆ I →
      (∫ z in I, m z * f z * A z) = ∫ w, speedCumulativeAlong ι I m f w ∂ν) :
    A x = ν.real (Ici (ι x)) := by
  obtain ⟨d,_,hd,hs,g,hg,hgn,hgK,hg1⟩ := exists_oneSided_bumps hI hx
  have he (n : ℕ) :
      (∫ z in I, g n z * A z) = ∫ w, (∫ z in I ∩ ι ⁻¹' Iic w, g n z) ∂ν := by
    let f : ℝ → ℝ := fun z => g n z / m z
    have hK : tsupport f ⊆ Icc (x - d n) x := by
      rw [← hgK n]
      apply closure_mono
      intro z hz hzero
      apply hz
      simp [f, hzero]
    have hfK : HasCompactSupport f :=
      isCompact_Icc.of_isClosed_subset isClosed_closure hK
    have hf : ContinuousOn f I := (hg n).continuousOn.div hm (fun z hz => (hm0 z hz).ne')
    have hcancel (z : ℝ) (hz : z ∈ I) : m z * f z = g n z := by
      dsimp [f]
      field_simp [(hm0 z hz).ne']
    refine (setIntegral_congr_fun hI.measurableSet (fun z hz => ?_)).trans
      ((hTest f hf hfK (hK.trans (hs n))).trans ?_)
    · rw [hcancel z hz]
    · apply integral_congr_ae
      exact Eventually.of_forall fun w => by
        unfold speedCumulativeAlong
        exact setIntegral_congr_fun (hI.measurableSet.inter (measurableSet_Iic.preimage hι.measurable)) (fun z hz => hcancel z hz.1)
  have h₁ := oneSided_average_tendsto hI hx hA hd hs hg hgn hgK hg1
  have h₂ := oneSided_cumulative_tendsto ι hι hιm hd hs hg hgn hgK hg1 ν
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n => (he n).symm))

/-- Real-state specialization of the compact-test to cumulative proof. -/
theorem cumulative_eq_of_speed_primitive_tests {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I)
    (m A : ℝ → ℝ) (hm : ContinuousOn m I) (hm0 : ∀ z ∈ I, 0 < m z)
    (hA : ContinuousOn A I) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hTest : ∀ f : ℝ → ℝ, ContinuousOn f I → HasCompactSupport f → tsupport f ⊆ I →
      (∫ z in I, m z * f z * A z) = ∫ w, speedCumulative I m f w ∂ν) :
    A x = ν.real (Ici x) :=
  cumulative_eq_of_speed_primitive_order_tests id continuous_id strictMono_id hI hx m A
    hm hm0 hA ν hTest

end InterlacingDiffusions
