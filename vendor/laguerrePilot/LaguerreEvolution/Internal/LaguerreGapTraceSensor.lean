module

public import LaguerreEvolution.Internal.LaguerreTraceGapExit
public import LaguerreEvolution.Internal.LaguerreNoiseRegularization
public import LaguerreEvolution.Internal.VectorL1Expectation
import Mathlib.Tactic

/-! Common compact trace/gap localization for actual Laguerre coefficients.
The existing literal sensor is reused; all comparisons below are coefficient
or stopped-path bounds, without a pathwise compatibility conclusion. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma laguerreTraceGapSensor_pos_iff (n : ℕ) (R η : ℝ) (z : Fin n → ℝ) :
    0 < laguerreTraceGapSensor n R η z ↔
      (∀ i j, i ≠ j → η < |z i - z j|) ∧ laguerreTrace n z < R := by
  simp only [laguerreTraceGapSensor, lt_min_iff, jacobiGapSensor_pos_iff, sub_pos]

lemma laguerreTraceGapSensor_eq_min_of_subsingleton (n : ℕ) [Subsingleton (Fin n)]
    (R η : ℝ) (z : Fin n → ℝ) :
    laguerreTraceGapSensor n R η z = min 1 (R - laguerreTrace n z) := by
  rw [laguerreTraceGapSensor, jacobiGapSensor_eq_one_of_subsingleton]

lemma laguerreTraceGapSensor_zero_particles (R η : ℝ) (z : Fin 0 → ℝ) :
    laguerreTraceGapSensor 0 R η z = min 1 R := by
  simp only [laguerreTraceGapSensor_eq_min_of_subsingleton, laguerreTrace,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero]

lemma laguerre_common_trace_gap_sensor_stronglyAdapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (n : ℕ) (R η : ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ (fun t ω => min (laguerreTraceGapSensor n R η (X t ω))
      (laguerreTraceGapSensor n R η (Y t ω))) := by
  intro t
  exact continuous_min.comp_stronglyMeasurable
    (((laguerreTraceGapSensor_continuous n R η).comp_stronglyMeasurable (hXa t)).prodMk
      ((laguerreTraceGapSensor_continuous n R η).comp_stronglyMeasurable (hYa t)))

lemma laguerre_common_trace_gap_sensor_continuous_paths
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (R η : ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => min (laguerreTraceGapSensor n R η (X t ω))
      (laguerreTraceGapSensor n R η (Y t ω))) := by
  filter_upwards [hXc, hYc] with ω hx hy
  exact ((laguerreTraceGapSensor_continuous n R η).comp hx).min
    ((laguerreTraceGapSensor_continuous n R η).comp hy)

lemma laguerre_common_trace_gap_domain_before_exit {Ω : Type*}
    (n : ℕ) (R η : ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (T s : ℝ≥0) (ω : Ω)
    (hs : s < boundedClosedExitTime (fun t ω => min (laguerreTraceGapSensor n R η (X t ω))
      (laguerreTraceGapSensor n R η (Y t ω))) T ω) :
    ((∀ i j, i ≠ j → η < |X s ω i - X s ω j|) ∧ laguerreTrace n (X s ω) < R) ∧
    ((∀ i j, i ≠ j → η < |Y s ω i - Y s ω j|) ∧ laguerreTrace n (Y s ω) < R) := by
  have hp := lt_min_iff.mp (boundedClosedExitTime_before
    (fun t ω => min (laguerreTraceGapSensor n R η (X t ω))
      (laguerreTraceGapSensor n R η (Y t ω))) T ω s hs)
  exact ⟨(laguerreTraceGapSensor_pos_iff n R η _).mp hp.1,
    (laguerreTraceGapSensor_pos_iff n R η _).mp hp.2⟩

lemma laguerre_common_trace_gap_exit_cap {Ω : Type*}
    (n : ℕ) (R η : ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (T : ℝ≥0) (ω : Ω) (hXc : Continuous (fun t => X t ω))
    (hYc : Continuous (fun t => Y t ω))
    (hX0 : (∀ i j, i ≠ j → η ≤ |X 0 ω i - X 0 ω j|) ∧ laguerreTrace n (X 0 ω) ≤ R)
    (hY0 : (∀ i j, i ≠ j → η ≤ |Y 0 ω i - Y 0 ω j|) ∧ laguerreTrace n (Y 0 ω) ≤ R)
    (s : ℝ≥0) (hs : s ≤ boundedClosedExitTime
      (fun t ω => min (laguerreTraceGapSensor n R η (X t ω))
        (laguerreTraceGapSensor n R η (Y t ω))) T ω) :
    ((∀ i j, i ≠ j → η ≤ |X s ω i - X s ω j|) ∧ laguerreTrace n (X s ω) ≤ R) ∧
    ((∀ i j, i ≠ j → η ≤ |Y s ω i - Y s ω j|) ∧ laguerreTrace n (Y s ω) ≤ R) := by
  have hinit : 0 ≤ min (laguerreTraceGapSensor n R η (X 0 ω))
      (laguerreTraceGapSensor n R η (Y 0 ω)) :=
    le_min ((laguerreTraceGapSensor_nonneg_iff n R η _).mpr hX0)
      ((laguerreTraceGapSensor_nonneg_iff n R η _).mpr hY0)
  have hh := boundedClosedExitTime_nonneg_through
    (fun t ω => min (laguerreTraceGapSensor n R η (X t ω))
      (laguerreTraceGapSensor n R η (Y t ω))) T ω
    (((laguerreTraceGapSensor_continuous n R η).comp hXc).min
      ((laguerreTraceGapSensor_continuous n R η).comp hYc)) hinit s hs
  exact ⟨(laguerreTraceGapSensor_nonneg_iff n R η _).mp (le_min_iff.mp hh).1,
    (laguerreTraceGapSensor_nonneg_iff n R η _).mp (le_min_iff.mp hh).2⟩

lemma laguerre_drift_regularization_eq_source_of_trace_gap
    (n : ℕ) (d θ R S δ η : ℝ) (hδ : 0 < δ) (hRS : R ≤ S) (hδη : δ ≤ η)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (htrace : laguerreTrace n z ≤ R)
    (hgap : ∀ i j, i ≠ j → η ≤ |z i - z j|) :
    laguerreDriftRegularization n d θ S δ z = laguerreItoDrift n d θ z := by
  exact laguerreDriftRegularization_eq_source n d θ S δ hδ z
    (fun i => ⟨hz i, (laguerreTrace_coordinate_le n z hz i).trans (htrace.trans hRS)⟩)
    (fun i j hij => hδη.trans (hgap i j hij))

lemma laguerre_noise_regularization_zero_eq_source_of_trace
    (n : ℕ) (R S : ℝ) (hRS : R ≤ S) (z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) (htrace : laguerreTrace n z ≤ R) (i : Fin n) :
    laguerreNoiseRegularization S 0 (z i) = laguerreItoDiffusion (z i) := by
  rw [laguerreNoiseRegularization_zero_scale, laguerreClip_eq_self S (z i)
    ⟨hz i, (laguerreTrace_coordinate_le n z hz i).trans (htrace.trans hRS)⟩]

lemma laguerre_drift_cutoffs_eq_of_trace_gap
    (n : ℕ) (d θ R S δ ε η : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hRS : R ≤ S) (hδη : δ ≤ η) (hεη : ε ≤ η)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (htrace : laguerreTrace n z ≤ R)
    (hgap : ∀ i j, i ≠ j → η ≤ |z i - z j|) :
    laguerreDriftRegularization n d θ R δ z = laguerreDriftRegularization n d θ S ε z := by
  rw [laguerre_drift_regularization_eq_source_of_trace_gap n d θ R R δ η hδ le_rfl hδη z hz htrace hgap,
    laguerre_drift_regularization_eq_source_of_trace_gap n d θ R S ε η hε hRS hεη z hz htrace hgap]

lemma laguerre_cutoff_drift_difference_on_trace_gap_domain
    (n : ℕ) (d θ R S δ ε η : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hε : 0 < ε)
    (hRS : R ≤ S) (hδη : δ ≤ η) (hεη : ε ≤ η)
    (x y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) (htrace : laguerreTrace n y ≤ R)
    (hgap : ∀ i j, i ≠ j → η ≤ |y i - y j|) (i : Fin n) :
    |laguerreDriftRegularization n d θ R δ x i - laguerreDriftRegularization n d θ S ε y i| ≤
      (2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4)) * (∑ j, |x j - y j|) := by
  rw [← laguerre_drift_cutoffs_eq_of_trace_gap n d θ R S δ ε η hδ hε hRS hδη hεη y hy htrace hgap]
  have h := (laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).dist_le_mul x y
  rw [Real.coe_toNNReal _ (by positivity)] at h
  have hi := (dist_le_pi_dist (laguerreDriftRegularization n d θ R δ x)
    (laguerreDriftRegularization n d θ R δ y) i).trans h
  rw [Real.dist_eq] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (finite_pi_dist_le_l1 n x y) (by positivity))

lemma laguerre_source_drift_difference_on_trace_gap_domain
    (n : ℕ) (d θ R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxtrace : laguerreTrace n x ≤ R) (hytrace : laguerreTrace n y ≤ R)
    (hxgap : ∀ i j, i ≠ j → η ≤ |x i - x j|)
    (hygap : ∀ i j, i ≠ j → η ≤ |y i - y j|) (i : Fin n) :
    |laguerreItoDrift n d θ x i - laguerreItoDrift n d θ y i| ≤
      (2 * |θ| * n * (6 * R / (η / 2) ^ 2 + 8 * R ^ 3 / (η / 2) ^ 4)) * (∑ j, |x j - y j|) := by
  rw [← laguerre_drift_regularization_eq_source_of_trace_gap n d θ R R (η/2) η
    (by positivity) le_rfl (by linarith) x hx hxtrace hxgap,
    ← laguerre_drift_regularization_eq_source_of_trace_gap n d θ R R (η/2) η
    (by positivity) le_rfl (by linarith) y hy hytrace hygap]
  exact laguerre_cutoff_drift_difference_on_trace_gap_domain n d θ R R (η/2) (η/2) η hR
    (by positivity) (by positivity) le_rfl (by linarith) (by linarith) x y hy hytrace hygap i

lemma laguerre_clipped_source_diffusion_sub_sq_le_on_trace_domain
    (n : ℕ) (R S : ℝ) (hRS : R ≤ S) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxtrace : laguerreTrace n x ≤ R) (hytrace : laguerreTrace n y ≤ R) (i : Fin n) :
    (laguerreItoDiffusion (laguerreClip R (x i)) - laguerreItoDiffusion (laguerreClip S (y i))) ^ 2 ≤
      4 * |x i - y i| := by
  rw [laguerreClip_eq_self R (x i) ⟨hx i, (laguerreTrace_coordinate_le n x hx i).trans hxtrace⟩,
    laguerreClip_eq_self S (y i) ⟨hy i, (laguerreTrace_coordinate_le n y hy i).trans (hytrace.trans hRS)⟩]
  exact laguerreItoDiffusion_sub_sq_le _ _ (hx i) (hy i)

lemma laguerre_noise_zero_scales_sub_sq_le_on_trace_domain
    (n : ℕ) (R S : ℝ) (hRS : R ≤ S) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxtrace : laguerreTrace n x ≤ R) (hytrace : laguerreTrace n y ≤ R) (i : Fin n) :
    (laguerreNoiseRegularization R 0 (x i) - laguerreNoiseRegularization S 0 (y i)) ^ 2 ≤
      4 * |x i - y i| := by
  rw [laguerreNoiseRegularization_zero_scale, laguerreNoiseRegularization_zero_scale]
  exact laguerre_clipped_source_diffusion_sub_sq_le_on_trace_domain n R S hRS x y hx hy hxtrace hytrace i

lemma laguerre_two_cutoff_drift_difference_on_trace_gap_domain
    (n : ℕ) (d θ R R₁ R₂ δ₁ δ₂ η : ℝ) (hR : 0 ≤ R) (hη : 0 < η)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hRR₁ : R ≤ R₁) (hRR₂ : R ≤ R₂)
    (hδ₁η : δ₁ ≤ η) (hδ₂η : δ₂ ≤ η)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxtrace : laguerreTrace n x ≤ R) (hytrace : laguerreTrace n y ≤ R)
    (hxgap : ∀ i j, i ≠ j → η ≤ |x i - x j|)
    (hygap : ∀ i j, i ≠ j → η ≤ |y i - y j|) (i : Fin n) :
    |laguerreDriftRegularization n d θ R₁ δ₁ x i - laguerreDriftRegularization n d θ R₂ δ₂ y i| ≤
      (2 * |θ| * n * (6 * R / (η / 2) ^ 2 + 8 * R ^ 3 / (η / 2) ^ 4)) * (∑ j, |x j - y j|) := by
  rw [laguerre_drift_regularization_eq_source_of_trace_gap n d θ R R₁ δ₁ η hδ₁ hRR₁ hδ₁η x hx hxtrace hxgap,
    laguerre_drift_regularization_eq_source_of_trace_gap n d θ R R₂ δ₂ η hδ₂ hRR₂ hδ₂η y hy hytrace hygap]
  exact laguerre_source_drift_difference_on_trace_gap_domain n d θ R η hR hη x y hx hy
    hxtrace hytrace hxgap hygap i

lemma laguerre_cutoff_drift_difference_before_common_trace_gap_exit
    {Ω : Type*} (n : ℕ) (d θ R S δ ε η : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hε : 0 < ε)
    (hRS : R ≤ S) (hδη : δ ≤ η) (hεη : ε ≤ η)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (T s : ℝ≥0) (ω : Ω)
    (hY : ∀ i, 0 ≤ Y s ω i)
    (hs : s < boundedClosedExitTime (fun t ω => min (laguerreTraceGapSensor n R η (X t ω))
      (laguerreTraceGapSensor n R η (Y t ω))) T ω) (i : Fin n) :
    |laguerreDriftRegularization n d θ R δ (X s ω) i - laguerreDriftRegularization n d θ S ε (Y s ω) i| ≤
      (2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4)) * (∑ j, |X s ω j - Y s ω j|) := by
  have hdom := (laguerre_common_trace_gap_domain_before_exit n R η X Y T s ω hs).2
  exact laguerre_cutoff_drift_difference_on_trace_gap_domain n d θ R S δ ε η hR hδ hε
    hRS hδη hεη (X s ω) (Y s ω) hY hdom.2.le (fun j k hjk => (hdom.1 j k hjk).le) i

lemma laguerre_clipped_source_diffusion_sub_sq_le_before_common_trace_gap_exit
    {Ω : Type*} (n : ℕ) (R S η : ℝ) (hRS : R ≤ S)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (T s : ℝ≥0) (ω : Ω)
    (hX : ∀ i, 0 ≤ X s ω i) (hY : ∀ i, 0 ≤ Y s ω i)
    (hs : s < boundedClosedExitTime (fun t ω => min (laguerreTraceGapSensor n R η (X t ω))
      (laguerreTraceGapSensor n R η (Y t ω))) T ω) (i : Fin n) :
    (laguerreItoDiffusion (laguerreClip R (X s ω i)) -
      laguerreItoDiffusion (laguerreClip S (Y s ω i))) ^ 2 ≤ 4 * |X s ω i - Y s ω i| := by
  have hdom := laguerre_common_trace_gap_domain_before_exit n R η X Y T s ω hs
  exact laguerre_clipped_source_diffusion_sub_sq_le_on_trace_domain n R S hRS
    (X s ω) (Y s ω) hX hY hdom.1.2.le hdom.2.2.le i

lemma laguerre_cutoff_prefix_drift_abs_integral_bound
    {Ω : Type*} (n : ℕ) (d θ R S δ ε η : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hε : 0 < ε)
    (hRS : R ≤ S) (hδη : δ ≤ η) (hεη : ε ≤ η)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (T t : ℝ≥0) (ω : Ω)
    (hXc : Continuous (fun s => X s ω)) (hYc : Continuous (fun s => Y s ω))
    (hY : ∀ s i, 0 ≤ Y s ω i) (i : Fin n) :
    let ρ := boundedClosedExitTime (fun s ω => min (laguerreTraceGapSensor n R η (X s ω))
      (laguerreTraceGapSensor n R η (Y s ω))) T ω
    (∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ),
      |laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i -
        laguerreDriftRegularization n d θ S ε (Y r.toNNReal ω) i|) ≤
      (2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4)) *
        (∫ r in Ioc (0 : ℝ) (t : ℝ), ∑ j,
          |X (min r.toNNReal ρ) ω j - Y (min r.toNNReal ρ) ω j|) := by
  dsimp only
  let ρ := boundedClosedExitTime (fun s ω => min (laguerreTraceGapSensor n R η (X s ω))
    (laguerreTraceGapSensor n R η (Y s ω))) T ω
  let L := 2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let U := fun s => ∑ j, |X (min s ρ) ω j - Y (min s ρ) ω j|
  have hUc : Continuous U := by
    apply continuous_finsetSum
    intro j _
    exact ((((continuous_apply j).comp hXc).comp (continuous_id.min continuous_const)).sub
      (((continuous_apply j).comp hYc).comp (continuous_id.min continuous_const))).abs
  have hUi (Q : ℝ≥0) : IntegrableOn (fun r : ℝ => U r.toNNReal) (Ioc (0 : ℝ) (Q : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Q.coe_nonneg).mp
      ((hUc.comp continuous_real_toNNReal).intervalIntegrable 0 Q)
  have hbcont : Continuous (fun z => laguerreDriftRegularization n d θ R δ z i) :=
    (continuous_apply i).comp (laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).continuous
  have hccont : Continuous (fun z => laguerreDriftRegularization n d θ S ε z i) :=
    (continuous_apply i).comp (laguerreDriftRegularization_lipschitz n d θ S ε (hR.trans hRS) hε).continuous
  have hAc : Continuous (fun r : ℝ => |laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i -
      laguerreDriftRegularization n d θ S ε (Y r.toNNReal ω) i|) :=
    (((hbcont.comp hXc).sub (hccont.comp hYc)).abs).comp continuous_real_toNNReal
  have hAi (Q : ℝ≥0) := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) Q.coe_nonneg).mp
    (hAc.intervalIntegrable 0 Q)
  change (∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ),
      |laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i -
        laguerreDriftRegularization n d θ S ε (Y r.toNNReal ω) i|) ≤
      L * (∫ r in Ioc (0 : ℝ) (t : ℝ), U r.toNNReal)
  calc
    _ ≤ ∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ), L * U r.toNNReal := by
      apply integral_mono_ae (hAi (min t ρ)) ((hUi (min t ρ)).const_mul L)
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (ρ : ℝ))] with r hr hne
      have hrNN : r.toNNReal ≤ min t ρ := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hrρ : r.toNNReal < ρ := by
        apply lt_of_le_of_ne (hrNN.trans (min_le_right _ _))
        intro he
        apply hne
        exact (Real.coe_toNNReal r hr.1.le).symm.trans (congrArg (fun q : ℝ≥0 => (q : ℝ)) he)
      have h := laguerre_cutoff_drift_difference_before_common_trace_gap_exit n d θ R S δ ε η
        hR hδ hε hRS hδη hεη X Y T r.toNNReal ω (hY _) hrρ i
      simpa only [L, U, min_eq_left hrρ.le] using h
    _ = L * (∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ), U r.toNNReal) := integral_const_mul _ _
    _ ≤ L * (∫ r in Ioc (0 : ℝ) (t : ℝ), U r.toNNReal) := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply setIntegral_mono_set (hUi t)
      · exact Eventually.of_forall fun r => Finset.sum_nonneg fun _ _ => abs_nonneg _
      · exact Eventually.of_forall fun r hr => ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr (min_le_left t ρ))⟩

end LaguerreGeneral.Internal
