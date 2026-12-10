module

public import InterlacingDiffusions.Stochastic.FiniteBrownianDriftTilt
public import Mathlib.MeasureTheory.Measure.Regular
public import LaguerreEvolution.Internal.DriftPrimitiveMesh
import Mathlib.Tactic

/-! Absolute continuity of Brownian terminal observations with bounded continuous
adapted drift by finite-grid likelihood bounds and the actual time-integral limit. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.DriftTilt

open Filter
open scoped Topology

/-- An almost-sure limit of actual measurable observations inherits the
uniform upper bound on an open target event. -/
theorem measure_map_open_le_of_ae_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {X : Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (hX : Measurable X)
    (hT : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)))
    {O : Set ℝ} (hO : IsOpen O) {C : ℝ≥0∞}
    (hC : ∀ n, Measure.map (Y n) P O ≤ C) :
    Measure.map X P O ≤ C := by
  let g (n : ℕ) : Ω → ℝ≥0∞ := (Y n ⁻¹' O).indicator 1
  have hg (n : ℕ) : Measurable (g n) := measurable_const.indicator (hY n hO.measurableSet)
  have hMap (n : ℕ) : (∫⁻ ω, g n ω ∂P) = Measure.map (Y n) P O := by
    rw [Measure.map_apply (hY n) hO.measurableSet]
    exact lintegral_indicator_one (hY n hO.measurableSet)
  rw [Measure.map_apply hX hO.measurableSet, ← lintegral_indicator_one (hX hO.measurableSet)]
  calc
    _ ≤ ∫⁻ ω, liminf (fun n => g n ω) atTop ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hT] with ω hω
      by_cases hx : X ω ∈ O
      · have he := hω.eventually (hO.mem_nhds hx)
        have hgT : Tendsto (fun n => g n ω) atTop (𝓝 1) :=
          tendsto_const_nhds.congr' (he.mono fun n hn =>
            (indicator_of_mem (show ω ∈ Y n ⁻¹' O from hn) (1 : Ω → ℝ≥0∞)).symm)
        rw [hgT.liminf_eq,indicator_of_mem (show ω ∈ X ⁻¹' O from hx)]
        exact le_rfl
      · rw [indicator_of_notMem (show ω ∉ X ⁻¹' O from hx)]
        exact bot_le
    _ ≤ liminf (fun n => ∫⁻ ω, g n ω ∂P) atTop := lintegral_liminf_le hg
    _ ≤ C := liminf_le_of_frequently_le'
      (Eventually.of_forall fun n => (hMap n).trans_le (hC n)).frequently

/-- Uniform bounds of the form `M ν(O) + C/M` on open events imply absolute
continuity of the actual limiting law with respect to the reference law. -/
theorem measure_map_ac_of_uniform_event_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {X : Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (hX : Measurable X)
    (hT : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)))
    {ν : Measure ℝ} [Measure.OuterRegular ν] {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hBound : ∀ n (O : Set ℝ), IsOpen O → ∀ M : ℝ≥0∞, M ≠ 0 → M ≠ ⊤ →
      Measure.map (Y n) P O ≤ M * ν O + M⁻¹ * C) :
    Measure.map X P ≪ ν := by
  intro A hA
  let μ := Measure.map X P
  have hM (M : ℝ≥0∞) (hM0 : M ≠ 0) (hMtop : M ≠ ⊤) : μ A ≤ M⁻¹ * C := by
    have hc : Continuous (fun δ : ℝ≥0∞ => M * δ + M⁻¹ * C) :=
      (ENNReal.continuous_const_mul hMtop).add continuous_const
    have hl : Tendsto (fun δ : ℝ≥0∞ => M * δ + M⁻¹ * C)
        (𝓝[>] (0 : ℝ≥0∞)) (𝓝 (M⁻¹*C)) := by
      simpa only [mul_zero,zero_add] using
        ((hc.continuousAt (x := (0 : ℝ≥0∞))).continuousWithinAt (s := Ioi (0 : ℝ≥0∞))).tendsto
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hlt : ν A < δ := hA ▸ hδ
    obtain ⟨O,hAO,hO,hνO⟩ := A.exists_isOpen_lt_of_lt (μ := ν) δ hlt
    exact (measure_mono hAO).trans
      ((measure_map_open_le_of_ae_tendsto hY hX hT hO
        (fun n => hBound n O hO M hM0 hMtop)).trans (by gcongr))
  have hc : Continuous (fun ε : ℝ≥0∞ => ε * C) := ENNReal.continuous_mul_const hC
  have hl : Tendsto (fun ε : ℝ≥0∞ => ε * C) (𝓝[>] (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa only [zero_mul] using
      ((hc.continuousAt (x := (0 : ℝ≥0∞))).continuousWithinAt (s := Ioi (0 : ℝ≥0∞))).tendsto
  apply le_antisymm (ge_of_tendsto hl ?_) bot_le
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0∞) < 1 by simp)] with ε hε
  simpa only [inv_inv] using hM ε⁻¹ (ENNReal.inv_ne_zero.mpr (hε.2.trans_le le_top).ne)
    (ENNReal.inv_ne_top.mpr hε.1.ne')

open LaguerreGeneral.Internal

private theorem finiteBrownianCorrectedSum_eq
    {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {s : ℕ → ℝ≥0} (hs : Monotone s)
    (β : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    finiteBrownianCorrectedSum B s β n ω = B (s n) ω - B (s 0) ω +
      ∑ i ∈ Finset.range n, β i ω * ((s (i+1) : ℝ)-(s i : ℝ)) := by
  induction n with
  | zero => simp [finiteBrownianCorrectedSum]
  | succ n ih =>
    have h : (s n : ℝ) ≤ (s (n+1) : ℝ) := hs (Nat.le_succ n)
    simp only [finiteBrownianCorrectedSum,ih,stepIncrement,stepVariance,coe_nndist,
      Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),Finset.sum_range_succ]
    ring

private theorem timeIntegralPrimitive_one (t : ℝ≥0) :
    timeIntegralPrimitive (fun _ => 1) t = (t : ℝ) := by
  rw [timeIntegralPrimitive, ← intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

/-- A Brownian observation plus the actual time integral of a bounded
continuous adapted drift has an absolutely continuous law at each positive
time. Finite Gaussian tilting and the actual Riemann limit suffice. -/
theorem brownian_endpoint_with_bounded_adapted_drift_ac
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ℱ : Filtration ℝ≥0 mΩ}
    (hBa : Adapted ℱ B)
    (hind : ∀ p q, p ≤ q → Indep
      (MeasurableSpace.comap (fun ω => B q ω - B p ω) inferInstance) (ℱ p) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : Adapted ℱ H)
    (hHc : ∀ ω, Continuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ t ω, |H t ω| ≤ K)
    {T : ℝ≥0} (hT : 0 < T) :
    Measurable (fun ω => B T ω - B 0 ω +
      ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω) ∧
    Measure.map (fun ω => B T ω - B 0 ω +
      ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω) P ≪ volume := by
  let s n := uniformItoTime T n
  let β n i := H (s n i)
  let Y n := finiteBrownianCorrectedSum B (s n) (β n) (n+1)
  let X ω := B T ω - B 0 ω + ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω
  have hs (n : ℕ) : StrictMono (s n) := by
    intro i j hij
    unfold s uniformItoTime
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT) (by positivity)
  have hβ (n i : ℕ) : Measurable[ℱ (s n i)] (β n i) := hH (s n i)
  have hY (n : ℕ) : Measurable (Y n) :=
    (finiteBrownianCorrectedSum_measurable hBa (hs n).monotone (hβ n) (n+1)).mono (ℱ.le _) le_rfl
  have ht (ω : Ω) : Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)) := by
    have hConv := timeIntegralPrimitive_weightedSum_tendsto (fun _ => (1 : ℝ))
      (fun _ _ => intervalIntegrable_const) (fun t => H t ω) (hHc ω) T
    have hEq (n : ℕ) : Y n ω = B T ω - B 0 ω + ∑ i ∈ Finset.range (n+1),
        H (uniformItoTime T n i) ω *
          ((uniformItoTime T n (i+1) : ℝ)-(uniformItoTime T n i : ℝ)) := by
      change finiteBrownianCorrectedSum B (s n) (β n) (n+1) ω = _
      rw [finiteBrownianCorrectedSum_eq B (hs n).monotone]
      simp only [s, β, uniformItoTime_zero, uniformItoTime_last]
    simp only [timeIntegralPrimitive_one,mul_one] at hConv
    simpa only [X,hEq] using tendsto_const_nhds.add hConv
  have hXM : Measurable X := by
    have hEq : (fun ω => limsup (fun n => Y n ω) atTop) = X :=
      funext fun ω => (ht ω).limsup_eq
    rw [← hEq]
    exact Measurable.limsup hY
  have hVar (n : ℕ) : finiteBrownianVariance (s n) (n+1) = T := by
    apply NNReal.eq
    rw [finiteBrownianVariance_coe (hs n).monotone]
    simp only [s,uniformItoTime_zero,uniformItoTime_last,NNReal.coe_zero,sub_zero]
  refine ⟨hXM, (show Measure.map X P ≪ gaussianReal 0 T from ?_).trans
    (gaussianReal_absolutelyContinuous 0 hT.ne')⟩
  apply measure_map_ac_of_uniform_event_bound hY hXM (Eventually.of_forall ht)
    ENNReal.ofReal_ne_top
  intro n O hO M hM0 hMtop
  have h := finiteBrownianCorrectedSum_event_bound hB hBa hind (hs n) (hβ n)
    hK (fun i ω => hBound (s n i) ω) (n+1) hO.measurableSet hM0 hMtop
  rwa [hVar n] at h

end InterlacingDiffusions.Stochastic.DriftTilt
