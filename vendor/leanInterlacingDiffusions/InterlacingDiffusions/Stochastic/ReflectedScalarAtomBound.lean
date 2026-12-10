module

public import InterlacingDiffusions.Stochastic.ScalarBrownianAtomBound
public import InterlacingDiffusions.Stochastic.CompactScalarOneWallData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorBrownianOscillation
public import MatrixBougerol.ExtendedBrownianReversal

/-! Small terminal increments exclude atoms of a scalar reflected diffusion
after normalization to unit noise. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

/-- A small-increment window need only hold on a fixed terminal portion of
the observation interval. Rewrite it on a deterministic shifted basis and
reuse the scalar Gaussian bound. -/
theorem brownian_event_null_of_increment_bound_on_suffix
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ℱ : Filtration ℝ≥0 m}
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {A : Set Ω} {a t : ℝ≥0} (hat : a < t) {U : ℝ≥0 → Ω → ℝ}
    (hU : ∀ s, Measurable[ℱ s] (U s)) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s : ℝ≥0, a ≤ s → s < t → ∀ᵐ ω ∂P, ω ∈ A →
      |(B t ω - B s ω) - U s ω| ≤ K * ((t : ℝ) - (s : ℝ))) :
    P A = 0 := by
  let T := t - a
  have hT : 0 < T := tsub_pos_of_lt hat
  have hsum : a + T = t := add_tsub_cancel_of_le hat.le
  let D : ℝ≥0 → Ω → ℝ := fun s ω => B (a + s) ω - B a ω
  let ℱ' : Filtration ℝ≥0 m :=
    ⟨fun s => ℱ (a + s), fun _ _ h => ℱ.mono (add_le_add_right h a), fun s => ℱ.le (a + s)⟩
  have hDa : StronglyAdapted ℱ' D := fun s =>
    (hBa (a + s)).sub ((hBa a).mono (ℱ.mono (by simp)))
  have hDind (s u : ℝ≥0) (hsu : s ≤ u) :
      Indep (MeasurableSpace.comap (fun ω => D u ω - D s ω) inferInstance) (ℱ' s) P := by
    simpa only [D, sub_sub_sub_cancel_right, ℱ', Filtration.seq] using
      hind (a + s) (a + u) (add_le_add_right hsu a)
  apply brownian_event_null_of_increment_bound (hB.shift a) hDa hDind hT
    (U := fun s => U (a + s)) (fun s => hU (a + s)) hK
  intro s hs
  have hst : a + s < t := hsum ▸ add_lt_add_right hs a
  have hlen : (t : ℝ) - ((a + s : ℝ≥0) : ℝ) = (T : ℝ) - (s : ℝ) := by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) hsum
    push_cast at h ⊢
    linarith
  simpa only [D, sub_sub_sub_cancel_right, hsum, hlen] using
    hbound (a + s) (by simp) hst

/-- Reversed increments at a positive terminal time oscillate above and
below any fixed linear drift bound. -/
theorem brownian_terminal_oscillates_against_drift
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t : ℝ≥0) (K : ℝ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ε ≤ t →
      (∃ d : ℝ≥0, 0 < d ∧ d < ε ∧ K * (d : ℝ) < B t ω - B (t - d) ω) ∧
      (∃ d : ℝ≥0, 0 < d ∧ d < ε ∧ B t ω - B (t - d) ω < -(K * (d : ℝ))) := by
  open MatrixBougerol.ExtendedBrownianReversal in
  have hr := brownian_origin_oscillates_against_drift (extendedReversal_isBrownianReal hB t) K
  filter_upwards [hr] with ω hω ε he ht
  obtain ⟨⟨d₁, hd₁, hd₁ε, h₁⟩, ⟨d₂, hd₂, hd₂ε, h₂⟩⟩ := hω ε he
  rw [MatrixBougerol.ExtendedBrownianReversal.extendedReversal_of_le _ (hd₁ε.le.trans ht)] at h₁
  rw [MatrixBougerol.ExtendedBrownianReversal.extendedReversal_of_le _ (hd₂ε.le.trans ht)] at h₂
  exact ⟨⟨d₂, hd₂, hd₂ε, by linarith⟩, ⟨d₁, hd₁, hd₁ε, by linarith⟩⟩

private theorem regulator_constant_on_avoiding_interval
    (k : StieltjesFunction ℝ≥0) (X : ℝ≥0 → ℝ) (wall : ℝ) {s t τ : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ τ)
    (hContact : ∀ᵐ r ∂k.measure.restrict (Iic τ), X r = wall)
    (hAway : ∀ r ∈ Ioc s t, X r ≠ wall) :
    k t = k s := by
  have hSub : Ioc s t ⊆ Iic τ := fun r hr => hr.2.trans ht
  have hNull : (k.measure.restrict (Iic τ)) (Ioc s t) = 0 :=
    measure_mono_null (fun _ hr => hAway _ hr) (ae_iff.mp hContact)
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hSub] at hNull
  exact (Reflection.stieltjes_eq_of_measure_Ioc_zero k hst hNull).symm

private def terminalAnchor (t : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  t - t * (1 / 2 : ℝ≥0) ^ n

private theorem terminalAnchor_lt {t : ℝ≥0} (ht : 0 < t) (n : ℕ) :
    terminalAnchor t n < t := by
  have h : 0 < t * (1 / 2 : ℝ≥0) ^ n := mul_pos ht (pow_pos (by norm_num) _)
  exact tsub_lt_self ht h

private theorem terminalAnchor_tendsto (t : ℝ≥0) :
    Tendsto (terminalAnchor t) atTop (𝓝 t) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have h₁ : Tendsto (fun n : ℕ => t * (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul t
  have hc : Continuous (fun r : ℝ≥0 => t - r) := by fun_prop
  change Tendsto (fun n : ℕ => t - t * (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 t)
  have h₂ := (hc.tendsto 0).comp h₁
  change Tendsto (fun n : ℕ => t - t * (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (t - 0)) at h₂
  rwa [tsub_zero] at h₂

private theorem terminal_interval_mem {X : ℝ≥0 → ℝ} (hX : Continuous X)
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ≥0} (ht : 0 < t) (hXt : X t ∈ U) :
    ∃ n, ∀ s ∈ Icc (terminalAnchor t n) t, X s ∈ U := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hX.continuousAt.preimage_mem_nhds (hU.mem_nhds hXt))
  obtain ⟨n, hn⟩ := ((terminalAnchor_tendsto t).eventually (Metric.ball_mem_nhds t hε)).exists
  refine ⟨n, fun s hs => hBall ?_⟩
  have har := (terminalAnchor_lt ht n).le
  have hdist : dist s t ≤ dist (terminalAnchor t n) t := by
    change |(s : ℝ) - (t : ℝ)| ≤ |(terminalAnchor t n : ℝ) - (t : ℝ)|
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hs.2)),
      abs_of_nonpos (sub_nonpos.mpr (show (terminalAnchor t n : ℝ) ≤ (t : ℝ) from har))]
    exact neg_le_neg (sub_le_sub_right (show (terminalAnchor t n : ℝ) ≤ (s : ℝ) from hs.1) _)
  exact Metric.mem_ball.mpr (hdist.trans_lt (Metric.mem_ball.mp hn))

section FixedWalls

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 m}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {τ : Ω → ℝ≥0}
  (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b
    (compactScalarOneWall true l u) (compactScalarOneWall false l u) τ)

/-- The unit-noise increment in a smooth coordinate, after removing the
two actual scaled pushes, is within the indicated bounded-rate drift. -/
def ReflectedPrefixEquation.UnitNoiseIncrementBound (f : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → t ≤ τ ω →
    |f (S.path t ω) - f (S.path s ω) - (B t ω - B s ω) -
      deriv f l * (S.lowerPush ω t - S.lowerPush ω s) +
      deriv f u * (S.upperPush ω t - S.upperPush ω s)| ≤ K * ((t : ℝ) - (s : ℝ))

/-- No interior point can carry a fixed-time atom on the actual reflected
prefix. Both actual push increments vanish on a short terminal interval. -/
theorem ReflectedPrefixEquation.fixedTime_interior_null_of_unitNoise
    (hB : IsBrownianReal B P) (f : ℝ → ℝ) (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K)
    (hrep : S.UnitNoiseIncrementBound f K) {t : ℝ≥0} (ht : 0 < t) {y : ℝ}
    (hy : y ∈ Ioo l u) : P {ω | t ≤ τ ω ∧ S.path t ω = y} = 0 := by
  let A (n : ℕ) : Set Ω := {ω | t ≤ τ ω ∧ S.path t ω = y ∧
    ∀ s ∈ Icc (terminalAnchor t n) t, S.path s ω ∈ Ioo l u}
  have hEn (n : ℕ) : P (A n) = 0 := by
    let U : ℝ≥0 → Ω → ℝ := fun s ω => f y - f (S.path s ω)
    have hU (s) : Measurable[ℱ s] (U s) := measurable_const.sub (hf.comp (S.adapted s).measurable)
    apply brownian_event_null_of_increment_bound_on_suffix hB hBa hind
      (terminalAnchor_lt ht n) hU hK
    intro s hs hst
    filter_upwards [hrep, S.lower_contact, S.upper_contact] with ω hr hL hU hA
    have h := hr s t hst.le hA.1
    have hSL : S.lowerPush ω t = S.lowerPush ω s :=
      regulator_constant_on_avoiding_interval _ (S.path · ω) l hst.le hA.1 hL
        (fun r hr => ne_of_gt (hA.2.2 r ⟨hs.trans hr.1.le, hr.2⟩).1)
    have hSU : S.upperPush ω t = S.upperPush ω s :=
      regulator_constant_on_avoiding_interval _ (S.path · ω) u hst.le hA.1 hU
        (fun r hr => ne_of_lt (hA.2.2 r ⟨hs.trans hr.1.le, hr.2⟩).2)
    rw [hA.2.1, hSL, hSU, sub_self, sub_self, mul_zero, mul_zero, sub_zero, add_zero] at h
    exact by simpa only [U, abs_sub_comm] using h
  have hSub : {ω | t ≤ τ ω ∧ S.path t ω = y} ≤ᵐ[P] ⋃ n, A n := by
    filter_upwards [S.continuous_path] with ω hc hA
    have hy' : S.path t ω = y := hA.2
    obtain ⟨n, hn⟩ := terminal_interval_mem hc isOpen_Ioo ht (hy' ▸ hy)
    exact mem_iUnion.mpr ⟨n, hA.1, hy', hn⟩
  exact measure_mono_null_ae hSub (measure_iUnion_null hEn)

private theorem terminalAnchor_sub_membership {t : ℝ≥0} (ht : 0 < t) (n : ℕ)
    {d : ℝ≥0} (hd : d < t - terminalAnchor t n) :
    t - d ∈ Icc (terminalAnchor t n) t ∧
      (t : ℝ) - ((t - d : ℝ≥0) : ℝ) = (d : ℝ) := by
  have ha : terminalAnchor t n ≤ t := (terminalAnchor_lt ht n).le
  have hd' : d ≤ t := hd.le.trans tsub_le_self
  refine ⟨⟨?_, tsub_le_self⟩, ?_⟩
  · simpa only [tsub_tsub_cancel_of_le ha] using tsub_le_tsub_left hd.le t
  · rw [NNReal.coe_sub hd']
    ring

/-- Positive terminal Brownian oscillation excludes an atom
at the lower wall of the actual reflected prefix. -/
theorem ReflectedPrefixEquation.fixedTime_lower_null_of_unitNoise
    (hB : IsBrownianReal B P) (f : ℝ → ℝ) (hf : MonotoneOn f (Icc l u))
    (hfl : 0 ≤ deriv f l) {K : ℝ} (hrep : S.UnitNoiseIncrementBound f K)
    (hlu : l < u) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | t ≤ τ ω ∧ S.path t ω = l} = 0 := by
  have hNull : ∀ᵐ ω ∂P, ¬(t ≤ τ ω ∧ S.path t ω = l) := by
    filter_upwards [hrep, S.continuous_path, S.lower_bound, S.upper_bound, S.upper_contact,
      brownian_terminal_oscillates_against_drift hB t K] with ω hR hc hL hU hu hOsc hA
    have htl : S.path t ω ∈ Iio u := by rw [hA.2]; exact hlu
    obtain ⟨n, hn⟩ := terminal_interval_mem hc isOpen_Iio ht htl
    obtain ⟨⟨d, _, hd, hD⟩, _⟩ :=
      hOsc (t - terminalAnchor t n) (tsub_pos_of_lt (terminalAnchor_lt ht n)) tsub_le_self
    let s := t - d
    obtain ⟨hs, hlen⟩ := terminalAnchor_sub_membership ht n hd
    have hst : s ≤ t := hs.2
    have hOff : S.upperPush ω t = S.upperPush ω s :=
      regulator_constant_on_avoiding_interval _ (S.path · ω) u hst hA.1 hu
        (fun r hr => ne_of_lt (hn r ⟨hs.1.trans hr.1.le, hr.2⟩))
    have hF : f (S.path t ω) ≤ f (S.path s ω) := by
      have hS := hst.trans hA.1
      apply hf ⟨hL t hA.1, hU t hA.1⟩ ⟨hL s hS, hU s hS⟩
      rw [hA.2]
      exact hL s hS
    have hPush : 0 ≤ deriv f l * (S.lowerPush ω t - S.lowerPush ω s) :=
      mul_nonneg hfl (sub_nonneg.mpr ((S.lowerPush ω).mono hst))
    have hI := (abs_le.mp (hR s t hst hA.1)).1
    rw [hOff, sub_self, mul_zero, add_zero] at hI
    change (t : ℝ) - (s : ℝ) = (d : ℝ) at hlen
    rw [hlen] at hI
    change K * (d : ℝ) < B t ω - B s ω at hD
    linarith only [hI, hD, hF, hPush]
  simpa only [ae_iff, not_not] using hNull

/-- Negative terminal Brownian oscillation excludes an atom
at the upper wall of the actual reflected prefix. -/
theorem ReflectedPrefixEquation.fixedTime_upper_null_of_unitNoise
    (hB : IsBrownianReal B P) (f : ℝ → ℝ) (hf : MonotoneOn f (Icc l u))
    (hfu : 0 ≤ deriv f u) {K : ℝ} (hrep : S.UnitNoiseIncrementBound f K)
    (hlu : l < u) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | t ≤ τ ω ∧ S.path t ω = u} = 0 := by
  have hNull : ∀ᵐ ω ∂P, ¬(t ≤ τ ω ∧ S.path t ω = u) := by
    filter_upwards [hrep, S.continuous_path, S.lower_bound, S.upper_bound, S.lower_contact,
      brownian_terminal_oscillates_against_drift hB t K] with ω hR hc hL hU hl hOsc hA
    have htu : S.path t ω ∈ Ioi l := by rw [hA.2]; exact hlu
    obtain ⟨n, hn⟩ := terminal_interval_mem hc isOpen_Ioi ht htu
    obtain ⟨_, ⟨d, _, hd, hD⟩⟩ :=
      hOsc (t - terminalAnchor t n) (tsub_pos_of_lt (terminalAnchor_lt ht n)) tsub_le_self
    let s := t - d
    obtain ⟨hs, hlen⟩ := terminalAnchor_sub_membership ht n hd
    have hst : s ≤ t := hs.2
    have hOff : S.lowerPush ω t = S.lowerPush ω s :=
      regulator_constant_on_avoiding_interval _ (S.path · ω) l hst hA.1 hl
        (fun r hr => ne_of_gt (hn r ⟨hs.1.trans hr.1.le, hr.2⟩))
    have hF : f (S.path s ω) ≤ f (S.path t ω) := by
      have hS := hst.trans hA.1
      apply hf ⟨hL s hS, hU s hS⟩ ⟨hL t hA.1, hU t hA.1⟩
      rw [hA.2]
      exact hU s hS
    have hPush : 0 ≤ deriv f u * (S.upperPush ω t - S.upperPush ω s) :=
      mul_nonneg hfu (sub_nonneg.mpr ((S.upperPush ω).mono hst))
    have hI := (abs_le.mp (hR s t hst hA.1)).2
    rw [hOff, sub_self, mul_zero, sub_zero] at hI
    change (t : ℝ) - (s : ℝ) = (d : ℝ) at hlen
    rw [hlen] at hI
    change B t ω - B s ω < -(K * (d : ℝ)) at hD
    linarith only [hI, hD, hF, hPush]
  simpa only [ae_iff, not_not] using hNull

end FixedWalls

end InterlacingDiffusions.Stochastic
