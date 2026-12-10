import ISDE.Probability.ContinuousMartingaleIntegralBracket
import ISDE.Probability.ContinuousMartingaleDyadicPrefix

/-! Normalize a stopped family of martingales by its positive diffusion
coefficients. The inverse-integrand step turns the diagonal bracket density
into the elapsed stopping clock. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [DecidableEq ι]

/-- The original stopped covariance for diagonal diffusion coefficients. -/
noncomputable def stoppedDiagonalCovariance (σ : ι → ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (i j : ι) (t : ℝ≥0) (w : Ω) : ℝ :=
  if i = j then ∫ r in (0 : ℝ)..(min t (τ w) : ℝ≥0), σ i r.toNNReal w * σ j r.toNNReal w else 0

/-- The diagonal elapsed-time covariance for normalized stopped noise. -/
noncomputable def stoppedIdentityCovariance (τ : Ω → ℝ≥0)
    (i j : ι) (t : ℝ≥0) (w : Ω) : ℝ :=
  if i = j then (min t (τ w) : ℝ≥0) else 0

/-- Capping the integration time amounts to restricting the integrand to
times at or below the cap. -/
theorem intervalIntegral_Iic_indicator (f : ℝ → ℝ) (t ρ : ℝ≥0) :
    (∫ r in (0 : ℝ)..(t : ℝ), (Iic (ρ : ℝ)).indicator f r) =
      ∫ r in (0 : ℝ)..(min t ρ : ℝ≥0), f r := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_of_le (min t ρ).coe_nonneg, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Ioc_inter_Iic, NNReal.coe_min]

/-- The stopped elapsed-time covariance is adapted for an actual stopping clock. -/
theorem stronglyAdapted_stoppedIdentityCovariance (ℱ : Filtration ℝ≥0 mΩ)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime ℱ (fun w => (τ w : WithTop ℝ≥0))) (i j : ι) :
    StronglyAdapted ℱ (stoppedIdentityCovariance τ i j) := by
  by_cases hij : i = j
  · have hId : StronglyAdapted ℱ (fun t (_ : Ω) => (t : ℝ)) := fun _ => stronglyMeasurable_const
    have h := hId.stoppedProcess (fun _ => NNReal.continuous_coe) hτ
    convert h using 1
    funext t w
    simp only [stoppedIdentityCovariance, hij, ite_true, stoppedProcess, ← WithTop.coe_min,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  · intro t
    rw [show stoppedIdentityCovariance τ i j t = fun _ : Ω => (0 : ℝ) from by
      funext w; simp [stoppedIdentityCovariance, hij]]
    exact stronglyMeasurable_const

private theorem monotone_stoppedDiagonalCovariance (σ : ι → ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (i : ι) (w : Ω) (hσ : Continuous (fun t => σ i t w)) :
    Monotone (fun t => stoppedDiagonalCovariance σ τ i i t w) := by
  intro s t hst
  simp only [stoppedDiagonalCovariance, ite_true]
  let f := fun r : ℝ => σ i r.toNNReal w * σ i r.toNNReal w
  have hf : Continuous f := (hσ.comp continuous_real_toNNReal).mul (hσ.comp continuous_real_toNNReal)
  have hab : ((min s (τ w) : ℝ≥0) : ℝ) ≤ ((min t (τ w) : ℝ≥0) : ℝ) := min_le_min_right _ hst
  have hy : 0 ≤ ∫ r in ((min s (τ w) : ℝ≥0) : ℝ)..((min t (τ w) : ℝ≥0) : ℝ), f r :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ => mul_self_nonneg _
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 ((min s (τ w) : ℝ≥0) : ℝ))
    (hf.intervalIntegrable (μ := volume) _ ((min t (τ w) : ℝ≥0) : ℝ))
  linarith only [hy,he]

/-- The reciprocal integrands give continuous stopped driving martingales
whose mixed compensations are exactly the elapsed clock on the diagonal.
The coefficient processes may be the continuous stopped versions of the
original diffusions. The left-end sums fix all deterministic-time values. -/
theorem exists_stoppedInverseMartingaleDrivers_with_constancy [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M σ : ι → ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun w => (τ w : WithTop ℝ≥0)))
    (C ε T : ℝ≥0) (hε : 0 < ε) (hτT : ∀ w, τ w ≤ T)
    (hM : ∀ i, Martingale (M i) ℱ P) (hM₂ : ∀ i t, MemLp (M i t) 2 P)
    (hMc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => M i t w))
    (hσ : ∀ i, StronglyAdapted ℱ (σ i))
    (hσc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => σ i t w))
    (hσb : ∀ i, ∀ᵐ w ∂P, ∀ t, (ε : ℝ) ≤ σ i t w ∧ ‖σ i t w‖ ≤ (C : ℝ))
    (hComp : ∀ i j,
      Martingale (fun t w => M i t w * M j t w - stoppedDiagonalCovariance σ τ i j t w) ℱ P) :
    ∃ B : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, Martingale (B i) ℱ P ∧ (∀ᵐ w ∂P, Continuous (fun t => B i t w)) ∧ B i 0 =ᵐ[P] 0 ∧
        ∀ t, MemLp (B i t) 2 P ∧ Tendsto (fun n => ∫ w,
          (martingaleDyadicIntegral (M i) (fun r w => (σ i r w)⁻¹) T n t w - B i t w)^2 ∂P) atTop (𝓝 0)) ∧
      (∀ i j, Martingale (fun t w => B i t w * B j t w - stoppedIdentityCovariance τ i j t w) ℱ P) ∧
      ∀ i, (∀ᵐ w ∂P, ∀ t, M i (min t (τ w)) w = M i t w) →
        ∀ᵐ w ∂P, ∀ t, B i (min t (τ w)) w = B i t w := by
  let H (i : ι) (t : ℝ≥0) (w : Ω) := (σ i t w)⁻¹
  have hεr : (0 : ℝ) < (ε : ℝ) := hε
  have hHm (i : ι) : StronglyAdapted ℱ (H i) := fun t =>
    ((hσ i t).measurable.inv).stronglyMeasurable
  have hHc (i : ι) : ∀ᵐ w ∂P, Continuous (fun t => H i t w) := by
    filter_upwards [hσc i,hσb i] with w hw hb
    exact hw.inv₀ fun t => (hεr.trans_le (hb t).1).ne'
  have hHb (i : ι) : ∀ᵐ w ∂P, ∀ t, ‖H i t w‖ ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by
    filter_upwards [hσb i] with w hw t
    have hpos := hεr.trans_le (hw t).1
    change ‖(σ i t w)⁻¹‖ ≤ ((ε⁻¹ : ℝ≥0) : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), NNReal.coe_inv]
    exact inv_anti₀ hεr (hw t).1
  have hAm (i : ι) : ∀ᵐ w ∂P, Monotone (fun t => stoppedDiagonalCovariance σ τ i i t w) :=
    (hσc i).mono fun w hw => monotone_stoppedDiagonalCovariance σ τ i w hw
  have hExists (i : ι) : ∃ (B : ℝ≥0 → Ω → ℝ) (K : ℕ → ℕ), (Martingale B ℱ P ∧
      (∀ᵐ w ∂P, Continuous (fun t => B t w)) ∧ B 0 =ᵐ[P] 0 ∧
      (∀ t, MemLp (B t) 2 P ∧ Tendsto (fun n => ∫ w,
        (martingaleDyadicIntegral (M i) (H i) T n t w - B t w)^2 ∂P) atTop (𝓝 0))) ∧
      ∀ᵐ w ∂P, ∀ S, TendstoUniformlyOn (fun k t => martingaleDyadicIntegral (M i) (H i) T (K k) t w)
        (fun t => B t w) atTop (Icc 0 S) := by
    obtain ⟨B, K, _, hm, hc, hz, hl⟩ := exists_martingaleDyadicIntegral_limit ℱ (M i)
      (stoppedDiagonalCovariance σ τ i i) (H i) (hM i) (hM₂ i) (hMc i) (hComp i i) (hAm i)
      (hHm i) (hHc i) ε⁻¹ T (hHb i)
    exact ⟨B,K,⟨hm,hc.mono (fun _ hw => hw.1),hz,hl⟩,hc.mono (fun _ hw => hw.2)⟩
  choose B K hB hU using hExists
  have hstop (i : ι) (hMstop : ∀ᵐ w ∂P, ∀ t, M i (min t (τ w)) w = M i t w) :
      ∀ᵐ w ∂P, ∀ t, B i (min t (τ w)) w = B i t w := by
    filter_upwards [hU i,hMstop] with w hw hs t
    have h₁ := (hw t).tendsto_at (show min t (τ w) ∈ Icc 0 t from ⟨bot_le,min_le_left _ _⟩)
    have h₂ := (hw t).tendsto_at (show t ∈ Icc 0 t from ⟨bot_le,le_rfl⟩)
    apply tendsto_nhds_unique h₁
    apply h₂.congr'
    exact Eventually.of_forall fun k =>
      (martingaleDyadicIntegral_eq_of_stopped_driver (M i) (H i) T (τ w) t (K i k) w hs).symm
  refine ⟨B,hB,?_,hstop⟩
  intro i j
  let a (r : ℝ) (w : Ω) := if i = j then (Iic (τ w : ℝ)).indicator
    (fun v => σ i v.toNNReal w * σ j v.toNNReal w) r else 0
  have hA : ∀ᵐ w ∂P, ∀ t, stoppedDiagonalCovariance σ τ i j t w =
      ∫ r in (0 : ℝ)..(t : ℝ≥0), a r w := by
    refine Eventually.of_forall fun w t => ?_
    by_cases hij : i = j
    · simpa only [a, stoppedDiagonalCovariance, hij, ite_true] using
        (intervalIntegral_Iic_indicator (fun v => σ i v.toNNReal w * σ j v.toNNReal w) t (τ w)).symm
    · simp [a, stoppedDiagonalCovariance, hij]
  have ha : ∀ᵐ w ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun r => a r w) volume 0 (t : ℝ) := by
    filter_upwards [hσc i,hσc j] with w hwi hwj t
    by_cases hij : i = j
    · have hc := (hwi.comp continuous_real_toNNReal).mul (hwj.comp continuous_real_toNNReal)
      have hh := hc.intervalIntegrable (μ := volume) 0 (t : ℝ)
      simpa only [a,hij,ite_true] using (show IntervalIntegrable ((Iic (τ w : ℝ)).indicator
        (fun v => σ i v.toNNReal w * σ j v.toNNReal w)) volume 0 (t : ℝ) from
          ⟨hh.1.indicator measurableSet_Iic, hh.2.indicator measurableSet_Iic⟩)
    · simp [a,hij]
  have haB : ∀ᵐ w ∂P, ∀ r ≥ 0, ‖a r w‖ ≤ ((C * C : ℝ≥0) : ℝ) := by
    filter_upwards [hσb i,hσb j] with w hwi hwj r _
    by_cases hij : i = j
    · by_cases hr : r ≤ (τ w : ℝ)
      · have hmem : r ∈ Iic (τ w : ℝ) := hr
        simp only [a, ite_eq_left hij, indicator_of_mem hmem, norm_mul, NNReal.coe_mul]
        exact mul_le_mul (hwi _).2 (hwj _).2 (norm_nonneg _) C.coe_nonneg
      · have hmem : r ∉ Iic (τ w : ℝ) := hr
        simp only [a, ite_eq_left hij, indicator_of_notMem hmem, norm_zero, NNReal.coe_nonneg]
    · simp only [a, ite_eq_right hij, norm_zero, NNReal.coe_nonneg]
  obtain ⟨Q, _, hQ, hQm⟩ := exists_martingaleDyadicIntegral_limit_product_compensated ℱ
    (M i) (M j) (stoppedDiagonalCovariance σ τ i j) (H i) (H j) a (hM i) (hM j) (hM₂ i) (hM₂ j)
    (hComp i j) hA ha (hHm i) (hHm j) (hHc i) (hHc j) ε⁻¹ ε⁻¹ (C*C) T (hHb i) (hHb j) haB
    (B i) (B j) (hB i).1 (hB j).1 (hB i).2.2.2 (hB j).2.2.2
  have he : ∀ᵐ w ∂P, ∀ t, Q t w = stoppedIdentityCovariance τ i j t w := by
    filter_upwards [hQ,hσb i,hσb j] with w hw hi hj t
    rw [hw t]
    by_cases hij : i = j
    · have hfun : (fun r : ℝ => (H i r.toNNReal w * H j r.toNNReal w) * a r w) =
          (Iic (τ w : ℝ)).indicator (fun _ => (1 : ℝ)) := by
        funext r
        by_cases hr : r ≤ (τ w : ℝ)
        · have hi0 := (hεr.trans_le (hi r.toNNReal).1).ne'
          have hj0 := (hεr.trans_le (hj r.toNNReal).1).ne'
          have hmem : r ∈ Iic (τ w : ℝ) := hr
          simp only [a, H, ite_eq_left hij, indicator_of_mem hmem]
          calc
            _ = ((σ i r.toNNReal w)⁻¹ * σ i r.toNNReal w) *
                ((σ j r.toNNReal w)⁻¹ * σ j r.toNNReal w) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hi0, inv_mul_cancel₀ hj0, one_mul]
        · have hmem : r ∉ Iic (τ w : ℝ) := hr
          simp only [a, ite_eq_left hij, indicator_of_notMem hmem, mul_zero]
      unfold continuousMartingaleWeightedCompensator
      rw [hfun, intervalIntegral_Iic_indicator]
      simp [stoppedIdentityCovariance, hij, min_assoc, min_eq_right (hτT w)]
    · simp [continuousMartingaleWeightedCompensator, stoppedIdentityCovariance, a,hij]
  refine hQm.congr (((hB i).1.stronglyAdapted.mul (hB j).1.stronglyAdapted).sub
    (stronglyAdapted_stoppedIdentityCovariance ℱ τ hτ i j)) fun t => ?_
  filter_upwards [he] with w hw
  simp only [hw t]

end ISDE
