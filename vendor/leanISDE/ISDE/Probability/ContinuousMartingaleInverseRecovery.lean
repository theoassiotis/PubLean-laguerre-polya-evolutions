import ISDE.Probability.ContinuousMartingaleInverse
import ISDE.Probability.ContinuousMartingaleIntegralIdentity
import ISDE.Probability.ContinuousMartingaleItoSum

/-! The inverse-integrand martingale and the original stopped residual
recover each other through their brackets, using the exact dyadic mesh
ending at each requested observation time. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The time primitive of a stopped power of a scalar diffusion coefficient. -/
noncomputable def stoppedDiffusionPower (σ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (k : ℕ) (t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(min t (τ w) : ℝ≥0), (σ r.toNNReal w)^k

/-- The corresponding density, used for the ordinary integrals in the brackets. -/
noncomputable def stoppedDiffusionDensity (σ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (k : ℕ) (r : ℝ) (w : Ω) : ℝ :=
  (Iic (τ w : ℝ)).indicator (fun v => (σ v.toNNReal w)^k) r

@[simp] theorem stoppedDiffusionPower_zero (σ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (t : ℝ≥0) (w : Ω) : stoppedDiffusionPower σ τ 0 t w = (min t (τ w) : ℝ≥0) := by
  simp [stoppedDiffusionPower]

@[simp] theorem stoppedDiffusionPower_two_eq_diagonal {ι : Type*} [DecidableEq ι]
    (σ : ι → ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (i : ι) (t : ℝ≥0) (w : Ω) :
    stoppedDiffusionPower (σ i) τ 2 t w = stoppedDiagonalCovariance σ τ i i t w := by
  simp [stoppedDiffusionPower, stoppedDiagonalCovariance, pow_two]

private theorem stoppedDiffusionPower_eq_integral (σ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (k : ℕ) (w : Ω) (t : ℝ≥0) :
    stoppedDiffusionPower σ τ k t w = ∫ r in (0 : ℝ)..(t : ℝ≥0), stoppedDiffusionDensity σ τ k r w :=
  (intervalIntegral_Iic_indicator (fun v => (σ v.toNNReal w)^k) t (τ w)).symm

private theorem intervalIntegrable_stoppedDiffusionDensity (σ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (k : ℕ) (w : Ω) (hσ : Continuous (fun t => σ t w)) (t : ℝ≥0) :
    IntervalIntegrable (fun r => stoppedDiffusionDensity σ τ k r w) volume 0 (t : ℝ) := by
  have hc := ((hσ.comp continuous_real_toNNReal).pow k).intervalIntegrable (μ := volume) 0 (t : ℝ)
  exact ⟨hc.1.indicator measurableSet_Iic, hc.2.indicator measurableSet_Iic⟩

private theorem norm_stoppedDiffusionDensity_le (σ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (k : ℕ) (w : Ω) (C : ℝ≥0) (hσ : ∀ t, ‖σ t w‖ ≤ (C : ℝ)) (r : ℝ) :
    ‖stoppedDiffusionDensity σ τ k r w‖ ≤ ((C^k : ℝ≥0) : ℝ) := by
  by_cases hr : r ∈ Iic (τ w : ℝ)
  · rw [stoppedDiffusionDensity, indicator_of_mem hr, norm_pow, NNReal.coe_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hσ _) _
  rw [stoppedDiffusionDensity, indicator_of_notMem hr, norm_zero]
  exact NNReal.coe_nonneg _

private theorem monotone_stoppedDiffusionPower (σ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (k : ℕ) (w : Ω) (hσ : Continuous (fun t => σ t w))
    (hσ₀ : ∀ t, 0 ≤ σ t w) : Monotone (fun t => stoppedDiffusionPower σ τ k t w) := by
  intro s t hst
  let f := fun r : ℝ => (σ r.toNNReal w)^k
  have hF : Continuous f := (hσ.comp continuous_real_toNNReal).pow k
  have hst' : ((min s (τ w) : ℝ≥0) : ℝ) ≤ ((min t (τ w) : ℝ≥0) : ℝ) := min_le_min_right _ hst
  have hnonneg : 0 ≤ ∫ r in ((min s (τ w) : ℝ≥0) : ℝ)..((min t (τ w) : ℝ≥0) : ℝ), f r :=
    intervalIntegral.integral_nonneg_of_forall hst' fun r => pow_nonneg (hσ₀ r.toNNReal) _
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) 0 ((min s (τ w) : ℝ≥0) : ℝ))
    (hF.intervalIntegrable (μ := volume) ((min s (τ w) : ℝ≥0) : ℝ) ((min t (τ w) : ℝ≥0) : ℝ))
  change (∫ r in (0 : ℝ)..(min s (τ w) : ℝ≥0), f r) ≤ ∫ r in (0 : ℝ)..(min t (τ w) : ℝ≥0), f r
  linarith only [he,hnonneg]

/-- Exact fixed-time dyadic inverse sums recover `B`. The exact sums of the
original coefficient against `B` recover `M`, including for observation
horizons that are different from the construction horizon `T`. -/
theorem stoppedInverseMartingaleDriver_exact_dyadic_sums [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M B σ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (C ε T : ℝ≥0) (hε : 0 < ε) (hτT : ∀ w, τ w ≤ T)
    (hM : Martingale M ℱ P) (hB : Martingale B ℱ P)
    (hM₂ : ∀ t, MemLp (M t) 2 P) (hB₂ : ∀ t, MemLp (B t) 2 P)
    (hM₀ : M 0 =ᵐ[P] 0) (hB₀ : B 0 =ᵐ[P] 0)
    (hMstop : ∀ᵐ w ∂P, ∀ t, M (min t T) w = M t w)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w)) (hBc : ∀ᵐ w ∂P, Continuous (fun t => B t w))
    (hσ : StronglyAdapted ℱ σ) (hσc : ∀ᵐ w ∂P, Continuous (fun t => σ t w))
    (hσb : ∀ᵐ w ∂P, ∀ t, (ε : ℝ) ≤ σ t w ∧ ‖σ t w‖ ≤ (C : ℝ))
    (hCompM : Martingale (fun t w => M t w * M t w - stoppedDiffusionPower σ τ 2 t w) ℱ P)
    (hCompB : Martingale (fun t w => B t w * B t w - (min t (τ w) : ℝ≥0)) ℱ P)
    (hInv : ∀ t, Tendsto (fun n => ∫ w,
      (martingaleDyadicIntegral M (fun r w => (σ r w)⁻¹) T n t w - B t w)^2 ∂P) atTop (𝓝 0)) :
    ∀ t, (Tendsto (fun n => ∫ w,
      (martingaleDyadicIntegral M (fun r w => (σ r w)⁻¹) t n t w - B t w)^2 ∂P) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ w, (martingaleDyadicIntegral B σ t n t w - M t w)^2 ∂P) atTop (𝓝 0) := by
  let H (r : ℝ≥0) (w : Ω) := (σ r w)⁻¹
  let A := stoppedDiffusionPower σ τ
  let a := stoppedDiffusionDensity σ τ
  let K : ℝ≥0 → Ω → ℝ := fun _ _ => 1
  have hKm : StronglyAdapted ℱ K := fun _ => stronglyMeasurable_const
  have hKc : ∀ᵐ w ∂P, Continuous (fun r => K r w) := Eventually.of_forall fun _ => continuous_const
  have hKb : ∀ᵐ w ∂P, ∀ r, ‖K r w‖ ≤ ((1 : ℝ≥0) : ℝ) := Eventually.of_forall fun _ _ => by simp [K]
  have hεr : (0 : ℝ) < (ε : ℝ) := hε
  have hH : StronglyAdapted ℱ H := fun r => (hσ r).measurable.inv.stronglyMeasurable
  have hHc : ∀ᵐ w ∂P, Continuous (fun r => H r w) := by
    filter_upwards [hσc,hσb] with w hw hb
    exact hw.inv₀ fun t => (hεr.trans_le (hb t).1).ne'
  have hHb : ∀ᵐ w ∂P, ∀ r, ‖H r w‖ ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by
    filter_upwards [hσb] with w hw r
    change ‖(σ r w)⁻¹‖ ≤ ((ε⁻¹ : ℝ≥0) : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hεr.trans_le (hw r).1).le), NNReal.coe_inv]
    exact inv_anti₀ hεr (hw r).1
  have hAm (k : ℕ) : ∀ᵐ w ∂P, Monotone (fun t => A k t w) := by
    filter_upwards [hσc,hσb] with w hw hb
    exact monotone_stoppedDiffusionPower σ τ k w hw fun r => hεr.le.trans (hb r).1
  have hA (k : ℕ) : ∀ᵐ w ∂P, ∀ r, A k r w = ∫ s in (0 : ℝ)..(r : ℝ≥0), a k s w :=
    Eventually.of_forall fun w => stoppedDiffusionPower_eq_integral σ τ k w
  have ha (k : ℕ) : ∀ᵐ w ∂P, ∀ r : ℝ≥0, IntervalIntegrable (fun s => a k s w) volume 0 (r : ℝ) :=
    hσc.mono fun w hw => intervalIntegrable_stoppedDiffusionDensity σ τ k w hw
  have haB (k : ℕ) : ∀ᵐ w ∂P, ∀ r ≥ 0, ‖a k r w‖ ≤ ((C^k : ℝ≥0) : ℝ) :=
    hσb.mono fun w hw r _ => norm_stoppedDiffusionDensity_le σ τ k w C (fun t => (hw t).2) r
  have hMone (r : ℝ≥0) : MemLp (M r) 2 P ∧ Tendsto (fun n => ∫ w,
      (martingaleDyadicIntegral M K T n r w - M r w)^2 ∂P) atTop (𝓝 0) := by
    refine ⟨hM₂ r,?_⟩
    have hz (n : ℕ) : (∫ w, (martingaleDyadicIntegral M K T n r w - M r w)^2 ∂P) = 0 := by
      rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P from by simp]
      apply integral_congr_ae
      filter_upwards [hM₀,hMstop] with w hw hs
      have he := congrFun (martingaleDyadicIntegral_one M T n r) w
      change M 0 w = 0 at hw
      rw [show martingaleDyadicIntegral M K T n r w = M (min r T) w - M 0 w from he, hw, hs r]
      norm_num
    simp only [hz]
    exact tendsto_const_nhds
  obtain ⟨Q, _, hQ, hQm⟩ := exists_martingaleDyadicIntegral_limit_product_compensated ℱ M M (A 2) K H (a 2)
    hM hM hM₂ hM₂ hCompM (hA 2) (ha 2) hKm hH hKc hHc 1 ε⁻¹ (C^2) T hKb hHb (haB 2) M B hM hB
      hMone (fun r => ⟨hB₂ r,hInv r⟩)
  have hrel : ∀ᵐ w ∂P, ∀ r : ℝ,
      a 1 r w = H r.toNNReal w * a 2 r w ∧ a 0 r w = (H r.toNNReal w)^2 * a 2 r w := by
    filter_upwards [hσb] with w hw r
    by_cases hr : r ∈ Iic (τ w : ℝ)
    · have hp := (hεr.trans_le (hw r.toNNReal).1).ne'
      simp only [a, stoppedDiffusionDensity, indicator_of_mem hr, H, pow_one, pow_zero]
      constructor <;> field_simp
    · simp [a, stoppedDiffusionDensity, indicator_of_notMem hr]
  have hQdensity : ∀ᵐ w ∂P, ∀ r, Q r w = ∫ s in (0 : ℝ)..(r : ℝ≥0), a 1 s w := by
    filter_upwards [hQ,hrel,hA 1] with w hw hr hAw r
    have he : (fun s : ℝ => (K s.toNNReal w * H s.toNNReal w) * a 2 s w) = fun s => a 1 s w := by
      funext s
      simp only [K,one_mul,(hr s).1]
    rw [hw r, continuousMartingaleWeightedCompensator, he, ← hAw (min r T), ← hAw r]
    change stoppedDiffusionPower σ τ 1 (min r T) w = stoppedDiffusionPower σ τ 1 r w
    simp [stoppedDiffusionPower, min_assoc, min_eq_right (hτT w)]
  have hBcomp : Martingale (fun t w => B t w * B t w - A 0 t w) ℱ P := by
    simpa only [A, stoppedDiffusionPower_zero] using hCompB
  have hQM : Martingale (fun t w => B t w * M t w - Q t w) ℱ P := by
    simpa only [mul_comm (M _ _) (B _ _)] using hQm
  have hrel' : ∀ᵐ w ∂P, ∀ r : ℝ,
      a 1 r w = σ r.toNNReal w * a 0 r w ∧ a 2 r w = (σ r.toNNReal w)^2 * a 0 r w := by
    refine Eventually.of_forall fun w r => ?_
    by_cases hr : r ∈ Iic (τ w : ℝ) <;> simp [a, stoppedDiffusionDensity, indicator_of_mem, indicator_of_notMem, hr]
  have hσB : ∀ᵐ w ∂P, ∀ r, ‖σ r w‖ ≤ (C : ℝ) := hσb.mono fun _ hw r => (hw r).2
  intro t
  have h₁ := tendsto_integral_sq_martingaleDyadicIntegral_of_covariation ℱ M B H (A 2) Q (A 0)
    (a 2) (a 1) (a 0) hM hB hM₂ hB₂ hMc hCompM hQm hBcomp (hAm 2) (hA 2) hQdensity (hA 0)
      (ha 2) (ha 1) (ha 0) (C^2) (C^1) (C^0) (haB 2) (haB 1) (haB 0) hH hHc ε⁻¹ t hHb hrel t
  have h₂ := tendsto_integral_sq_martingaleDyadicIntegral_of_covariation ℱ B M σ (A 0) Q (A 2)
    (a 0) (a 1) (a 2) hB hM hB₂ hM₂ hBc hBcomp hQM hCompM (hAm 0) (hA 0) hQdensity (hA 2)
      (ha 0) (ha 1) (ha 2) (C^0) (C^1) (C^2) (haB 0) (haB 1) (haB 2) hσ hσc C t hσB hrel' t
  constructor
  · apply h₁.congr
    intro n
    apply integral_congr_ae
    filter_upwards [hB₀] with w hw
    change B 0 w = 0 at hw
    simp only [H, min_self, hw, sub_zero]
  · apply h₂.congr
    intro n
    apply integral_congr_ae
    filter_upwards [hM₀] with w hw
    change M 0 w = 0 at hw
    simp only [min_self, hw, sub_zero]

/-- Construct the normalized stopped family and identify its reciprocal and
forward stochastic integrals by the literal sums of `SolvesSDE`. These
identities hold on each exact deterministic observation interval. -/
theorem exists_stoppedInverseMartingaleDrivers_exact_itoSums
    {ι : Type*} [DecidableEq ι] [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (M σ : ι → Time → Ω → ℝ) (τ : Ω → Time)
    (hτ : IsStoppingTime ℱ (fun w => (τ w : WithTop Time)))
    (C ε T : Time) (hε : 0 < ε) (hτT : ∀ w, τ w ≤ T)
    (hM : ∀ i, Martingale (M i) ℱ P) (hM₂ : ∀ i t, MemLp (M i t) 2 P)
    (hM₀ : ∀ i, M i 0 =ᵐ[P] 0) (hMstop : ∀ i, ∀ᵐ w ∂P, ∀ t, M i (min t (τ w)) w = M i t w)
    (hMc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => M i t w))
    (hσ : ∀ i, StronglyAdapted ℱ (σ i))
    (hσc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => σ i t w))
    (hσb : ∀ i, ∀ᵐ w ∂P, ∀ t, (ε : ℝ) ≤ σ i t w ∧ ‖σ i t w‖ ≤ (C : ℝ))
    (hComp : ∀ i j,
      Martingale (fun t w => M i t w * M j t w - stoppedDiagonalCovariance σ τ i j t w) ℱ P) :
    ∃ B : ι → Time → Ω → ℝ,
      (∀ i, Martingale (B i) ℱ P ∧ (∀ᵐ w ∂P, Continuous (fun t => B i t w)) ∧ B i 0 =ᵐ[P] 0 ∧
        (∀ᵐ w ∂P, ∀ t, B i (min t (τ w)) w = B i t w) ∧
        ∀ t, MemLp (B i t) 2 P ∧
          TendstoInMeasure P (fun n w => itoSum (fun r => (σ i r w)⁻¹) (fun r => M i r w) t n) atTop (B i t) ∧
          TendstoInMeasure P (fun n w => itoSum (fun r => σ i r w) (fun r => B i r w) t n) atTop (M i t)) ∧
      ∀ i j, Martingale (fun t w => B i t w * B j t w - stoppedIdentityCovariance τ i j t w) ℱ P := by
  obtain ⟨B,hB,hPair,hBstop⟩ := exists_stoppedInverseMartingaleDrivers_with_constancy ℱ M σ τ hτ C ε T hε hτT
    hM hM₂ hMc hσ hσc hσb hComp
  refine ⟨B,?_,hPair⟩
  intro i
  obtain ⟨hBm,hBc,hB₀,hBL⟩ := hB i
  have hCompM : Martingale (fun t w => M i t w * M i t w - stoppedDiffusionPower (σ i) τ 2 t w) ℱ P := by
    have he := funext fun t => funext fun w => stoppedDiffusionPower_two_eq_diagonal σ τ i t w
    rw [he]
    exact hComp i i
  have hCompB : Martingale (fun t w => B i t w * B i t w - (min t (τ w) : Time)) ℱ P := by
    simpa [stoppedIdentityCovariance] using hPair i i
  have hInvM : StronglyAdapted ℱ (fun r w => (σ i r w)⁻¹) := fun r => (hσ i r).measurable.inv.stronglyMeasurable
  have hInvB : ∀ᵐ w ∂P, ∀ r, ‖(σ i r w)⁻¹‖ ≤ ((ε⁻¹ : Time) : ℝ) := by
    filter_upwards [hσb i] with w hw r
    have hεr : (0 : ℝ) < (ε : ℝ) := hε
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hεr.trans_le (hw r).1).le), NNReal.coe_inv]
    exact inv_anti₀ hεr (hw r).1
  have hMcap : ∀ᵐ w ∂P, ∀ t, M i (min t T) w = M i t w := by
    filter_upwards [hMstop i] with w hw t
    rw [← hw (min t T), min_assoc, min_eq_right (hτT w), hw t]
  have hExact := stoppedInverseMartingaleDriver_exact_dyadic_sums ℱ (M i) (B i) (σ i) τ C ε T hε hτT
    (hM i) hBm (hM₂ i) (fun t => (hBL t).1) (hM₀ i) hB₀ hMcap (hMc i) hBc (hσ i) (hσc i) (hσb i)
    hCompM hCompB (fun t => (hBL t).2)
  refine ⟨hBm,hBc,hB₀,hBstop i (hMstop i),fun t => ⟨(hBL t).1,?_,?_⟩⟩
  · exact tendstoInMeasure_itoSum_of_martingaleDyadicIntegral_mean_square ℱ (M i) _ (hM₂ i) hInvM ε⁻¹ t
      hInvB (B i t) (hBL t).1 (hExact t).1
  · exact tendstoInMeasure_itoSum_of_martingaleDyadicIntegral_mean_square ℱ (B i) (σ i) (fun r => (hBL r).1)
      (hσ i) C t ((hσb i).mono fun _ hw r => (hw r).2) (M i t) (hM₂ i t) (hExact t).2

end ISDE
