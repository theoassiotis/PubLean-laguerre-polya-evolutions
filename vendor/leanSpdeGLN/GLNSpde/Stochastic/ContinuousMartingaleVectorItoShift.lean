import GLNSpde.Stochastic.ContinuousMartingaleVectorItoBracket
import MatrixBougerol.CanonicalItoTimeShiftBase

/-! Deterministic shifts of bounded martingale characteristics and an
eventwise form of Itô's formula between arbitrary deterministic times. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Interval

namespace GLNSpde

open ISDE LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift

local notation "Time" => ℝ≥0

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type} {F : Filtration Time mΩ} {X : Time → Ω → ι → ℝ}

omit [IsProbabilityMeasure P] in
private theorem martingale_shift {M : Time → Ω → ℝ} (hM : Martingale M F P) (s : Time) :
    Martingale (fun t => M (s+t)) (shiftedFiltration F s) P :=
  ⟨fun t => hM.1 (s+t), fun u v huv => hM.2 (s+u) (s+v) (add_le_add le_rfl huv)⟩

private theorem intervalIntegrable_shift {a : ℝ → ℝ}
    (ha : ∀ t : Time, IntervalIntegrable a volume 0 (t : ℝ)) (s t : Time) :
    IntervalIntegrable (fun r => a ((s : ℝ) + r)) volume 0 (t : ℝ) := by
  have h := (ha s).symm.trans (ha (s+t))
  simpa only [NNReal.coe_add, add_sub_cancel_left, sub_self] using h.comp_add_left (s : ℝ)

private theorem intervalIntegral_shift_eq (a : ℝ → ℝ) (s t : Time) :
    (∫ r in (0 : ℝ)..(t : ℝ), a ((s : ℝ) + r)) =
      ∫ r in (s : ℝ)..((s+t : Time) : ℝ), a r := by
  simp only [intervalIntegral.integral_comp_add_left, add_zero, NNReal.coe_add]

omit [IsProbabilityMeasure P] in
private theorem shift_covariance_primitive (D : BoundedContinuousSemimartingale F P X)
    (i j : ι) (s t : Time) (p : Ω) :
    (∫ r in (0 : ℝ)..(t : ℝ), D.covariance i j ((s : ℝ) + r) p) =
      (∫ r in (0 : ℝ)..((s+t : Time) : ℝ), D.covariance i j r p) -
        (∫ r in (0 : ℝ)..(s : ℝ), D.covariance i j r p) := by
  rw [intervalIntegral_shift_eq (fun r => D.covariance i j r p) s t]
  exact (intervalIntegral_primitive_sub (D.covariance_integrable i j p) s (s+t)).symm

/-- The same vector characteristics after a deterministic starting time.
The covariance primitive is re-centered and the coordinate martingales
are evaluated in the literal shifted filtration. -/
def BoundedContinuousSemimartingale.shift (D : BoundedContinuousSemimartingale F P X)
    (s : Time) :
    BoundedContinuousSemimartingale (shiftedFiltration F s) P (fun t => X (s+t)) where
  noise i t := D.noise i (s+t)
  drift i r := D.drift i ((s : ℝ) + r)
  covariance i j r := D.covariance i j ((s : ℝ) + r)
  noiseBound := D.noiseBound
  driftBound := D.driftBound
  covarianceBound := D.covarianceBound
  noise_martingale i := martingale_shift (D.noise_martingale i) s
  noise_continuous i := (D.noise_continuous i).mono fun _ h =>
    h.comp (continuous_const.add continuous_id)
  noise_bounded i t p := D.noise_bounded i (s+t) p
  drift_integrable i p t := intervalIntegrable_shift (D.drift_integrable i p) s t
  drift_bounded i p r hr := D.drift_bounded i p _ (add_nonneg s.coe_nonneg hr)
  covariance_integrable i j p t := intervalIntegrable_shift (D.covariance_integrable i j p) s t
  covariance_bounded i j p r hr := D.covariance_bounded i j p _ (add_nonneg s.coe_nonneg hr)
  product_martingale i j := by
    let A (t : Time) (p : Ω) : ℝ := ∫ r in (0 : ℝ)..(t : ℝ), D.covariance i j r p
    let Q (t : Time) (p : Ω) : ℝ := D.noise i t p * D.noise j t p - A t p
    have hQ : Martingale Q F P := D.product_martingale i j
    have hAa : StronglyMeasurable[F s] (A s) := by
      have hSm := (((D.noise_martingale i).stronglyMeasurable s).mul
        ((D.noise_martingale j).stronglyMeasurable s)).sub (hQ.stronglyMeasurable s)
      convert hSm using 1
      funext p
      simp only [Q, Pi.sub_apply, Pi.mul_apply, sub_sub_cancel]
    have hM₂ (i : ι) (t : Time) : MemLp (D.noise i t) 2 P :=
      (memLp_const (D.noiseBound i : ℝ)).mono
        (((D.noise_martingale i).stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable
        (ae_of_all _ fun p => (D.noise_bounded i t p).trans (le_abs_self _))
    have hAi := integrable_martingale_compensator F (D.noise i) (D.noise j) A
      (hM₂ i) (hM₂ j) hQ s
    have hA0 : StronglyMeasurable[(shiftedFiltration F s) ⊥] (A s) := by
      have he : (shiftedFiltration F s) (⊥ : Time) = F s := by
        change F (s + (⊥ : Time)) = F s
        rw [bot_eq_zero, add_zero]
      rw [he]
      exact hAa
    have hAc : Martingale (fun _ => A s) (shiftedFiltration F s) P :=
      martingale_const_fun _ _ hA0 hAi
    have hNew := (martingale_shift hQ s).add hAc
    convert hNew using 1
    funext t p
    change D.noise i (s+t) p * D.noise j (s+t) p -
      (∫ r in (0 : ℝ)..(t : ℝ), D.covariance i j ((s : ℝ) + r) p) =
      D.noise i (s+t) p * D.noise j (s+t) p - A (s+t) p + A s p
    rw [shift_covariance_primitive]
    dsimp only [A]
    ring
  equation := by
    filter_upwards [D.equation] with p hp t i
    rw [add_zero, intervalIntegral_shift_eq (fun r => D.drift i r p) s t,
      ← intervalIntegral_primitive_sub (D.drift_integrable i p) s (s+t), hp (s+t) i, hp s i]
    ring


private theorem integral_weight_shift_eq (w : Time → ℝ) (a : ℝ → ℝ) (s t : Time) :
    (∫ r in (0 : ℝ)..(t : ℝ), w (s + r.toNNReal) * a ((s : ℝ) + r)) =
      ∫ r in (s : ℝ)..((s+t : Time) : ℝ), w r.toNNReal * a r := by
  rw [← intervalIntegral_shift_eq]
  apply intervalIntegral.integral_congr
  intro r hr
  have hrt : (0 : ℝ) ≤ t := t.coe_nonneg
  have hr0 : 0 ≤ r := (uIcc_of_le hrt ▸ hr).1
  have hCast : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
    apply NNReal.eq
    simp only [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hr0), NNReal.coe_add,
      Real.coe_toNNReal _ hr0]
  change w (s + r.toNNReal) * a ((s : ℝ) + r) =
    w ((s : ℝ) + r).toNNReal * a ((s : ℝ) + r)
  rw [hCast]

private theorem integral_weight_shift_sub (w : Time → ℝ) (hw : Continuous w) (a : ℝ → ℝ)
    (ha : ∀ T : Time, IntervalIntegrable a volume 0 (T : ℝ)) (s t : Time) :
    (∫ r in (0 : ℝ)..(t : ℝ), w (s + r.toNNReal) * a ((s : ℝ) + r)) =
      (∫ r in (0 : ℝ)..((s+t : Time) : ℝ), w r.toNNReal * a r) -
        (∫ r in (0 : ℝ)..(s : ℝ), w r.toNNReal * a r) := by
  rw [integral_weight_shift_eq w a s t]
  exact (intervalIntegral_primitive_sub (a := fun r => w r.toNNReal * a r)
    (fun T => (ha T).continuousOn_mul (hw.comp continuous_real_toNNReal).continuousOn) s (s+t)).symm

variable [Fintype ι] [DecidableEq ι]

private theorem vectorItoDrift_shift_sub (D : BoundedContinuousSemimartingale F P X)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (s t : Time) (p : Ω)
    (hX : Continuous (fun t => X t p)) :
    vectorItoDrift (D.shift s) f t p = vectorItoDrift D f (s+t) p - vectorItoDrift D f s p := by
  have hDrift (i : ι) := integral_weight_shift_sub (fun u => vectorPartial f i (X u p))
    ((vectorPartial_continuous f hf i).comp hX) (fun r => D.drift i r p)
    (D.drift_integrable i p) s t
  have hCov (i j : ι) := integral_weight_shift_sub
    (fun u => vectorSecondPartial f i j (X u p)) ((vectorSecondPartial_continuous f hf i j).comp hX)
    (fun r => D.covariance i j r p) (D.covariance_integrable i j p) s t
  simp only [vectorItoDrift, BoundedContinuousSemimartingale.shift]
  simp_rw [hDrift, hCov, Finset.sum_sub_distrib]
  ring

private theorem vectorItoResidual_shift_eq_increment (D : BoundedContinuousSemimartingale F P X)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (s t : Time) (p : Ω)
    (hX : Continuous (fun t => X t p)) :
    vectorItoResidual (D.shift s) f t p =
      vectorItoResidual D f (s+t) p - vectorItoResidual D f s p := by
  unfold vectorItoResidual
  rw [vectorItoDrift_shift_sub D f hf s t p hX]
  simp only [add_zero]
  ring

/-- Between arbitrary deterministic times the smooth observation's
drift-compensated increment is the terminal value of a true martingale
starting at zero in the literal shifted filtration. -/
theorem vectorItoResidual_increment_eq_martingale_terminal
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (hC₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ))
    (hC₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ))
    (s t : Time) :
    ∃ L : Time → Ω → ℝ, Martingale L (shiftedFiltration F s) P ∧ L 0 =ᵐ[P] 0 ∧
      L t =ᵐ[P] fun p => vectorItoResidual D f (s+t) p - vectorItoResidual D f s p := by
  obtain ⟨I, hI, hEq⟩ := continuous_martingale_vector_ito_C2_fixedTime (D.shift s)
    (fun t => hXa (s+t)) (hXc.mono fun _ h => h.comp (continuous_const.add continuous_id))
    f hf C₁ C₂ hC₁ hC₂ t
  refine ⟨fun r p => ∑ i, I i r p, martingale_finsetSum I (fun i _ => (hI i).1), ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr (fun i => (hI i).2.2.1)] with p hp
    exact Finset.sum_eq_zero fun i _ => hp i
  · filter_upwards [hEq, hXc] with p hp hc
    rw [← vectorItoResidual_shift_eq_increment D f hf s t p hc]
    change f (X (s+t) p) - f (X (s+0) p) = _ at hp
    rw [Finset.sum_add_distrib] at hp
    unfold vectorItoResidual vectorItoDrift
    linarith only [hp]

/-- The exact transformed residual is a true martingale once the
time-integrated drift is given in an adapted version. -/
theorem martingale_vectorItoResidual_of_stronglyAdapted
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (hC₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ))
    (hC₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ))
    (hRa : StronglyAdapted F (vectorItoResidual D f)) :
    Martingale (vectorItoResidual D f) F P := by
  let R := vectorItoResidual D f
  have hR0 (p : Ω) : R 0 p = 0 := by
    simp [R, vectorItoResidual, vectorItoDrift]
  have hInc (s t : Time) := vectorItoResidual_increment_eq_martingale_terminal D hXa hXc
    f hf C₁ C₂ hC₁ hC₂ s t
  have hRi (t : Time) : Integrable (R t) P := by
    obtain ⟨L, hL, _, hEq⟩ := hInc 0 t
    apply (hL.integrable t).congr
    filter_upwards [hEq] with p hp
    change L t p = R (0+t) p - R 0 p at hp
    simpa only [zero_add, hR0, sub_zero] using hp
  apply ISDE.Finite.martingale_of_setIntegral_eq F R hRa hRi
  intro s t hst A hA
  let T := t - s
  have hsT : s + T = t := by
    change s + (t - s) = t
    rw [add_comm, tsub_add_cancel_of_le hst]
  obtain ⟨L, hL, hL0, hEq⟩ := hInc s T
  have hA0 : MeasurableSet[(shiftedFiltration F s) 0] A := by
    have he : (shiftedFiltration F s) 0 = F s := by
      change F (s+0) = F s
      rw [add_zero]
    rw [he]
    exact hA
  have hZero : (∫ p in A, L T p ∂P) = 0 := by
    rw [← hL.setIntegral_eq (i := 0) (j := T) bot_le hA0]
    calc
      _ = ∫ p in A, (0 : ℝ) ∂P := integral_congr_ae (ae_restrict_of_ae hL0)
      _ = 0 := by simp
  have hSub : (∫ p in A, R t p - R s p ∂P) = 0 := by
    have hEq' : L T =ᵐ[P] fun p => R t p - R s p := by simpa only [R, hsT] using hEq
    exact (integral_congr_ae (ae_restrict_of_ae hEq'.symm)).trans hZero
  rw [integral_sub (hRi t).integrableOn (hRi s).integrableOn] at hSub
  exact sub_eq_zero.mp hSub

end GLNSpde
