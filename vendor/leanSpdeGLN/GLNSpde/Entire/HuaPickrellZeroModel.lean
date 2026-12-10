import GLNSpde.Stochastic.BoundedLocalMartingale
import GLNSpde.Stochastic.ContinuousMartingaleVectorItoProcess
import ISDE.Characteristic.ResidualLocalizationAugmented
import ISDE.Probability.GoodHittingLevels
import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! Localize the finite collections of continuous zero processes obtained by
the moving-contour argument. The closed clock treats the lower absolute
value bound, upper magnitude bound, drift and residual with one exit. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde
open Draft LaguerreGeneral.Internal

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration Time mΩ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Diagonal covariance with a common nonnegative multiplier of the
squared zero coordinate. -/
def diagonalSquareRate (c : ℝ≥0) (X : Process Ω (ι → ℝ)) (i j : ι) (t : Time) (p : Ω) : ℝ :=
  if i = j then (c : ℝ) * (X t p i)^2 else 0

/-- The diagonal noises of the real zeros in (69). -/
abbrev hpZeroContinuousRate := @diagonalSquareRate Ω ι _ 2

/-- The literal residual of a continuous zero coordinate. -/
def hpZeroContinuousNoise (X : Process Ω (ι → ℝ)) (d : ι → Process Ω ℝ)
    (i : ι) (t : Time) (p : Ω) : ℝ :=
  X t p i - X 0 p i - timeIntegral (fun r => d i r p) t

/-- The ordinary primitive of the diagonal covariance density. -/
def diagonalSquareBracket (c : ℝ≥0) (X : Process Ω (ι → ℝ)) (i j : ι) (t : Time) (p : Ω) : ℝ :=
  timeIntegral (fun r => diagonalSquareRate c X i j r p) t

/-- The covariance primitive of the zero noises in (69). -/
abbrev hpZeroContinuousBracket := @diagonalSquareBracket Ω ι _ 2

private theorem stronglyAdapted_continuous_timeIntegral {K : Process Ω ℝ}
    (hKa : StronglyAdapted F K) (hKc : ∀ p, Continuous (fun t => K t p)) :
    StronglyAdapted F (fun t p => timeIntegral (fun r => K r p) t) := by
  have he : (fun t p => timeIntegral (fun r => K r p) t) = fun t p => adaptedTimePrimitive K t p := by
    funext t p
    rw [timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg,
      adaptedTimePrimitive_eq_integral K p (hKc p) t]
  rw [he]
  exact adaptedTimePrimitive_stronglyAdapted F K hKa

private theorem continuous_timeIntegral_process {K : Time → ℝ} (hK : Continuous K) :
    Continuous (timeIntegral K) :=
  (intervalIntegral.continuous_primitive
    (fun a b => (hK.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp NNReal.continuous_coe

theorem stronglyAdapted_hpZeroContinuousNoise {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (hXa : StronglyAdapted F X) (hda : ∀ i, StronglyAdapted F (d i))
    (hdc : ∀ i p, Continuous (fun t => d i t p)) (i : ι) :
    StronglyAdapted F (hpZeroContinuousNoise X d i) := by
  intro t
  exact (((continuous_apply i).comp_stronglyMeasurable (hXa t)).sub
    ((continuous_apply i).comp_stronglyMeasurable ((hXa 0).mono (F.mono (zero_le : 0 ≤ t))))).sub
    (stronglyAdapted_continuous_timeIntegral (hda i) (hdc i) t)

theorem continuous_hpZeroContinuousNoise {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (hXc : ∀ p, Continuous (fun t => X t p))
    (hdc : ∀ i p, Continuous (fun t => d i t p)) (i : ι) (p : Ω) :
    Continuous (fun t => hpZeroContinuousNoise X d i t p) :=
  (((continuous_apply i).comp (hXc p)).sub continuous_const).sub
    (continuous_timeIntegral_process (hdc i p))

private theorem stronglyAdapted_diagonalSquareRate {X : Process Ω (ι → ℝ)}
    (c : ℝ≥0) (hXa : StronglyAdapted F X) (i j : ι) :
    StronglyAdapted F (diagonalSquareRate c X i j) := by
  intro t
  by_cases h : i = j
  · rw [show diagonalSquareRate c X i j t = (fun p => (c : ℝ) * (X t p i)^2) by
      funext p
      simp [diagonalSquareRate, h]]
    exact
      (((continuous_apply i).comp_stronglyMeasurable (hXa t)).measurable.pow_const 2).const_mul (c : ℝ)
      |>.stronglyMeasurable
  · rw [show diagonalSquareRate c X i j t = (fun _ => (0 : ℝ)) by
      funext p
      simp [diagonalSquareRate, h]]
    exact stronglyMeasurable_const

private theorem continuous_diagonalSquareRate {X : Process Ω (ι → ℝ)}
    (c : ℝ≥0) (hXc : ∀ p, Continuous (fun t => X t p)) (i j : ι) (p : Ω) :
    Continuous (fun t => diagonalSquareRate c X i j t p) := by
  by_cases h : i = j
  · have hXP : Continuous (fun t => X t p i) := (continuous_apply i).comp (hXc p)
    simpa only [diagonalSquareRate, h, ite_true, Pi.pow_apply] using
      (hXP.pow 2).const_mul (c : ℝ)
  · simp [diagonalSquareRate, h, continuous_const]

theorem stronglyAdapted_diagonalSquareBracket {X : Process Ω (ι → ℝ)}
    (c : ℝ≥0) (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p)) (i j : ι) :
    StronglyAdapted F (diagonalSquareBracket c X i j) :=
  stronglyAdapted_continuous_timeIntegral (stronglyAdapted_diagonalSquareRate c hXa i j)
    (continuous_diagonalSquareRate c hXc i j)

theorem continuous_diagonalSquareBracket {X : Process Ω (ι → ℝ)}
    (c : ℝ≥0) (hXc : ∀ p, Continuous (fun t => X t p)) (i j : ι) (p : Ω) :
    Continuous (fun t => diagonalSquareBracket c X i j t p) :=
  continuous_timeIntegral_process (continuous_diagonalSquareRate c hXc i j p)

theorem stronglyAdapted_hpZeroContinuousBracket {X : Process Ω (ι → ℝ)}
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p)) (i j : ι) :
    StronglyAdapted F (hpZeroContinuousBracket X i j) :=
  stronglyAdapted_diagonalSquareBracket 2 hXa hXc i j

theorem continuous_hpZeroContinuousBracket {X : Process Ω (ι → ℝ)}
    (hXc : ∀ p, Continuous (fun t => X t p)) (i j : ι) (p : Ω) :
    Continuous (fun t => hpZeroContinuousBracket X i j t p) :=
  continuous_diagonalSquareBracket 2 hXc i j p

@[simp] private theorem hpZeroContinuousNoise_zero (X : Process Ω (ι → ℝ))
    (d : ι → Process Ω ℝ) (i : ι) (p : Ω) : hpZeroContinuousNoise X d i 0 p = 0 := by
  simp [hpZeroContinuousNoise, timeIntegral]

variable [Nonempty ι]

private def hpZeroMargin (X : Process Ω (ι → ℝ)) (d : ι → Process Ω ℝ)
    (δ R : ℝ) (t : Time) (p : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i =>
    min (‖X t p i‖ - δ) (min (R - ‖X t p i‖)
      (min (R - ‖d i t p‖) (R - ‖hpZeroContinuousNoise X d i t p‖))))

private theorem hpZeroMargin_nonneg_iff {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    {δ R : ℝ} {t : Time} {p : Ω} :
    0 ≤ hpZeroMargin X d δ R t p ↔ ∀ i, δ ≤ ‖X t p i‖ ∧ ‖X t p i‖ ≤ R ∧
      ‖d i t p‖ ≤ R ∧ ‖hpZeroContinuousNoise X d i t p‖ ≤ R := by
  simp [hpZeroMargin, Finset.le_inf'_iff, le_min_iff, sub_nonneg]

private theorem hpZeroMargin_pos_iff {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    {δ R : ℝ} {t : Time} {p : Ω} :
    0 < hpZeroMargin X d δ R t p ↔ ∀ i, δ < ‖X t p i‖ ∧ ‖X t p i‖ < R ∧
      ‖d i t p‖ < R ∧ ‖hpZeroContinuousNoise X d i t p‖ < R := by
  simp [hpZeroMargin, Finset.lt_inf'_iff, lt_min_iff, sub_pos]

private theorem continuous_hpZeroMargin {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (hXc : ∀ p, Continuous (fun t => X t p))
    (hdc : ∀ i p, Continuous (fun t => d i t p)) (δ R : ℝ) (p : Ω) :
    Continuous (fun t => hpZeroMargin X d δ R t p) := by
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro i _
  have hX := ((continuous_apply i).comp (hXc p)).norm
  exact (hX.sub continuous_const).min ((continuous_const.sub hX).min
    ((continuous_const.sub (hdc i p).norm).min
      (continuous_const.sub (continuous_hpZeroContinuousNoise hXc hdc i p).norm)))

private theorem stronglyAdapted_hpZeroMargin {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (hXa : StronglyAdapted F X) (hda : ∀ i, StronglyAdapted F (d i))
    (hdc : ∀ i p, Continuous (fun t => d i t p)) (δ R : ℝ) :
    StronglyAdapted F (hpZeroMargin X d δ R) := by
  intro t
  let : MeasurableSpace Ω := F t
  let f (p : Ω) (i : ι) := min (‖X t p i‖ - δ) (min (R - ‖X t p i‖)
    (min (R - ‖d i t p‖) (R - ‖hpZeroContinuousNoise X d i t p‖)))
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    have hX := ((continuous_apply i).comp_stronglyMeasurable (hXa t)).measurable.norm
    exact (hX.sub measurable_const).min ((measurable_const.sub hX).min
      ((measurable_const.sub (hda i t).measurable.norm).min
        (measurable_const.sub (stronglyAdapted_hpZeroContinuousNoise hXa hda hdc i t).measurable.norm)))
  have hc : Continuous (fun v : ι → ℝ => Finset.univ.inf' Finset.univ_nonempty v) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ => continuous_apply i)
  exact (hc.measurable.comp hf).stronglyMeasurable

/-- The capped first failure of any of the finitely many reciprocal charts
or bounds. -/
def hpZeroModelClock (X : Process Ω (ι → ℝ)) (d : ι → Process Ω ℝ)
    (δ R : ℝ) (T : Time) (p : Ω) : Time :=
  boundedClosedExitTime (hpZeroMargin X d δ R) T p

theorem isStoppingTime_hpZeroModelClock {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hda : ∀ i, StronglyAdapted F (d i)) (hdc : ∀ i p, Continuous (fun t => d i t p))
    (δ R : ℝ) (T : Time) :
    IsStoppingTime F (fun p => (hpZeroModelClock X d δ R T p : WithTop Time)) := by
  let K (p : Ω) : Path ℝ :=
    ⟨fun t => hpZeroMargin X d δ R t p, continuous_hpZeroMargin hXc hdc δ R p⟩
  have hK : StronglyAdapted F (fun t p => K p t) := stronglyAdapted_hpZeroMargin hXa hda hdc δ R
  convert ISDE.isStoppingTime_cappedDownwardHitTime F K hK T 0 using 1
  funext p
  congr 1
  simpa only [hpZeroModelClock, K, sub_zero, ContinuousMap.coe_mk] using
    ISDE.boundedClosedExitTime_eq_cappedDownwardHitTime K T 0 p

private def hpZeroModelStart (X : Process Ω (ι → ℝ)) (d : ι → Process Ω ℝ)
    (δ R : ℝ) : Set Ω := {p | 0 < hpZeroMargin X d δ R 0 p}

private theorem hpZeroModelClock_eq_zero {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    {δ R : ℝ} {T : Time} {p : Ω} (hp : p ∉ hpZeroModelStart X d δ R) :
    hpZeroModelClock X d δ R T p = 0 := by
  by_contra h
  exact hp (boundedClosedExitTime_before _ T p 0 (pos_iff_ne_zero.mpr h))

private theorem hpZeroModelBounds {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (hXc : ∀ p, Continuous (fun t => X t p))
    (hdc : ∀ i p, Continuous (fun t => d i t p))
    {δ R : ℝ} {T : Time} {p : Ω} (hp : p ∈ hpZeroModelStart X d δ R)
    {t : Time} (ht : t ≤ hpZeroModelClock X d δ R T p) (i : ι) :
    δ ≤ ‖X t p i‖ ∧ ‖X t p i‖ ≤ R ∧ ‖d i t p‖ ≤ R ∧ ‖hpZeroContinuousNoise X d i t p‖ ≤ R :=
  hpZeroMargin_nonneg_iff.mp (boundedClosedExitTime_nonneg_through _ T p
    (continuous_hpZeroMargin hXc hdc δ R p) (show 0 ≤ hpZeroMargin X d δ R 0 p from hp.le) t ht) i


/-- Freeze a coordinate at a nonzero constant on paths whose initial
point is outside the selected bounded reciprocal chart. Their clock
equals zero, so the stochastic and drift increments vanish there. -/
def hpZeroModelObservation (X : Process Ω (ι → ℝ)) (d : ι → Process Ω ℝ)
    (δ R : ℝ) (T : Time) (t : Time) (p : Ω) : ι → ℝ := by
  classical
  exact if p ∈ hpZeroModelStart X d δ R then X (min t (hpZeroModelClock X d δ R T p)) p else fun _ => 1

private theorem stronglyAdapted_hpZeroModelObservation {X : Process Ω (ι → ℝ)}
    {d : ι → Process Ω ℝ} (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hda : ∀ i, StronglyAdapted F (d i)) (hdc : ∀ i p, Continuous (fun t => d i t p))
    (δ R : ℝ) (T : Time) :
    StronglyAdapted F (hpZeroModelObservation X d δ R T) := by
  classical
  let τ := hpZeroModelClock X d δ R T
  have hτ : IsStoppingTime F (fun p => (τ p : WithTop Time)) :=
    isStoppingTime_hpZeroModelClock hXa hXc hda hdc δ R T
  intro t
  have hE : MeasurableSet[F 0] (hpZeroModelStart X d δ R) :=
    (stronglyAdapted_hpZeroMargin hXa hda hdc δ R 0).measurable measurableSet_Ioi
  have hStop : StronglyMeasurable[F t] (fun p => X (min t (τ p)) p) := by
    convert (hXa.stoppedProcess hXc hτ) t using 1
    funext p
    exact (ISDE.stoppedProcess_coeTime_apply X τ t p).symm
  unfold hpZeroModelObservation
  exact hStop.ite (F.mono (zero_le : (0 : Time) ≤ t) _ hE) stronglyMeasurable_const

private theorem continuous_hpZeroModelObservation {X : Process Ω (ι → ℝ)}
    {d : ι → Process Ω ℝ} (hXc : ∀ p, Continuous (fun t => X t p))
    (δ R : ℝ) (T : Time) (p : Ω) :
    Continuous (fun t => hpZeroModelObservation X d δ R T t p) := by
  classical
  by_cases hp : p ∈ hpZeroModelStart X d δ R
  · simpa [hpZeroModelObservation, hp, Function.comp_def] using
      (hXc p).comp (continuous_id.min continuous_const)
  · simp [hpZeroModelObservation, hp, continuous_const]

/-- The time cutoff for stopped drift and bracket densities. A clock of
zero gives the identically zero rate, including at the starting time. -/
def hpZeroModelMask (τ : Ω → Time) (r : ℝ) (p : Ω) : ℝ :=
  (Ioc (0 : ℝ) (τ p : ℝ)).indicator (fun _ => (1 : ℝ)) r

theorem hpZeroModelMask_integral (τ : Ω → Time) (K : ℝ → ℝ) (t : Time) (p : Ω) :
    (∫ r in (0 : ℝ)..(t : ℝ), hpZeroModelMask τ r p * K r) =
      ∫ r in (0 : ℝ)..((min t (τ p) : Time) : ℝ), K r := by
  have he : (fun r => hpZeroModelMask τ r p * K r) =
      (Ioc (0 : ℝ) (τ p : ℝ)).indicator K := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (τ p : ℝ) <;> simp [hpZeroModelMask, hr]
  rw [he, intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_of_le (min t (τ p)).coe_nonneg,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc, max_self, NNReal.coe_min, min_comm]

private theorem hpZeroModelMask_integrable (τ : Ω → Time) {K : Time → ℝ}
    (hK : Continuous K) (t : Time) (p : Ω) :
    IntervalIntegrable (fun r => hpZeroModelMask τ r p * K r.toNNReal) volume 0 (t : ℝ) := by
  have he : (fun r => hpZeroModelMask τ r p * K r.toNNReal) =
      (Ioc (0 : ℝ) (τ p : ℝ)).indicator (fun r => K r.toNNReal) := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (τ p : ℝ) <;> simp [hpZeroModelMask, hr]
  rw [he, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp ((hK.comp continuous_real_toNNReal).intervalIntegrable _ _)).indicator
    measurableSet_Ioc

theorem hpZeroModelObservation_eq_of_mask_ne_zero (X : Process Ω (ι → ℝ)) (d : ι → Process Ω ℝ)
    (δ R : ℝ) (T : Time) (p : Ω) (r : ℝ)
    (h : hpZeroModelMask (hpZeroModelClock X d δ R T) r p ≠ 0) :
    hpZeroModelObservation X d δ R T r.toNNReal p = X r.toNNReal p := by
  have hm : r ∈ Ioc (0 : ℝ) (hpZeroModelClock X d δ R T p : ℝ) := by
    contrapose! h
    simp [hpZeroModelMask, h]
  have hp : p ∈ hpZeroModelStart X d δ R := by
    by_contra hp
    have h0 := hpZeroModelClock_eq_zero (T := T) hp
    exact (not_le_of_gt hm.1) (by simpa [h0] using hm.2)
  have ht := Real.toNNReal_le_iff_le_coe.mpr hm.2
  simp [hpZeroModelObservation, hp, min_eq_left ht]

private theorem norm_hpZeroModelMask_mul_le (τ : Ω → Time) (K : Process Ω ℝ)
    (C : ℝ≥0) (hK : ∀ p t, 0 < t → t ≤ τ p → ‖K t p‖ ≤ (C : ℝ)) (p : Ω) (r : ℝ) :
    ‖hpZeroModelMask τ r p * K r.toNNReal p‖ ≤ (C : ℝ) := by
  by_cases hr : r ∈ Ioc (0 : ℝ) (τ p : ℝ)
  · simpa [hpZeroModelMask, hr] using hK p r.toNNReal (Real.toNNReal_pos.mpr hr.1)
      (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  · simp [hpZeroModelMask, hr, C.coe_nonneg]

variable [IsProbabilityMeasure P]

/-- The bounded model required for the reciprocal Itô formula with
diagonal covariance `c * Xᵢ²`, made from the stopped zero martingales
and their compensated products on the given probability space and filtration. -/
theorem exists_boundedZeroModel_of_diagonalSquareRate
    (c : ℝ≥0) {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hda : ∀ i, StronglyAdapted F (d i)) (hdc : ∀ i p, Continuous (fun t => d i t p))
    (hM : ∀ i, isLocalMartingale P F (hpZeroContinuousNoise X d i))
    (hC : ∀ i j, isLocalMartingale P F (fun t p =>
      hpZeroContinuousNoise X d i t p * hpZeroContinuousNoise X d j t p -
        diagonalSquareBracket c X i j t p))
    (δ : ℝ) (hδ : δ ≤ 1) (R : ℝ≥0) (hR : (1 : ℝ) ≤ R) (T : Time) :
    let τ := hpZeroModelClock X d δ R T
    let U := hpZeroModelObservation X d δ R T
    ∃ D : BoundedContinuousSemimartingale F P U,
      StronglyAdapted F U ∧ (∀ p, Continuous (fun t => U t p)) ∧
      (∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p)) ∧
      (∀ p t i, δ ≤ ‖U t p i‖ ∧ ‖U t p i‖ ≤ (R : ℝ)) ∧
      (∀ p r i, D.drift i r p = hpZeroModelMask τ r p * d i r.toNNReal p) ∧
      (∀ p r i j, D.covariance i j r p = hpZeroModelMask τ r p *
        diagonalSquareRate c U i j r.toNNReal p) := by
  intro τ U
  have hτ : IsStoppingTime F (fun p => (τ p : WithTop Time)) :=
    isStoppingTime_hpZeroModelClock hXa hXc hda hdc δ R T
  let M := hpZeroContinuousNoise X d
  let B := diagonalSquareBracket c X
  let q := diagonalSquareRate c X
  let M₀ (i : ι) (t : Time) (p : Ω) := M i (min t (τ p)) p
  have hb (p : Ω) (t : Time) (ht : t ≤ τ p) (i : ι) : ‖M i t p‖ ≤ (R : ℝ) := by
    by_cases hp : p ∈ hpZeroModelStart X d δ R
    · exact (hpZeroModelBounds hXc hdc hp ht i).2.2.2
    · have h0 := hpZeroModelClock_eq_zero (T := T) hp
      have hT : t ≤ 0 := ht.trans_eq h0
      have he : t = 0 := le_antisymm hT zero_le
      simp [M, he, R.coe_nonneg]
  have hbD (p : Ω) (t : Time) (h₀ : 0 < t) (ht : t ≤ τ p) :
      ∀ i, ‖X t p i‖ ≤ (R : ℝ) ∧ ‖d i t p‖ ≤ (R : ℝ) := by
    have hp : p ∈ hpZeroModelStart X d δ R := by
      by_contra hp
      have h0 := hpZeroModelClock_eq_zero (T := T) hp
      exact (not_le_of_gt h₀) (ht.trans_eq h0)
    intro i
    exact ⟨(hpZeroModelBounds hXc hdc hp ht i).2.1, (hpZeroModelBounds hXc hdc hp ht i).2.2.1⟩
  have hbQ (p : Ω) (t : Time) (h₀ : 0 < t) (ht : t ≤ τ p) (i j : ι) :
      ‖q i j t p‖ ≤ (c * R ^ 2 : ℝ≥0) := by
    by_cases hij : i = j
    · have hb' := (hbD p t h₀ ht i).1
      simpa only [q, diagonalSquareRate, hij, ite_true, norm_mul, norm_pow,
        Real.norm_of_nonneg c.coe_nonneg, NNReal.coe_mul, NNReal.coe_pow] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb' 2) c.coe_nonneg
    · simpa [q, diagonalSquareRate, hij] using
        mul_nonneg c.coe_nonneg (sq_nonneg (R : ℝ))
  have hCBound (p : Ω) (t : Time) (ht : t ≤ τ p) (i j : ι) :
      ‖B i j t p‖ ≤ (c * R ^ 2 : ℝ≥0) * (T : ℝ) := by
    have htT := ht.trans (boundedClosedExitTime_le (hpZeroMargin X d δ R) T p)
    have hf : ∀ r ∈ uIoc (0 : ℝ) (t : ℝ), ‖q i j r.toNNReal p‖ ≤ (c * R ^ 2 : ℝ≥0) := by
      intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      exact hbQ p r.toNNReal (Real.toNNReal_pos.mpr hr.1)
        ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht) i j
    have hB := intervalIntegral.norm_integral_le_of_norm_le_const hf
    simp only [sub_zero, abs_of_nonneg t.coe_nonneg] at hB
    exact hB.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) (NNReal.coe_nonneg _))
  have hMa (i : ι) := stronglyAdapted_hpZeroContinuousNoise hXa hda hdc i
  have hMc (i : ι) := continuous_hpZeroContinuousNoise hXc hdc i
  have hM₀ (i : ι) : Martingale (M₀ i) F P := by
    have h := martingale_stoppedLocal_of_uniformBound (hMa i) (hMc i) (hM i) hτ (R : ℝ)
      (fun p t ht => hb p t (WithTop.coe_le_coe.mp ht) i)
    convert h using 1
    funext t p
    exact (ISDE.stoppedProcess_coeTime_apply (M i) τ t p).symm
  have hC₀ (i j : ι) : Martingale (fun t p => M₀ i t p * M₀ j t p - B i j (min t (τ p)) p) F P := by
    have hBa := stronglyAdapted_diagonalSquareBracket c hXa hXc i j
    have hBc := continuous_diagonalSquareBracket c hXc i j
    have h := martingale_stoppedLocal_of_uniformBound (((hMa i).mul (hMa j)).sub hBa)
      (fun p => ((hMc i p).mul (hMc j p)).sub (hBc p)) (hC i j) hτ
      ((R : ℝ) * R + (c * R ^ 2 : ℝ≥0) * (T : ℝ)) ?_
    · convert h using 1
      funext t p
      rw [ISDE.stoppedProcess_coeTime_apply]
      rfl
    · intro p t ht
      have ht' := WithTop.coe_le_coe.mp ht
      exact (norm_sub_le _ _).trans
        (add_le_add ((norm_mul _ _).trans_le
          (mul_le_mul (hb p t ht' i) (hb p t ht' j) (norm_nonneg _) R.coe_nonneg))
          (hCBound p t ht' i j))
  have hUI (p : Ω) : ∀ t i, U t p i = U 0 p i + (M₀ i t p - M₀ i 0 p) +
      ∫ r in (0 : ℝ)..(t : ℝ), hpZeroModelMask τ r p * d i r.toNNReal p := by
    intro t i
    rw [hpZeroModelMask_integral]
    by_cases hp : p ∈ hpZeroModelStart X d δ R
    · simp only [U, hpZeroModelObservation, hp, ite_true, M₀, M, τ,
        min_eq_left (zero_le : (0 : Time) ≤ hpZeroModelClock X d δ R T p),
        hpZeroContinuousNoise_zero]
      unfold hpZeroContinuousNoise timeIntegral
      ring
    · have h0 := hpZeroModelClock_eq_zero (T := T) hp
      simp [U, τ, hpZeroModelObservation, hp, M₀, M, h0]
  let D : BoundedContinuousSemimartingale F P U := {
    noise := M₀
    drift := fun i r p => hpZeroModelMask τ r p * d i r.toNNReal p
    covariance := fun i j r p => hpZeroModelMask τ r p * q i j r.toNNReal p
    noiseBound := fun _ => R
    driftBound := fun _ => R
    covarianceBound := fun _ _ => c * R ^ 2
    noise_martingale := hM₀
    noise_continuous := fun i => ae_of_all _ fun p =>
      (hMc i p).comp (continuous_id.min continuous_const)
    noise_bounded := fun i t p => hb p _ (min_le_right _ _) i
    drift_integrable := fun i p t => hpZeroModelMask_integrable τ (hdc i p) t p
    drift_bounded := fun i p r _ =>
      norm_hpZeroModelMask_mul_le τ (d i) R (fun p t h₀ ht => (hbD p t h₀ ht i).2) p r
    covariance_integrable := fun i j p t =>
      hpZeroModelMask_integrable τ (continuous_diagonalSquareRate c hXc i j p) t p
    covariance_bounded := fun i j p r _ =>
      norm_hpZeroModelMask_mul_le τ (q i j) (c * R ^ 2) (fun p t h₀ ht => hbQ p t h₀ ht i j) p r
    product_martingale := fun i j => by
      convert hC₀ i j using 1
      funext t p
      rw [hpZeroModelMask_integral]
      rfl
    equation := ae_of_all _ hUI }
  have hUa := stronglyAdapted_hpZeroModelObservation hXa hXc hda hdc δ R T
  refine ⟨D, hUa, continuous_hpZeroModelObservation hXc δ R T,
    stronglyAdapted_vectorItoDriftPrimitive_of_equation D hUa hUI, ?_, fun _ _ _ => rfl, ?_⟩
  · intro p t i
    by_cases hp : p ∈ hpZeroModelStart X d δ R
    · simpa only [U, hpZeroModelObservation, hp, ite_true] using
        And.intro (hpZeroModelBounds hXc hdc hp (min_le_right t (τ p)) i).1
          (hpZeroModelBounds hXc hdc hp (min_le_right t (τ p)) i).2.1
    · simp [U, hpZeroModelObservation, hp, hδ, hR]
  · intro p r i j
    by_cases h : hpZeroModelMask τ r p = 0
    · simp [D, h]
    · change hpZeroModelMask τ r p * diagonalSquareRate c X i j r.toNNReal p =
        hpZeroModelMask τ r p * diagonalSquareRate c U i j r.toNNReal p
      have hU := hpZeroModelObservation_eq_of_mask_ne_zero X d δ R T p r h
      simpa only [U, diagonalSquareRate, hU]

/-- The bounded model for the Hua–Pickrell zeros with covariance `2 * Xᵢ²`. -/
theorem exists_hpZeroBoundedModel {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hda : ∀ i, StronglyAdapted F (d i)) (hdc : ∀ i p, Continuous (fun t => d i t p))
    (hM : ∀ i, isLocalMartingale P F (hpZeroContinuousNoise X d i))
    (hC : ∀ i j, isLocalMartingale P F (fun t p =>
      hpZeroContinuousNoise X d i t p * hpZeroContinuousNoise X d j t p -
        hpZeroContinuousBracket X i j t p))
    (δ : ℝ) (hδ : δ ≤ 1) (R : ℝ≥0) (hR : (1 : ℝ) ≤ R) (T : Time) :
    let τ := hpZeroModelClock X d δ R T
    let U := hpZeroModelObservation X d δ R T
    ∃ D : BoundedContinuousSemimartingale F P U,
      StronglyAdapted F U ∧ (∀ p, Continuous (fun t => U t p)) ∧
      (∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p)) ∧
      (∀ p t i, δ ≤ ‖U t p i‖ ∧ ‖U t p i‖ ≤ (R : ℝ)) ∧
      (∀ p r i, D.drift i r p = hpZeroModelMask τ r p * d i r.toNNReal p) ∧
      (∀ p r i j, D.covariance i j r p = hpZeroModelMask τ r p *
        hpZeroContinuousRate U i j r.toNNReal p) :=
  exists_boundedZeroModel_of_diagonalSquareRate 2 hXa hXc hda hdc hM hC δ hδ R hR T


/-- The growing chart size, and the inverse of this size as lower cutoff. -/
def hpZeroModelSize (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

theorem hpZeroModelSize_one_le (n : ℕ) : (1 : ℝ) ≤ hpZeroModelSize n := by
  simp only [hpZeroModelSize, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem hpZeroModelSize_inv_pos (n : ℕ) : 0 < ((hpZeroModelSize n : ℝ)⁻¹) :=
  inv_pos.mpr (zero_lt_one.trans_le (hpZeroModelSize_one_le n))

theorem hpZeroModelObservation_eq_on_start {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (δ R : ℝ) (T : Time) (p : Ω) (t : Time) :
    hpZeroModelClock X d δ R T p ≠ 0 →
      hpZeroModelObservation X d δ R T t p = X (min t (hpZeroModelClock X d δ R T p)) p := by
  intro h
  have hp : p ∈ hpZeroModelStart X d δ R :=
    not_not.mp (fun hp => h (hpZeroModelClock_eq_zero hp))
  simp [hpZeroModelObservation, hp]

/-- Positive root distance and boundedness of the continuous quantities on
each compact time interval imply exhaustion by the growing charts. -/
theorem tendsto_hpZeroModelClock_atTop {X : Process Ω (ι → ℝ)} {d : ι → Process Ω ℝ}
    (hXc : ∀ p, Continuous (fun t => X t p))
    (hdc : ∀ i p, Continuous (fun t => d i t p))
    (p : Ω) (hX : ∀ t i, X t p i ≠ 0) :
    Tendsto (fun n : ℕ => hpZeroModelClock X d ((hpZeroModelSize n : ℝ)⁻¹)
      (hpZeroModelSize n) n p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro T
  let S := T + 1
  have hNon : (Icc (0 : Time) S).Nonempty := ⟨0, le_rfl, zero_le⟩
  have hf (i : ι) : ∀ᶠ n : ℕ in atTop, ∀ t ≤ S,
      ((hpZeroModelSize n : ℝ)⁻¹) < ‖X t p i‖ ∧
      ‖X t p i‖ < (hpZeroModelSize n : ℝ) ∧ ‖d i t p‖ < (hpZeroModelSize n : ℝ) ∧
      ‖hpZeroContinuousNoise X d i t p‖ < (hpZeroModelSize n : ℝ) := by
    let R (t : Time) := max ‖X t p i‖ (max ‖d i t p‖ ‖hpZeroContinuousNoise X d i t p‖)
    have hc : Continuous (fun t => ‖X t p i‖) := ((continuous_apply i).comp (hXc p)).norm
    have hRc : Continuous R := hc.max ((hdc i p).norm.max (continuous_hpZeroContinuousNoise hXc hdc i p).norm)
    obtain ⟨v, _, hRv⟩ := isCompact_Icc.exists_isMaxOn hNon hRc.continuousOn
    obtain ⟨w, _, hw⟩ := isCompact_Icc.exists_isMinOn hNon hc.continuousOn
    have hwpos : 0 < ‖X w p i‖ := norm_pos_iff.mpr (hX w i)
    obtain ⟨k, hk⟩ := exists_nat_gt (max (R v) ‖X w p i‖⁻¹)
    filter_upwards [eventually_ge_atTop k] with n hn t ht
    have hN : (k : ℝ) ≤ (hpZeroModelSize n : ℝ) := by
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simp only [hpZeroModelSize, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      linarith
    have hR := (hRv ⟨zero_le, ht⟩).trans_lt (((le_max_left _ _).trans_lt hk).trans_le hN)
    have hInv : ((hpZeroModelSize n : ℝ)⁻¹) < ‖X w p i‖ :=
      (inv_lt_comm₀ (zero_lt_one.trans_le (hpZeroModelSize_one_le n)) hwpos).2
        (((le_max_right _ _).trans_lt hk).trans_le hN)
    exact ⟨hInv.trans_le (hw ⟨zero_le, ht⟩), (le_max_left _ _).trans_lt hR,
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR,
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR⟩
  obtain ⟨k, hk⟩ := exists_nat_ge S
  filter_upwards [eventually_ge_atTop k, Filter.eventually_all.mpr hf] with n hn ha
  have hSn : S ≤ (n : Time) := hk.trans (by exact_mod_cast hn)
  have hSclock : hpZeroModelClock X d ((hpZeroModelSize n : ℝ)⁻¹) (hpZeroModelSize n) S p = S :=
    boundedClosedExitTime_eq_cap_of_positive _ S p (continuous_hpZeroMargin hXc hdc _ _ p)
      (fun t ht => hpZeroMargin_pos_iff.mpr (fun i => ha i t ht))
  have he := boundedClosedExitTime_prefix
    (hpZeroMargin X d ((hpZeroModelSize n : ℝ)⁻¹) (hpZeroModelSize n)) S (n : Time) hSn p
  rw [← hpZeroModelClock, hSclock] at he
  change S = min S (hpZeroModelClock X d ((hpZeroModelSize n : ℝ)⁻¹) (hpZeroModelSize n) n p) at he
  exact (le_self_add : T ≤ T + 1).trans (he.le.trans (min_le_right _ _))

end GLNSpde
