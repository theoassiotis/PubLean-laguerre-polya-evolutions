module

public import LaguerrePolyaEvolutions.SignedCoordinateMartingales
public import LaguerrePolyaEvolutions.MartingaleFiniteVariationProduct

/-! Square-compensator assembly for the trace coordinate in Lemma 2.4,
arXiv:2611.08073v1. The generic bounded theorem states all localization
premises explicitly and uses only real martingale operations and ordinary
time integration on the original filtration. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft
open scoped NNReal

namespace LaguerrePolyaEvolutions

private lemma bounded_time_integrable (f : Time → ℝ) (hf : StronglyMeasurable f)
    {B : ℝ} (hbound : ∀ r, ‖f r‖ ≤ B) (t : Time) :
    IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume 0 t := by
  rw [intervalIntegrable_iff, uIoc_of_le t.coe_nonneg]
  exact Integrable.of_bound (hf.comp_measurable continuous_real_toNNReal.measurable).aestronglyMeasurable
    B (Eventually.of_forall fun r => hbound r.toNNReal)

/-- Bounded square-bracket transport for `X = Z + M + A`, `A = ∫b`.
The final premise is the ordinary primitive-square identity; for a stopped
continuous original density it is `stopped_integral_primitive_sq`.
No Brownian representation or new Itô formula is assumed. -/
lemma martingale_squareCompensator_of_finiteVariation
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M b V X : Process Ω ℝ} {Z : Ω → ℝ}
    (hM : Martingale M F P) (hSq : Martingale (fun t ω => M t ω ^ 2 - V t ω) F P)
    (hbp : IsStronglyProgressive F b) (hMc : ∀ ω, Continuous (fun r => M r ω))
    (hZ : StronglyMeasurable[F 0] Z) {B C D : ℝ} (hB : 0 ≤ B)
    (hbB : ∀ t ω, ‖b t ω‖ ≤ B) (hMC : ∀ t ω, ‖M t ω‖ ≤ C)
    (hZD : ∀ ω, ‖Z ω‖ ≤ D)
    (hAc : ∀ ω, Continuous (fun t => timeIntegral (fun r => b r ω) t))
    (hX : ∀ t ω, X t ω = Z ω + M t ω + timeIntegral (fun r => b r ω) t)
    (hAsq : ∀ t ω, (timeIntegral (fun r => b r ω) t)^2 =
      2 * timeIntegral (fun r => b r ω * timeIntegral (fun q => b q ω) r) t) :
    Martingale (fun t ω => X t ω ^ 2 - Z ω ^ 2 -
      timeIntegral (fun r => 2 * b r ω * X r ω) t - V t ω) F P := by
  have hZM := martingale_mul_initial hM Z hZ hZD
  have hAM := martingale_finiteVariationProduct hM hbp hMc hB hbB hMC
  have hsum := (hSq.add (Martingale.smul 2 hZM)).add (Martingale.smul 2 hAM)
  have hbj := stronglyMeasurable_process_of_progressive hbp
  have hint (t : Time) (ω : Ω) :
      timeIntegral (fun r => b r ω * X r ω) t =
        Z ω * timeIntegral (fun r => b r ω) t +
          timeIntegral (fun r => b r ω * M r ω) t +
          timeIntegral (fun r => b r ω * timeIntegral (fun q => b q ω) r) t := by
    have hbs : StronglyMeasurable (fun r => b r ω) :=
      hbj.comp_measurable (measurable_id.prodMk measurable_const)
    have hi := bounded_time_integrable (fun r => b r ω) hbs (fun r => hbB r ω) t
    have hiZ := hi.const_mul (Z ω)
    have hiM := hi.mul_continuousOn ((hMc ω).comp continuous_real_toNNReal).continuousOn
    have hiA := hi.mul_continuousOn ((hAc ω).comp continuous_real_toNNReal).continuousOn
    have he : (fun r : ℝ => b r.toNNReal ω * X r.toNNReal ω) =
        (fun r => Z ω * b r.toNNReal ω + b r.toNNReal ω * M r.toNNReal ω +
          b r.toNNReal ω * timeIntegral (fun q => b q ω) r.toNNReal) := by
      funext r
      rw [hX]
      ring
    unfold timeIntegral
    rw [he, intervalIntegral.integral_add (f := fun r => Z ω * b r.toNNReal ω + b r.toNNReal ω * M r.toNNReal ω)
      (g := fun r => b r.toNNReal ω * timeIntegral (fun q => b q ω) r.toNNReal)
      (hiZ.add hiM) hiA,
      intervalIntegral.integral_add (f := fun r => Z ω * b r.toNNReal ω)
        (g := fun r => b r.toNNReal ω * M r.toNNReal ω) hiZ hiM,
      intervalIntegral.integral_const_mul]
    rfl
  have heq : (fun t ω => X t ω ^ 2 - Z ω ^ 2 -
      timeIntegral (fun r => 2 * b r ω * X r ω) t - V t ω) =
      ((fun t ω => M t ω ^ 2 - V t ω) + (2 : ℝ) • (fun t ω => Z ω * M t ω)) +
        (2 : ℝ) • finiteVariationProduct b M := by
    funext t ω
    have hi2 : timeIntegral (fun r => 2 * b r ω * X r ω) t =
        2 * timeIntegral (fun r => b r ω * X r ω) t := by
      simp only [timeIntegral, mul_assoc, intervalIntegral.integral_const_mul]
    rw [hi2, hint, hX]
    have ha := hAsq t ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, finiteVariationProduct]
    nlinarith [ha]
  rw [heq]
  exact hsum

/-- The predicted trace-square drift, equal to `2Γ·2(b−aΓ)+2δ`. -/
def signedGammaSquareDrift (a b : ℝ) (g : E) : ℝ :=
  4 * signedGamma g * (b - a * signedGamma g) + 2 * signedDelta g

def signedGammaSquareResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (t : Time) (ω : Ω) : ℝ :=
  signedGamma (X ω t)^2 - signedGamma (X ω 0)^2 -
    timeIntegral (fun r => signedGammaSquareDrift a b (X ω r)) t

def signedDeltaDrift (a : ℝ) (g : E) : ℝ := 2 + 2 * signedGamma g ^ 2 - 4 * a * signedDelta g

def signedDeltaResidual {Ω : Type} (a _b : ℝ) (X : Ω → Path E) (t : Time) (ω : Ω) : ℝ :=
  signedDelta (X ω t) - signedDelta (X ω 0) - timeIntegral (fun r => signedDeltaDrift a (X ω r)) t

@[fun_prop] lemma continuous_signedGammaSquareDrift (a b : ℝ) : Continuous (signedGammaSquareDrift a b) := by
  exact ((continuous_signedGamma.const_mul 4).mul
    (continuous_const.sub (continuous_signedGamma.const_mul a))).add
      (continuous_signedDelta.const_mul 2)

@[fun_prop] lemma continuous_signedDeltaDrift (a : ℝ) : Continuous (signedDeltaDrift a) := by
  exact (continuous_const.add ((continuous_signedGamma.pow 2).const_mul 2)).sub
    (continuous_signedDelta.const_mul (4*a))

lemma signedDeltaDrift_eq (a b : ℝ) (g : E) :
    signedDeltaDrift a g = signedGammaSquareDrift a b g - signedSecondJetDrift a b g := by
  unfold signedDeltaDrift signedGammaSquareDrift signedSecondJetDrift signedSecondJet
  ring

/-- Once a trace-square martingale is available, the second-jet subtraction has
exactly the `Δ` drift of (26). This is a deterministic identity of residuals. -/
lemma signedDeltaResidual_eq_sub {Ω : Type} (a b : ℝ) (X : Ω → Path E) (t : Time) (ω : Ω) :
    signedDeltaResidual a b X t ω = signedGammaSquareResidual a b X t ω -
      signedSecondJetResidual a b X t ω := by
  have h1 := ((continuous_signedGammaSquareDrift a b).comp (X ω).continuous).comp continuous_real_toNNReal
  have h2 := ((continuous_signedSecondJetDrift a b).comp (X ω).continuous).comp continuous_real_toNNReal
  unfold signedDeltaResidual signedGammaSquareResidual signedSecondJetResidual signedSecondJet
  simp_rw [signedDeltaDrift_eq a b]
  rw [timeIntegral, intervalIntegral.integral_sub (f := fun r => signedGammaSquareDrift a b (X ω r.toNNReal))
    (g := fun r => signedSecondJetDrift a b (X ω r.toNNReal)) (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t)]
  simp only [timeIntegral]
  ring

/-- Exact trace-square martingale on a bounded realization where the trace
martingale and its square compensator are true martingales. The passage from
local martingales to such common bounded stopping data remains explicit. -/
lemma signedGammaSquareResidual_martingale_of_bounded
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (hM : Martingale (signedGammaResidual a b X) F (P : Measure Ω))
    (hSq : Martingale (fun t ω => signedGammaResidual a b X t ω ^ 2 -
      timeIntegral (fun r => 2 * signedDelta (X ω r)) t) F (P : Measure Ω))
    {B C D : ℝ} (hB : 0 ≤ B)
    (hbB : ∀ t ω, ‖signedGammaDrift a b (X ω t)‖ ≤ B)
    (hMC : ∀ t ω, ‖signedGammaResidual a b X t ω‖ ≤ C)
    (hZD : ∀ ω, ‖signedGamma (X ω 0)‖ ≤ D) :
    Martingale (signedGammaSquareResidual a b X) F (P : Measure Ω) := by
  have hXa (t : Time) : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX.2.2.1 t
  have hba : StronglyAdapted F (fun t ω => signedGammaDrift a b (X ω t)) :=
    fun t => ((continuous_signedGammaDrift a b).measurable.comp (hXa t)).stronglyMeasurable
  have hbc (ω : Ω) : Continuous (fun t => signedGammaDrift a b (X ω t)) :=
    (continuous_signedGammaDrift a b).comp (X ω).continuous
  have hbp := hba.isStronglyProgressive_of_continuous hbc
  have hz : StronglyMeasurable[F 0] (fun ω => signedGamma (X ω 0)) :=
    (continuous_signedGamma.measurable.comp (hXa 0)).stronglyMeasurable
  have hA (ω : Ω) : Continuous (fun t => timeIntegral (fun r => signedGammaDrift a b (X ω r)) t) := by
    have he : (fun t => timeIntegral (fun r => signedGammaDrift a b (X ω r)) t) =
        (fun t => signedGamma (X ω t) - signedGamma (X ω 0) - signedGammaResidual a b X t ω) := by
      funext t
      unfold signedGammaResidual
      ring
    rw [he]
    exact ((continuous_signedGamma.comp (X ω).continuous).sub continuous_const).sub
      (continuous_signedGammaResidual a b X ω)
  have hdecomp (t : Time) (ω : Ω) : signedGamma (X ω t) = signedGamma (X ω 0) +
      signedGammaResidual a b X t ω + timeIntegral (fun r => signedGammaDrift a b (X ω r)) t := by
    unfold signedGammaResidual
    ring
  have hAsq (t : Time) (ω : Ω) :
      (timeIntegral (fun r => signedGammaDrift a b (X ω r)) t)^2 =
        2 * timeIntegral (fun r => signedGammaDrift a b (X ω r) *
          timeIntegral (fun q => signedGammaDrift a b (X ω q)) r) t := by
    let f : ℝ → ℝ := fun r => signedGammaDrift a b (X ω r.toNNReal)
    have hf : Continuous f := (hbc ω).comp continuous_real_toNNReal
    change (∫ r in (0 : ℝ)..(t : ℝ), f r)^2 =
      2 * ∫ r in (0 : ℝ)..(t : ℝ), f r * timeIntegral (fun q => signedGammaDrift a b (X ω q)) r.toNNReal
    rw [integral_primitive_sq f hf]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    change (∫ q in (0 : ℝ)..r, f q) * f r = f r * (∫ q in (0 : ℝ)..(r.toNNReal : ℝ), f q)
    rw [Real.coe_toNNReal _ hr.1]
    exact mul_comm _ _
  have hg := martingale_squareCompensator_of_finiteVariation hM hSq hbp
    (continuous_signedGammaResidual a b X) hz hB hbB hMC hZD hA hdecomp hAsq
  have hcoef (g : E) : signedGammaSquareDrift a b g =
      2 * signedGammaDrift a b g * signedGamma g + 2 * signedDelta g := by
    unfold signedGammaSquareDrift signedGammaDrift
    ring
  have hI (t : Time) (ω : Ω) : timeIntegral (fun r => signedGammaSquareDrift a b (X ω r)) t =
      timeIntegral (fun r => 2 * signedGammaDrift a b (X ω r) * signedGamma (X ω r)) t +
        timeIntegral (fun r => 2 * signedDelta (X ω r)) t := by
    have h1 := (((hbc ω).const_mul 2).mul (continuous_signedGamma.comp (X ω).continuous)).comp continuous_real_toNNReal
    have h2 := ((continuous_signedDelta.comp (X ω).continuous).const_mul 2).comp continuous_real_toNNReal
    unfold timeIntegral
    simp_rw [hcoef]
    exact intervalIntegral.integral_add (f := fun r => 2 * signedGammaDrift a b (X ω r.toNNReal) * signedGamma (X ω r.toNNReal))
      (g := fun r => 2 * signedDelta (X ω r.toNNReal)) (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t)
  have heq : signedGammaSquareResidual a b X =
      (fun t ω => signedGamma (X ω t)^2 - signedGamma (X ω 0)^2 -
        timeIntegral (fun r => 2 * signedGammaDrift a b (X ω r) * signedGamma (X ω r)) t -
          timeIntegral (fun r => 2 * signedDelta (X ω r)) t) := by
    funext t ω
    rw [signedGammaSquareResidual, hI]
    ring
  rw [heq]
  exact hg

/-- Subtracting the real second-jet martingale from the trace-square martingale
produces the exact square-mass drift residual. -/
lemma signedDeltaResidual_martingale_of_square
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {X : Ω → Path E} {a b : ℝ}
    (hSq : Martingale (signedGammaSquareResidual a b X) F P)
    (hJ : Martingale (signedSecondJetResidual a b X) F P) :
    Martingale (signedDeltaResidual a b X) F P := by
  have h := hSq.sub hJ
  have heq : signedDeltaResidual a b X =
      (fun t ω => signedGammaSquareResidual a b X t ω - signedSecondJetResidual a b X t ω) := by
    funext t ω
    exact signedDeltaResidual_eq_sub a b X t ω
  rw [heq]
  simpa only [Pi.sub_def] using h

/-- Two continuous zero-start local martingales admit a common amplitude
localization, so subtraction preserves the original-filtration local property. -/
lemma isLocalMartingale_sub_of_continuous_zero
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M N : Process Ω ℝ}
    (hMa : StronglyAdapted F M) (hNa : StronglyAdapted F N)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (hNc : ∀ ω, Continuous (fun t => N t ω))
    (hM0 : ∀ ω, M 0 ω = 0) (hN0 : ∀ ω, N 0 ω = 0)
    (hM : isLocalMartingale P F M) (hN : isLocalMartingale P F N) :
    isLocalMartingale P F (fun t ω => M t ω - N t ω) := by
  let A (ω : Ω) : Path ℝ := ⟨fun t => |M t ω| + |N t ω|, (hMc ω).abs.add (hNc ω).abs⟩
  let τ (n : ℕ) (ω : Ω) : WithTop Time := amplitudeExit (A ω) n
  have hτ (n : ℕ) : IsStoppingTime F (τ n) :=
    isStoppingTime_amplitudeExit A (fun t => by
      let : MeasurableSpace Ω := F t
      simpa only [A, ContinuousMap.coe_mk, Real.norm_eq_abs, Pi.add_def] using
        (hMa t).measurable.norm.add (hNa t).measurable.norm) n
  have hb (n : ℕ) (ω : Ω) (t : Time) (ht : (t : WithTop Time) ≤ τ n ω) :
      |M t ω| + |N t ω| ≤ (n : ℝ) := by
    have ht' : t ≤ amplitudeExit (A ω) n := WithTop.coe_le_coe.mp ht
    by_cases hpos : 0 < amplitudeExit (A ω) n
    · have h := amplitudeExit_through (A ω) n hpos ht'
      have hn : 0 ≤ |M t ω| + |N t ω| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      simpa only [A, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_of_nonneg hn] using h
    · have hz : t = 0 := eq_zero_of_nonpos (ht'.trans (le_of_not_gt hpos))
      simp only [hz, hM0, hN0, abs_zero, add_zero]
      exact Nat.cast_nonneg n
  refine ⟨τ, hτ, Eventually.of_forall (fun ω => ⟨?_, ?_⟩), ?_⟩
  · intro n k hnk
    exact WithTop.coe_le_coe.mpr (amplitudeExit_mono (A ω) hnk)
  · intro k
    exact (amplitudeExit_eventually_ge (A ω) k).mono fun n hn => WithTop.coe_le_coe.mpr hn
  · intro n
    have hm := martingale_stoppedLocal_of_uniformBound hMa hMc hM (hτ n) n (fun ω t ht =>
      (by simpa only [Real.norm_eq_abs] using
        (le_add_of_nonneg_right (abs_nonneg (N t ω))).trans (hb n ω t ht)))
    have hn := martingale_stoppedLocal_of_uniformBound hNa hNc hN (hτ n) n (fun ω t ht =>
      (by simpa only [Real.norm_eq_abs] using
        (le_add_of_nonneg_left (abs_nonneg (M t ω))).trans (hb n ω t ht)))
    convert hm.sub hn using 1
    funext t ω
    rfl

lemma coordinateResidual_stronglyAdapted
    {Ω : Type} [m : MeasurableSpace Ω] {F : Filtration Time m} {X : Ω → Path E}
    (hXa : ∀ t, @Measurable Ω E (F t) (borel E) (fun ω => X ω t))
    (v d : E → ℝ) (hv : Continuous v) (hd : Continuous d) :
    StronglyAdapted F (fun t ω => v (X ω t) - v (X ω 0) - timeIntegral (fun r => d (X ω r)) t) := by
  have ha (f : E → ℝ) (hf : Continuous f) : StronglyAdapted F (fun t ω => f (X ω t)) := by
    intro t
    have hx : Measurable[F t] (fun ω => X ω t) := by
      rw [BorelSpace.measurable_eq (α := E)]
      exact hXa t
    exact (hf.measurable.comp hx).stronglyMeasurable
  have hda := ha d hd
  have hdp := hda.isStronglyProgressive_of_continuous (fun ω => hd.comp (X ω).continuous)
  intro t
  exact (((ha v hv t).sub ((ha v hv 0).mono (F.mono bot_le))).sub
    (stronglyAdapted_timeIntegral_of_progressive hdp t))

lemma continuous_signedGammaSquareResidual {Ω : Type} (a b : ℝ) (X : Ω → Path E) (ω : Ω) :
    Continuous (fun t => signedGammaSquareResidual a b X t ω) := by
  let p : Path ℝ := ⟨fun r => signedGammaSquareDrift a b (X ω r),
    (continuous_signedGammaSquareDrift a b).comp (X ω).continuous⟩
  have hi : Continuous (fun t : Time => timeIntegral (fun r => p r) t) :=
    (continuous_path_timeIntegral (S := ℝ) (E := ℝ) continuous_id).comp
      ((continuous_const (y := p)).prodMk continuous_id)
  exact (((continuous_signedGamma.comp (X ω).continuous).pow 2).sub continuous_const).sub hi

/-- The square-mass equation follows on the original filtration as soon as the
trace-square local martingale has been established. -/
lemma signedDeltaResidual_isLocalMartingale_of_square
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (hSq : isLocalMartingale (P : Measure Ω) F (signedGammaSquareResidual a b X)) :
    isLocalMartingale (P : Measure Ω) F (signedDeltaResidual a b X) := by
  have haSq : StronglyAdapted F (signedGammaSquareResidual a b X) :=
    coordinateResidual_stronglyAdapted hX.2.2.1 (fun g => signedGamma g ^ 2)
      (signedGammaSquareDrift a b) (continuous_signedGamma.pow 2) (continuous_signedGammaSquareDrift a b)
  have haJ : StronglyAdapted F (signedSecondJetResidual a b X) :=
    coordinateResidual_stronglyAdapted hX.2.2.1 signedSecondJet (signedSecondJetDrift a b)
      continuous_signedSecondJet (continuous_signedSecondJetDrift a b)
  have hs0 (ω : Ω) : signedGammaSquareResidual a b X 0 ω = 0 := by
    simp [signedGammaSquareResidual, timeIntegral]
  have h := isLocalMartingale_sub_of_continuous_zero haSq haJ
    (continuous_signedGammaSquareResidual a b X) (continuous_signedSecondJetResidual a b X)
    hs0 (signedSecondJetResidual_zero a b X) hSq (signedSecondJetResidual_isLocalMartingale hX)
  have heq : signedDeltaResidual a b X =
      (fun t ω => signedGammaSquareResidual a b X t ω - signedSecondJetResidual a b X t ω) := by
    funext t ω
    exact signedDeltaResidual_eq_sub a b X t ω
  rwa [heq]

/-- The stopped time-primitive density at a finite stopping time. -/
def traceCutoffDensity {Ω : Type} (b : Process Ω ℝ) (τ : Ω → Time) (t : Time) (ω : Ω) : ℝ :=
  if t ≤ τ ω then b t ω else 0
/-- A stopping indicator preserves strong progressive measurability. -/
lemma traceCutoffDensity_progressive {Ω : Type} [m : MeasurableSpace Ω] {F : Filtration Time m} {b : Process Ω ℝ}
    (hb : IsStronglyProgressive F b) (τ : Ω → Time) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop Time))) :
    IsStronglyProgressive F (traceCutoffDensity b τ) := by
  classical
  have hm := isStronglyProgressive_min_stopping_time hτ
  intro T
  let : MeasurableSpace Ω := F T
  have hmin : Measurable (fun p : Iic T × Ω => min (p.1 : Time) (τ p.2)) := by
    simpa only [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using (hm T).measurable
  have hs := measurableSet_eq_fun hmin (measurable_subtype_coe.comp measurable_fst)
  have hs' : MeasurableSet {p : Iic T × Ω | (p.1 : Time) ≤ τ p.2} := by
    simpa only [Function.comp_def, min_eq_left_iff] using hs
  have hi : Measurable (fun p : Iic T × Ω => if (p.1 : Time) ≤ τ p.2 then b p.1 p.2 else 0) :=
    Measurable.ite hs' (hb T).measurable measurable_const
  exact hi.stronglyMeasurable

/-- The cutoff density integrates to the primitive at the stopped horizon. -/
lemma timeIntegral_traceCutoffDensity {Ω : Type} (b : Process Ω ℝ) (τ : Ω → Time) (t : Time) (ω : Ω) :
    timeIntegral (fun r => traceCutoffDensity b τ r ω) t = timeIntegral (fun r => b r ω) (min t (τ ω)) := by
  change (∫ r in (0 : ℝ)..(t : ℝ), if r.toNNReal ≤ τ ω then b r.toNNReal ω else 0) =
    ∫ r in (0 : ℝ)..((min t (τ ω) : Time) : ℝ), b r.toNNReal ω
  rw [NNReal.coe_min, ← intervalIntegral.integral_indicator
    (show min (t : ℝ) (τ ω : ℝ) ∈ Icc (0 : ℝ) t from
      ⟨le_min t.coe_nonneg (τ ω).coe_nonneg, min_le_left _ _⟩)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  have he : r.toNNReal ≤ τ ω ↔ r ≤ (τ ω : ℝ) := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
  by_cases h : r ≤ (τ ω : ℝ)
  · have hc : r ≤ min (t : ℝ) (τ ω : ℝ) := le_min hr.2 h
    simp only [he, h, ite_true, Set.indicator_apply, Set.mem_ofPred_eq, hc]
  · have hc : ¬r ≤ min (t : ℝ) (τ ω : ℝ) := fun hn => h (hn.trans (min_le_right _ _))
    simp only [he, h, ite_false, Set.indicator_apply, Set.mem_ofPred_eq, hc]

/-- The exact primitive-square identity for stopped continuous original densities. -/
lemma timeIntegral_traceCutoffDensity_sq {Ω : Type} (b : Process Ω ℝ) (τ : Ω → Time)
    (hbc : ∀ ω, Continuous (fun r => b r ω)) (t : Time) (ω : Ω) :
    (timeIntegral (fun r => traceCutoffDensity b τ r ω) t)^2 =
      2 * timeIntegral (fun r => traceCutoffDensity b τ r ω *
        timeIntegral (fun q => traceCutoffDensity b τ q ω) r) t := by
  let f : ℝ → ℝ := fun r => b r.toNNReal ω
  have hf : Continuous f := (hbc ω).comp continuous_real_toNNReal
  rw [timeIntegral_traceCutoffDensity]
  change (∫ r in (0 : ℝ)..((min t (τ ω) : Time) : ℝ), f r)^2 =
    2 * ∫ r in (0 : ℝ)..(t : ℝ), traceCutoffDensity b τ r.toNNReal ω *
      timeIntegral (fun q => traceCutoffDensity b τ q ω) r.toNNReal
  rw [NNReal.coe_min, stopped_integral_primitive_sq f hf t.coe_nonneg (τ ω).coe_nonneg]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  dsimp only
  rw [timeIntegral_traceCutoffDensity]
  change (∫ q in (0 : ℝ)..min r (τ ω : ℝ), f q) * (if r ≤ (τ ω : ℝ) then f r else 0) =
    traceCutoffDensity b τ r.toNNReal ω * (∫ q in (0 : ℝ)..((min r.toNNReal (τ ω) : Time) : ℝ), f q)
  rw [NNReal.coe_min, Real.coe_toNNReal _ hr.1]
  have he : r.toNNReal ≤ τ ω ↔ r ≤ (τ ω : ℝ) := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
  simp only [traceCutoffDensity, he, f]
  exact mul_comm _ _

end LaguerrePolyaEvolutions
