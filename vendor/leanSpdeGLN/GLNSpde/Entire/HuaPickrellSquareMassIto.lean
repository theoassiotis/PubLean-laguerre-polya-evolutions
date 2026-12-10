import GLNSpde.Entire.HuaPickrellSquareMassNoise
import GLNSpde.Entire.HuaPickrellSquareMassDrift
import GLNSpde.Stochastic.CanonicalScalarIto

/-! The Itô step (70) → (72) for the positive reciprocals, using the
same canonical local integrals as the stopped prefix noise in (73). -/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open LaguerreGeneral.Internal
open scoped BigOperators NNReal Topology

namespace GLNSpde
open Draft

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The coefficient of dB in the pre-removal reciprocal equation (70). -/
def hpReciprocalNoise {Ω : Type} (X : Ω → Path Upsilon) (i : ℕ) (t : Time) (ω : Ω) : ℝ :=
  Real.sqrt 2 * (X ω t).val.1 i

/-- The drift of the quarter-square equation (72), including the
excess term before its elimination. -/
def hpReciprocalQuarterSquareDrift (s : ℂ) (v : Upsilon) (i : ℕ) : ℝ :=
  -(s.re + 1 / 2) * v.val.1 i ^ 2 +
    (∑' j, hpSquaredInteraction (signedParticle v) (.inr i) j) +
    v.val.2.2.1 * v.val.1 i + hpSquareMassExcess v

private def hpQuarterSquare (y : ℝ) : ℝ := y ^ 2 / 4

private theorem deriv_hpQuarterSquare :
    deriv hpQuarterSquare = fun y => y / 2 := by
  funext y
  calc
    deriv hpQuarterSquare y = ((2 : ℕ) : ℝ) * id y ^ (2 - 1) * (1 : ℝ) / 4 :=
      (((hasDerivAt_id y).pow 2).div_const (4 : ℝ)).deriv
    _ = _ := by norm_num; ring

private theorem iteratedDeriv_hpQuarterSquare :
    iteratedDeriv 2 hpQuarterSquare = fun _ => 1 / 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_hpQuarterSquare]
  funext y
  exact ((hasDerivAt_id y).div_const (2 : ℝ)).deriv

/-- The quarter-square noise along one of the positive ranks, with
the original driver of (70). -/
def hpSquareReciprocalNoiseIntegral
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {B : ZeroIndex → Ω → Path ℝ} (hB : isBrownianFamily P F B) (X : Ω → Path Upsilon)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t))
    (i : ℕ) : Time → Ω → ℝ :=
  continuousLocalIto (hB.2.2.1 (.inr i)) F (isBrownianFamily_stronglyAdapted hB (.inr i))
    (isBrownianFamily_increment_indep hB (.inr i))
    (fun t ω => (Real.sqrt 2 / 2) * (X ω t).val.1 i ^ 2)
    (fun t => (((continuous_apply i).comp continuous_subtype_val.fst).measurable.comp
      (hpSquareMassPath_eval_measurable X hXa t)).stronglyMeasurable.pow 2 |>.const_mul _)
    (ae_of_all _ fun ω => (((continuous_apply i).comp continuous_subtype_val.fst).comp
      (X ω).continuous).pow 2 |>.const_mul _)

theorem hpSquarePrefixMartingale_eq_sum_noise
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {B : ZeroIndex → Ω → Path ℝ} (hB : isBrownianFamily P F B) (X : Ω → Path Upsilon)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t))
    (K : ℕ) (T : Time) (ω : Ω) :
    hpSquarePrefixMartingale hB X hXa K T ω =
      ∑ i : Fin K, hpSquareReciprocalNoiseIntegral hB X hXa i.val T ω := rfl

set_option maxHeartbeats 650000 in
/-- The exact positive-coordinate hypothesis in (70), with the
receiving dyadic Itô interpretation, yields (72) simultaneously at all
times. The integrability and resulting driver are explicit. -/
theorem hpReciprocal_quarterSquare_equation
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {B : ZeroIndex → Ω → Path ℝ} (hB : isBrownianFamily P F B) (X : Ω → Path Upsilon)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t))
    (s : ℂ) (i : ℕ)
    (hStrict : ∀ᵐ ω ∂P, ∀ t, 0 < (X ω t).val.1 i)
    (hInt : ∀ᵐ ω ∂P, ∀ T : Time, IntervalIntegrable
      (fun r : ℝ => hpEnhancedReciprocalDrift s (X ω r.toNNReal) (.inr i)) volume 0 (T : ℝ))
    (hSDE : ∀ T : Time, TendstoInMeasure P
      (fun n => itoSum (hpReciprocalNoise X i) (fun t ω => B (.inr i) ω t) T n) atTop
      (fun ω => (X ω T).val.1 i - (X ω 0).val.1 i -
        timeIntegral (fun t => hpEnhancedReciprocalDrift s (X ω t) (.inr i)) T)) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      IntervalIntegrable (fun r : ℝ => hpReciprocalQuarterSquareDrift s (X ω r.toNNReal) i)
        volume 0 (T : ℝ) ∧
      (X ω T).val.1 i ^ 2 / 4 = (X ω 0).val.1 i ^ 2 / 4 +
        hpSquareReciprocalNoiseIntegral hB X hXa i T ω +
        timeIntegral (fun t => hpReciprocalQuarterSquareDrift s (X ω t) i) T := by
  let Y (t : Time) (ω : Ω) := (X ω t).val.1 i
  let a (t : Time) (ω : Ω) := hpEnhancedReciprocalDrift s (X ω t) (.inr i)
  let K := hpReciprocalNoise X i
  let C (t : Time) (ω : Ω) := (Real.sqrt 2 / 2) * Y t ω ^ 2
  have hy : Continuous (fun v : Upsilon => v.val.1 i) :=
    (continuous_apply i).comp continuous_subtype_val.fst
  have hYa : StronglyAdapted F Y :=
    fun t => (hy.measurable.comp (hpSquareMassPath_eval_measurable X hXa t)).stronglyMeasurable
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) :=
    ae_of_all _ fun ω => hy.comp (X ω).continuous
  have hKa : StronglyAdapted F K := fun t => (hYa t).const_mul _
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := hYc.mono fun _ h => h.const_mul _
  have hCa : StronglyAdapted F C := fun t => ((hYa t).pow 2).const_mul _
  have hCc : ∀ᵐ ω ∂P, Continuous (fun t => C t ω) := hYc.mono fun _ h => (h.pow 2).const_mul _
  have ha : ∀ᵐ ω ∂P, ∀ u v : ℝ, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume u v :=
    hInt.mono fun ω h u v => intervalIntegrable_timeExtension (g := fun t => a t ω) h u v
  have hEq (T : Time) :
      (fun ω => Y T ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
        continuousLocalIto (hB.2.2.1 (.inr i)) F (isBrownianFamily_stronglyAdapted hB (.inr i))
          (isBrownianFamily_increment_indep hB (.inr i)) K hKa hKc T := by
    simpa only [Y, a, timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg] using
      (dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 (.inr i)) F
        (isBrownianFamily_stronglyAdapted hB (.inr i))
        (isBrownianFamily_increment_indep hB (.inr i)) K hKa hKc T (hSDE T))
  have hF : ContDiff ℝ 2 hpQuarterSquare := (contDiff_id.pow 2).div_const _
  have hIto := canonical_scalar_ito_C2_continuous (hB.2.2.1 (.inr i)) F
    (isBrownianFamily_stronglyAdapted hB (.inr i)) (isBrownianFamily_increment_indep hB (.inr i))
    Y a K hYa hYc ha hKa hKc hEq hpQuarterSquare hF
  let L (t : Time) (ω : Ω) := deriv hpQuarterSquare (Y t ω) * K t ω
  let hD : Continuous (deriv hpQuarterSquare) := hF.continuous_deriv (by norm_num)
  have hLa : StronglyAdapted F L := fun t => (hD.comp_stronglyMeasurable (hYa t)).mul (hKa t)
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) :=
    (hYc.and hKc).mono fun _ h => (hD.comp h.1).mul h.2
  have hLC : L = C := by
    funext t ω
    simp only [L, C, deriv_hpQuarterSquare]
    change Y t ω / 2 * (Real.sqrt 2 * Y t ω) = _
    ring
  have hI : continuousLocalIto (hB.2.2.1 (.inr i)) F
      (isBrownianFamily_stronglyAdapted hB (.inr i)) (isBrownianFamily_increment_indep hB (.inr i))
      L hLa hLc =
    continuousLocalIto (hB.2.2.1 (.inr i)) F
      (isBrownianFamily_stronglyAdapted hB (.inr i)) (isBrownianFamily_increment_indep hB (.inr i))
      C hCa hCc :=
    MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
       _ _ _ _ _ _ _ _ _ _ hLC
  filter_upwards [hIto, hInt, hYc, hKc, hStrict] with ω hIt hAi hYw hKw hS T
  let A (r : ℝ) := Y r.toNNReal ω / 2 * a r.toNNReal ω
  let Q (r : ℝ) := (K r.toNNReal ω)^2 / 4
  have hA : IntervalIntegrable A volume 0 (T : ℝ) :=
    (hAi T).continuousOn_mul ((hYw.comp continuous_real_toNNReal).div_const _).continuousOn
  have hQ : IntervalIntegrable Q volume 0 (T : ℝ) :=
    (((hKw.comp continuous_real_toNNReal).pow 2).div_const _).intervalIntegrable _ _
  have hAQ (r : ℝ) : A r + Q r = hpReciprocalQuarterSquareDrift s (X ω r.toNNReal) i :=
    hpEnhancedReciprocalDrift_quarterSquare s (X ω r.toNNReal) i (hS _).ne'
  refine ⟨by simpa only [hAQ] using hA.add hQ, ?_⟩
  have he := hIt T
  change hpQuarterSquare (Y T ω) - hpQuarterSquare (Y 0 ω) =
    continuousLocalIto (hB.2.2.1 (.inr i)) F
      (isBrownianFamily_stronglyAdapted hB (.inr i)) (isBrownianFamily_increment_indep hB (.inr i))
      L hLa hLc T ω + _ + _ at he
  rw [hI, deriv_hpQuarterSquare, iteratedDeriv_hpQuarterSquare] at he
  have hcorr : (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
      (1 / 2 : ℝ) * (K r.toNNReal ω)^2) = ∫ r in Ioc (0 : ℝ) (T : ℝ), Q r := by
    simp only [Q, integral_const_mul, integral_div]
    ring
  rw [hcorr] at he
  change hpQuarterSquare (Y T ω) - hpQuarterSquare (Y 0 ω) = _ +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), A r) + ∫ r in Ioc (0 : ℝ) (T : ℝ), Q r at he
  rw [add_assoc, ← integral_add hA.1 hQ.1] at he
  simp only [hAQ, hpQuarterSquare] at he
  change Y T ω ^ 2 / 4 = Y 0 ω ^ 2 / 4 +
    continuousLocalIto (hB.2.2.1 (.inr i)) F (isBrownianFamily_stronglyAdapted hB (.inr i))
      (isBrownianFamily_increment_indep hB (.inr i)) C hCa hCc T ω + _
  rw [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
  linarith only [he]


/-- The positive side of (70), with the actual enhanced drift and the
canonical receiving sequence of dyadic left sums. -/
def hpPositiveEnhancedDyadicEquation
    (P : Measure Ω) (B : ZeroIndex → Ω → Path ℝ) (X : Ω → Path Upsilon) (s : ℂ) : Prop :=
  ∀ (i : ℕ) (T : Time), TendstoInMeasure P
    (fun n => itoSum (hpReciprocalNoise X i) (fun t ω => B (.inr i) ω t) T n) atTop
    (fun ω => (X ω T).val.1 i - (X ω 0).val.1 i -
      timeIntegral (fun t => hpEnhancedReciprocalDrift s (X ω t) (.inr i)) T)

private theorem hpReciprocalQuarterSquareDrift_sum (s : ℂ) (K : ℕ) (v : Upsilon) :
    (∑ i : Fin K, hpReciprocalQuarterSquareDrift s v i.val) =
      -(s.re + 1 / 2) * hpPositivePrefixSquareSum K v +
        hpPositivePrefixSquareInteraction K v +
        v.val.2.2.1 * hpPositivePrefixSum K v + (K : ℝ) * hpSquareMassExcess v := by
  have hQ : (∑ i : Fin K, v.val.1 i.val ^ 2) = hpPositivePrefixSquareSum K v :=
    Fin.sum_univ_eq_sum_range (fun j => v.val.1 j ^ 2) K
  have hI : (∑ i : Fin K, ∑' j, hpSquaredInteraction (signedParticle v) (.inr i.val) j) =
      hpPositivePrefixSquareInteraction K v :=
    Fin.sum_univ_eq_sum_range (fun i => ∑' j, hpSquaredInteraction (signedParticle v) (.inr i) j) K
  have hS : (∑ i : Fin K, v.val.1 i.val) = hpPositivePrefixSum K v :=
    Fin.sum_univ_eq_sum_range v.val.1 K
  simp only [hpReciprocalQuarterSquareDrift, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hQ, hI, hS]

/-- The positive-prefix Itô identities (73), using exactly the
martingale to which the stopped estimate applies. -/
theorem hpSquarePrefix_identity_of_enhanced_dyadic
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {B : ZeroIndex → Ω → Path ℝ} (hB : isBrownianFamily P F B) (X : Ω → Path Upsilon)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t))
    (s : ℂ) (K : ℕ)
    (hStrict : ∀ᵐ ω ∂P, ∀ t, strictPositive (X ω t).val.1)
    (hInt : ∀ᵐ ω ∂P, ∀ (i : ℕ) (T : Time), IntervalIntegrable
      (fun r : ℝ => hpEnhancedReciprocalDrift s (X ω r.toNNReal) (.inr i)) volume 0 (T : ℝ))
    (hSDE : hpPositiveEnhancedDyadicEquation P B X s) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      hpPositivePrefixSquareSum K (X ω T) / 4 =
        hpPositivePrefixSquareSum K (X ω 0) / 4 + hpSquarePrefixMartingale hB X hXa K T ω -
        (s.re + 1 / 2) * timeIntegral (fun t => hpPositivePrefixSquareSum K (X ω t)) T +
        timeIntegral (fun t => hpPositivePrefixSquareInteraction K (X ω t)) T +
        timeIntegral (fun t => (X ω t).val.2.2.1 * hpPositivePrefixSum K (X ω t)) T +
        (K : ℝ) * timeIntegral (fun t => hpSquareMassExcess (X ω t)) T := by
  have hS (i : Fin K) := hpReciprocal_quarterSquare_equation hB X hXa s i.val
    (hStrict.mono fun _ h t => (h t).2 _) (hInt.mono fun _ h => h i.val) (hSDE i.val)
  filter_upwards [ae_all_iff.mpr hS, hStrict] with ω hω hSω T
  let p := X ω
  let a (i : Fin K) (r : ℝ) := hpReciprocalQuarterSquareDrift s (p r.toNNReal) i.val
  have hA (i : Fin K) : IntervalIntegrable (a i) volume 0 (T : ℝ) := (hω i T).1
  have hAeq : (∑ i : Fin K, timeIntegral (fun t => hpReciprocalQuarterSquareDrift s (p t) i.val) T) =
      ∫ r in (0 : ℝ)..(T : ℝ), ∑ i : Fin K, a i r := by
    have h := (intervalIntegral.integral_finsetSum
      (s := (univ : Finset (Fin K))) (f := a) (fun i _ => hA i)).symm
    exact h.trans (intervalIntegral.integral_congr (fun _ _ => rfl))
  have hDrift :
      (∫ r in (0 : ℝ)..(T : ℝ), ∑ i : Fin K, a i r) =
        -(s.re + 1 / 2) * timeIntegral (fun t => hpPositivePrefixSquareSum K (p t)) T +
        timeIntegral (fun t => hpPositivePrefixSquareInteraction K (p t)) T +
        timeIntegral (fun t => (p t).val.2.2.1 * hpPositivePrefixSum K (p t)) T +
        (K : ℝ) * timeIntegral (fun t => hpSquareMassExcess (p t)) T := by
    simp_rw [a, hpReciprocalQuarterSquareDrift_sum]
    have hpv : Continuous (fun r : ℝ => (p r.toNNReal).val) :=
      continuous_subtype_val.comp (p.continuous.comp continuous_real_toNNReal)
    have hY (i : ℕ) : Continuous (fun r : ℝ => (p r.toNNReal).val.1 i) :=
      (continuous_apply i).comp hpv.fst
    have hQ : IntervalIntegrable (fun r : ℝ =>
        hpPositivePrefixSquareSum K (p r.toNNReal)) volume 0 (T : ℝ) := by
      apply Continuous.intervalIntegrable
      exact continuous_finsetSum _ fun i _ => (hY i).pow 2
    have hG : IntervalIntegrable (fun r : ℝ =>
        (p r.toNNReal).val.2.2.1 * hpPositivePrefixSum K (p r.toNNReal)) volume 0 (T : ℝ) :=
      (hpv.snd.snd.fst.mul (continuous_finsetSum _ fun i _ => hY i)).intervalIntegrable _ _
    have hI := intervalIntegrable_hpPositivePrefixSquareInteraction p T K (fun t _ => hSω t)
    have hE := (intervalIntegrable_hpSquareMassExcess p T).const_mul (K : ℝ)
    have hQ' := hQ.const_mul (-(s.re + 1 / 2))
    rw [intervalIntegral.integral_add ((hQ'.add hI).add hG) hE,
      intervalIntegral.integral_add (hQ'.add hI) hG, intervalIntegral.integral_add hQ' hI,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hSum (t : Time) : (∑ i : Fin K, (p t).val.1 i.val ^ 2) =
      hpPositivePrefixSquareSum K (p t) :=
    Fin.sum_univ_eq_sum_range (fun i => (p t).val.1 i ^ 2) K
  have hs :
      (∑ i : Fin K, (p T).val.1 i.val ^ 2 / 4) =
        ∑ i : Fin K, ((p 0).val.1 i.val ^ 2 / 4 +
          hpSquareReciprocalNoiseIntegral hB X hXa i.val T ω +
          timeIntegral (fun t => hpReciprocalQuarterSquareDrift s (p t) i.val) T) :=
    Finset.sum_congr rfl fun i _ => (hω i T).2
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, hSum, hSum,
    ← hpSquarePrefixMartingale_eq_sum_noise, hAeq, hDrift] at hs
  linarith only [hs]


/-- The enhanced equation (70) for the positive coordinates forces
zero integrated excess square mass on every compact time interval,
on one event of full measure. -/
theorem ae_hpSquareMass_all_timeIntegrals_eq_zero_of_enhanced_dyadic
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {B : ZeroIndex → Ω → Path ℝ} (hB : isBrownianFamily P F B) (X : Ω → Path Upsilon)
    (hXm : Measurable X)
    (hXa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => X ω t))
    (s : ℂ)
    (hStrict : ∀ᵐ ω ∂P, ∀ t, strictPositive (X ω t).val.1)
    (hInt : ∀ᵐ ω ∂P, ∀ (i : ℕ) (T : Time), IntervalIntegrable
      (fun r : ℝ => hpEnhancedReciprocalDrift s (X ω r.toNNReal) (.inr i)) volume 0 (T : ℝ))
    (hSDE : hpPositiveEnhancedDyadicEquation P B X s) :
    ∀ᵐ ω ∂P, ∀ T : Time, timeIntegral (fun t => hpSquareMassExcess (X ω t)) T = 0 := by
  apply ae_hpSquareMass_all_timeIntegrals_eq_zero_of_bound P s.re X
    (hpSquarePrefixMartingale hB X hXa)
  · intro n
    filter_upwards [hStrict, ae_all_iff.mpr fun k =>
      hpSquarePrefix_identity_of_enhanced_dyadic hB X hXa s k hStrict hInt hSDE] with ω hω hs
    exact Eventually.of_forall fun k =>
      hpSquareMass_bound_of_prefix_identity s.re (X ω) _ k (n : Time)
        (fun t _ => hω t) (hs k (n : Time))
  · intro n
    exact hpSquarePrefixMartingale_normalized_tendstoInMeasure hB X hXm hXa (n : Time)

end GLNSpde
