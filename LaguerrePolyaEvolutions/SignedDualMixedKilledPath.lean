module

public import LaguerrePolyaEvolutions.SignedDualMixedNormalization
public import GLNSpde.Finite.LogDoobBrownian
public import GLNSpde.Finite.LogDoobGlobalization
public import GLNSpde.Stochastic.StoppedMartingale
public import Mathlib.Probability.ConditionalExpectation

/-! Actual independent sign-preserving geometric Brownian paths for the mixed signed dual.
Their logarithms use the checked independent Brownian basis at twice physical time. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology
namespace LaguerrePolyaEvolutions
set_option backward.isDefEq.respectTransparency false
open GLNSpde GLNSpde.Draft InterlacingDiffusions

/-- The original independent-Brownian filtration at twice physical time. -/
def signedBaseFiltration (n : ℕ) : Filtration Time
    (inferInstance : MeasurableSpace (ConstructedLogBrownianSpace n)) where
  seq t := constructedLogBrownianFiltration n (2 * t)
  mono' _ _ h := (constructedLogBrownianFiltration n).mono (mul_le_mul_of_nonneg_left h (by norm_num))
  le' t := (constructedLogBrownianFiltration n).le (2 * t)

/-- Deterministic time doubling on the actual compact-open continuous-path space. -/
def signedDoubleLogPath {n : ℕ} (p : LogRowPath n) : LogRowPath n :=
  ⟨fun t => p (2 * t), p.continuous.comp (continuous_const.mul continuous_id)⟩

lemma measurable_signedDoubleLogPath {n : ℕ} : Measurable (signedDoubleLogPath (n := n)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval (2 * t)

/-- The actual common-drift independent log increments, with variance `2t`. -/
def signedBaseLogPath (a : ℝ) (n : ℕ) : ConstructedLogBrownianSpace n → LogRowPath n :=
  fun ω => signedDoubleLogPath (constructedLogIncrementPath (-2 * a) ω)

lemma measurable_signedBaseLogPath (a : ℝ) (n : ℕ) : Measurable (signedBaseLogPath a n) :=
  measurable_signedDoubleLogPath.comp (measurable_constructedLogIncrementPath (-2 * a))

@[simp] lemma signedBaseLogPath_apply (a : ℝ) (n : ℕ) (ω : ConstructedLogBrownianSpace n)
    (t : Time) (i : Fin n) :
    signedBaseLogPath a n ω t i = glLogDrift (-2 * a) n * ((2 * t : Time) : ℝ) +
      constructedLogBrownianDriver n i (2 * t) ω := by
  simp only [signedBaseLogPath, signedDoubleLogPath, constructedLogIncrementPath,
    constructedIndependentLogBrownianPath, ContinuousMap.coe_mk, constructedIndependentLogBrownian,
    independentLogBrownian, Pi.zero_apply, zero_add]

@[simp] lemma signedBaseLogPath_zero (a : ℝ) (n : ℕ) (ω : ConstructedLogBrownianSpace n) :
    signedBaseLogPath a n ω 0 = 0 := by
  funext i
  simp

lemma signedBaseLogPath_adapted (a : ℝ) (n : ℕ) :
    StronglyAdapted (signedBaseFiltration n) (fun t ω => signedBaseLogPath a n ω t) :=
  fun t => constructedIndependentLogBrownian_adapted (-2 * a) 0 (2 * t)

/-- Actual signed geometric paths before killing. Negative starts remain negative. -/
def signedBaseGeometricPath (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    ConstructedLogBrownianSpace n → Path (Fin n → ℝ) := fun ω =>
  ⟨fun t i => x i * Real.exp (signedBaseLogPath a n ω t i),
    continuous_pi fun i => continuous_const.mul
      (Real.continuous_exp.comp ((continuous_apply i).comp (signedBaseLogPath a n ω).continuous))⟩

lemma measurable_signedBaseGeometricPath (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    Measurable (signedBaseGeometricPath a x) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact Measurable.of_eval fun i => measurable_const.mul
    (Real.continuous_exp.measurable.comp ((measurable_pi_apply i).comp
      ((ContinuousMap.measurable_eval t).comp (measurable_signedBaseLogPath a n))))

@[simp] lemma signedBaseGeometricPath_zero (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) : signedBaseGeometricPath a x ω 0 = x := by
  funext i
  simp [signedBaseGeometricPath]

lemma signedBaseGeometricPath_adapted (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    StronglyAdapted (signedBaseFiltration n) (fun t ω => signedBaseGeometricPath a x ω t) := by
  intro t
  let : MeasurableSpace (ConstructedLogBrownianSpace n) := signedBaseFiltration n t
  exact (Measurable.of_eval fun i => measurable_const.mul
    (Real.continuous_exp.measurable.comp ((measurable_pi_apply i).comp (signedBaseLogPath_adapted a n t).measurable))).stronglyMeasurable

lemma signedBaseGeometricPath_neg_iff (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) (t : Time) (i : Fin n) :
    signedBaseGeometricPath a x ω t i < 0 ↔ x i < 0 := by
  change x i * Real.exp _ < 0 ↔ x i < 0
  simp only [mul_neg_iff, Real.exp_pos, not_lt_of_ge (Real.exp_nonneg _), and_false, false_or, and_true]

lemma signedBaseGeometricPath_pos_iff (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) (t : Time) (i : Fin n) :
    0 < signedBaseGeometricPath a x ω t i ↔ 0 < x i := by
  change 0 < x i * Real.exp _ ↔ 0 < x i
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

lemma signedBaseGeometricPath_ne_zero (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (ω : ConstructedLogBrownianSpace n) (t : Time) (i : Fin n) :
    signedBaseGeometricPath a x ω t i ≠ 0 := mul_ne_zero (hx i) (Real.exp_ne_zero _)

/-- The independent entire log future, recentered at physical time `s`. -/
def signedBaseLogFuture (a : ℝ) (n : ℕ) (s : Time) : ConstructedLogBrownianSpace n → LogRowPath n :=
  fun ω => signedDoubleLogPath
    (glLogFuturePath (constructedIndependentLogBrownian_continuous (-2 * a) (0 : Fin n → ℝ)) (2 * s) ω)

lemma signedBaseLogFuture_apply (a : ℝ) (n : ℕ) (s t : Time)
    (ω : ConstructedLogBrownianSpace n) :
    signedBaseLogFuture a n s ω t = signedBaseLogPath a n ω (s + t) - signedBaseLogPath a n ω s := by
  ext i
  simp only [signedBaseLogFuture, signedDoubleLogPath, ContinuousMap.coe_mk, glLogFuturePath,
    signedBaseLogPath, constructedLogIncrementPath, constructedIndependentLogBrownianPath,
    Pi.sub_apply, mul_add]

lemma measurable_signedBaseLogFuture (a : ℝ) (n : ℕ) (s : Time) :
    Measurable (signedBaseLogFuture a n s) :=
  measurable_signedDoubleLogPath.comp (measurable_glLogFuturePath
    (fun t => ((constructedIndependentLogBrownian_adapted (-2 * a) 0 t).mono
      ((constructedLogBrownianFiltration n).le t)).measurable)
    (constructedIndependentLogBrownian_continuous (-2 * a) 0) (2 * s))

/-- The entire future increment path is independent of the original past. -/
theorem signedBaseLogFuture_indep (a : ℝ) (n : ℕ) (s : Time) :
    Indep (MeasurableSpace.comap (signedBaseLogFuture a n s) inferInstance)
      (signedBaseFiltration n s) (constructedLogBrownianMeasure n) := by
  apply indep_of_indep_of_le_left (constructedLogFuture_indep (-2 * a) (0 : Fin n → ℝ) (2 * s))
  exact MeasurableSpace.comap_le_comap_of_eq_comp signedDoubleLogPath
    measurable_signedDoubleLogPath rfl

/-- Stationarity holds on compact-open continuous paths, not just at a single time. -/
theorem signedBaseLogFuture_map (a : ℝ) (n : ℕ) (s : Time) :
    (constructedLogBrownianMeasure n).map (signedBaseLogFuture a n s) =
      (constructedLogBrownianMeasure n).map (signedBaseLogPath a n) := by
  rw [show signedBaseLogFuture a n s = signedDoubleLogPath ∘
      glLogFuturePath (constructedIndependentLogBrownian_continuous (-2 * a) (0 : Fin n → ℝ)) (2 * s) from rfl,
    ← Measure.map_map measurable_signedDoubleLogPath
      (measurable_glLogFuturePath (fun t => ((constructedIndependentLogBrownian_adapted (-2 * a) 0 t).mono
        ((constructedLogBrownianFiltration n).le t)).measurable)
        (constructedIndependentLogBrownian_continuous (-2 * a) 0) (2 * s)),
    constructedLogFuture_map, Measure.map_map measurable_signedDoubleLogPath
      (measurable_constructedLogIncrementPath (-2 * a))]
  rfl

lemma signedBaseGeometricPath_restart (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (s t : Time) (ω : ConstructedLogBrownianSpace n) (i : Fin n) :
    signedBaseGeometricPath a x ω (s + t) i =
      signedBaseGeometricPath a x ω s i * Real.exp (signedBaseLogFuture a n s ω t i) := by
  rw [signedBaseLogFuture_apply]
  change x i * Real.exp _ = x i * Real.exp _ * Real.exp (_ - _)
  rw [Real.exp_sub]
  field_simp [Real.exp_ne_zero]

/-- The actual log vector has independent Gaussian coordinates of variance `2t`. -/
theorem signedBaseLogPath_hasLaw (a : ℝ) (n : ℕ) (t : Time) :
    HasLaw (fun ω => signedBaseLogPath a n ω t)
      (Measure.pi (fun _ : Fin n => glLogGaussianLaw (-2 * a) n (2 * t) 0))
      (constructedLogBrownianMeasure n) :=
  ⟨((ContinuousMap.measurable_eval t).comp (measurable_signedBaseLogPath a n)).aemeasurable,
    constructedIndependentLogBrownian_map (-2 * a) 0 (2 * t)⟩

/-- Every signed base monomial is integrable, including odd powers of negative starts. -/
theorem integrable_signedBaseGeometric_monomial (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (k : Fin n → ℕ) (t : Time) :
    Integrable (fun ω => ∏ i, signedBaseGeometricPath a x ω t i ^ k i)
      (constructedLogBrownianMeasure n) := by
  have hs (i : Fin n) : Integrable (fun r : ℝ => (x i * Real.exp r) ^ k i)
      (glLogGaussianLaw (-2 * a) n (2 * t) 0) := by
    have hi := (integrable_exp_mul_gaussianReal (μ := glLogDrift (-2 * a) n * ((2 * t : Time) : ℝ))
      (v := 2 * t) (k i : ℝ)).const_mul (x i ^ k i)
    simpa only [glLogGaussianLaw, zero_add, mul_pow, ← Real.exp_nat_mul] using hi
  exact (signedBaseLogPath_hasLaw a n t).integrable_fun_comp (Integrable.fintype_prod hs)

lemma signedBaseGeometric_scalar_moment (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (t : Time) (i : Fin n) (j : ℕ) :
    (∫ ω, signedBaseGeometricPath a x ω t i ^ j ∂constructedLogBrownianMeasure n) =
      x i ^ j * Real.exp (signedDualPowerRate a n j * (t : ℝ)) := by
  have hG : HasLaw (fun ω => signedBaseLogPath a n ω t i)
      (gaussianReal (glLogDrift (-2 * a) n * ((2 * t : Time) : ℝ)) (2 * t))
      (constructedLogBrownianMeasure n) := by
    simpa only [glLogGaussianLaw, Pi.zero_apply, zero_add, signedBaseLogPath_apply,
      independentLogBrownian] using
      independentLogBrownian_hasLaw (constructedLogBrownianDriver_brownian n) (-2 * a) 0 i (2 * t)
  have h := glGeometric_power_moment (-2 * a) n (2 * t) (x i) j hG
  change (∫ ω, signedBaseGeometricPath a x ω t i ^ j ∂constructedLogBrownianMeasure n) = _ at h
  have he : signedDualPowerRate a n j * (t : ℝ) = glPowerRate (-2 * a) n j * ((2 * t : Time) : ℝ) := by
    rw [signedDualPowerRate_eq]
    push_cast
    ring
  rw [he]
  exact h

/-- Independent coordinates give the full signed monomial eigenrelation. -/
theorem signedBaseGeometric_monomial_moment (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (k : Fin n → ℕ) (t : Time) :
    (∫ ω, ∏ i, signedBaseGeometricPath a x ω t i ^ k i ∂constructedLogBrownianMeasure n) =
      (∏ i, x i ^ k i) * Real.exp ((∑ i, signedDualPowerRate a n (k i)) * (t : ℝ)) := by
  have hind := (constructedLogBrownianDriver_independent n).comp
    (fun i w => (x i * Real.exp (glLogDrift (-2 * a) n * ((2 * t : Time) : ℝ) + w (2 * t))) ^ k i)
    (fun i => (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_pi_apply (2 * t))))).pow_const (k i))
  have hm (i : Fin n) : AEStronglyMeasurable
      (fun ω => signedBaseGeometricPath a x ω t i ^ k i) (constructedLogBrownianMeasure n) :=
    ((((measurable_pi_apply i).comp ((ContinuousMap.measurable_eval t).comp
      (measurable_signedBaseGeometricPath a x))).pow_const (k i))).aestronglyMeasurable
  have hind' : iIndepFun (fun i ω => signedBaseGeometricPath a x ω t i ^ k i)
      (constructedLogBrownianMeasure n) := by
    simpa only [Function.comp_def, signedBaseGeometricPath, ContinuousMap.coe_mk,
      signedBaseLogPath_apply] using hind
  have h := hind'.integral_fun_prod_eq_prod_integral hm
  rw [h]
  simp_rw [signedBaseGeometric_scalar_moment]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul]

/-- A continuous polynomial-exponential test on a full log path. -/
def signedLogFactor {n : ℕ} (k : Fin n → ℕ) (t : Time) (p : LogRowPath n) : ℝ :=
  ∏ i, Real.exp (p t i) ^ k i

lemma continuous_signedLogFactor {n : ℕ} (k : Fin n → ℕ) (t : Time) :
    Continuous (signedLogFactor k t) :=
  continuous_finsetProd _ fun i _ => (Real.continuous_exp.comp
    ((continuous_apply i).comp (continuous_eval_const t))).pow (k i)

/-- The exact compensated monomial multiplier. -/
def signedBaseMonomial (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  Real.exp (-(∑ i, signedDualPowerRate a n (k i)) * (t : ℝ)) *
    ∏ i, signedBaseGeometricPath a x ω t i ^ k i

lemma signedBaseMonomial_integrable (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ) (t : Time) :
    Integrable (signedBaseMonomial a x k t) (constructedLogBrownianMeasure n) :=
  (integrable_signedBaseGeometric_monomial a x k t).const_mul _

lemma signedBaseMonomial_adapted (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ) :
    StronglyAdapted (signedBaseFiltration n) (signedBaseMonomial a x k) := by
  intro t
  have hc : Continuous (fun y : Fin n → ℝ => ∏ i, y i ^ k i) :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).pow (k i)
  exact (hc.comp_stronglyMeasurable (signedBaseGeometricPath_adapted a x t)).const_mul _

lemma signedBaseLogFuture_identDistrib (a : ℝ) (n : ℕ) (s : Time) :
    IdentDistrib (signedBaseLogFuture a n s) (signedBaseLogPath a n)
      (constructedLogBrownianMeasure n) (constructedLogBrownianMeasure n) :=
  ⟨(measurable_signedBaseLogFuture a n s).aemeasurable,
    (measurable_signedBaseLogPath a n).aemeasurable, signedBaseLogFuture_map a n s⟩

/-- Every compensated monomial is a true martingale on the concrete original Brownian filtration.
This remains true for arbitrary real, mixed-sign starting coordinates. -/
theorem signedBaseMonomial_martingale (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ) :
    Martingale (signedBaseMonomial a x k) (signedBaseFiltration n) (constructedLogBrownianMeasure n) := by
  let P := constructedLogBrownianMeasure n
  let F := signedBaseFiltration n
  let r : ℝ := ∑ i, signedDualPowerRate a n (k i)
  refine ⟨signedBaseMonomial_adapted a x k, ?_⟩
  intro s t hst
  let d := t - s
  let E (ω : ConstructedLogBrownianSpace n) := Real.exp (-r * (d : ℝ)) *
    signedLogFactor k d (signedBaseLogFuture a n s ω)
  have hid := (signedBaseLogFuture_identDistrib a n s).comp
    ((continuous_signedLogFactor k d).const_mul (Real.exp (-r * (d : ℝ)))).measurable
  have hEb : Integrable (fun ω => Real.exp (-r * (d : ℝ)) * signedLogFactor k d (signedBaseLogPath a n ω)) P := by
    simpa only [signedLogFactor, signedBaseGeometricPath, ContinuousMap.coe_mk, Pi.one_apply, one_mul] using
      (integrable_signedBaseGeometric_monomial a (1 : Fin n → ℝ) k d).const_mul (Real.exp (-r * (d : ℝ)))
  have hEi : Integrable E P := hid.integrable_iff.mpr hEb
  have hEmean : (∫ ω, E ω ∂P) = 1 := by
    change (∫ ω, ((fun p => Real.exp (-r * (d : ℝ)) * signedLogFactor k d p) ∘
      signedBaseLogFuture a n s) ω ∂constructedLogBrownianMeasure n) = 1
    rw [hid.integral_eq]
    simp only [Function.comp_def]
    rw [integral_const_mul]
    have hm := signedBaseGeometric_monomial_moment a (1 : Fin n → ℝ) k d
    simp only [signedBaseGeometricPath, ContinuousMap.coe_mk, Pi.one_apply, one_mul,
      one_pow, Finset.prod_const_one] at hm
    simp only [signedLogFactor]
    rw [hm, ← Real.exp_add]
    simp only [r, neg_mul, neg_add_cancel, Real.exp_zero]
  have hEm : StronglyMeasurable[MeasurableSpace.comap (signedBaseLogFuture a n s) inferInstance] E := by
    have hm : @Measurable (ConstructedLogBrownianSpace n) (LogRowPath n)
        (MeasurableSpace.comap (signedBaseLogFuture a n s) inferInstance) inferInstance
        (signedBaseLogFuture a n s) := measurable_iff_comap_le.mpr le_rfl
    exact (((continuous_signedLogFactor k d).const_mul (Real.exp (-r * (d : ℝ)))).measurable.comp hm).stronglyMeasurable
  have hEcond : P[E | F s] =ᵐ[P] fun _ => 1 := by
    have h := condExp_indep_eq (measurable_signedBaseLogFuture a n s).comap_le (F.le s) hEm
      (signedBaseLogFuture_indep a n s)
    change P[E | F s] =ᵐ[P] fun _ => ∫ ω, E ω ∂P at h
    simpa only [hEmean] using h
  have hfactor : signedBaseMonomial a x k t = (signedBaseMonomial a x k s) * E := by
    funext ω
    have hr : (∏ i, signedBaseGeometricPath a x ω t i ^ k i) =
        (∏ i, signedBaseGeometricPath a x ω s i ^ k i) * signedLogFactor k d (signedBaseLogFuture a n s ω) := by
      have ht : t = s + d := (add_tsub_cancel_of_le hst).symm
      conv_lhs => rw [ht]
      simp_rw [signedBaseGeometricPath_restart, mul_pow]
      exact Finset.prod_mul_distrib
    have he : Real.exp (-r * (t : ℝ)) = Real.exp (-r * (s : ℝ)) * Real.exp (-r * (d : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [d]
      rw [NNReal.coe_sub hst]
      ring
    change Real.exp (-r * (t : ℝ)) * _ = Real.exp (-r * (s : ℝ)) * _ * E ω
    rw [hr, he]
    dsimp [E]
    ring
  have hprod : Integrable ((signedBaseMonomial a x k s) * E) P := by
    rw [← hfactor]
    exact signedBaseMonomial_integrable a x k t
  rw [hfactor]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (signedBaseMonomial_adapted a x k s) hprod hEi,
    hEcond] with ω hmul hcond
  change P[E | F s] ω = 1 at hcond
  change P[(signedBaseMonomial a x k s) * E | F s] ω =
    signedBaseMonomial a x k s ω * P[E | F s] ω at hmul
  rw [hcond, mul_one] at hmul
  exact hmul

lemma signed_vandermonde_monomial_expansion {n : ℕ} (y : Fin n → ℝ) :
    vandermonde y = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, y i ^ (σ i).val := by
  rw [vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- The unrestricted signed Vandermonde eigenfunction process. -/
def signedBaseVandermonde (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  Real.exp (-signedDualVandermondeRate a n * (t : ℝ)) * vandermonde (signedBaseGeometricPath a x ω t)

lemma signedBaseVandermonde_continuous (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => signedBaseVandermonde a x t ω) := by
  unfold signedBaseVandermonde
  apply Continuous.mul (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
  simp_rw [vandermonde_eq_prod]
  fun_prop

@[simp] lemma signedBaseVandermonde_zero (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) : signedBaseVandermonde a x 0 ω = vandermonde x := by
  simp [signedBaseVandermonde]

/-- A true martingale eigenfunction, obtained by the finite determinant expansion rather than
an unproved stochastic product rule. No sign or ordering assumption is required. -/
theorem signedBaseVandermonde_martingale (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    Martingale (signedBaseVandermonde a x) (signedBaseFiltration n) (constructedLogBrownianMeasure n) := by
  let term (σ : Equiv.Perm (Fin n)) := ((Equiv.Perm.sign σ : ℤ) : ℝ) •
    signedBaseMonomial a x (fun i => (σ i).val)
  have hterm (σ) : Martingale (term σ) (signedBaseFiltration n) (constructedLogBrownianMeasure n) :=
    Martingale.smul _ (signedBaseMonomial_martingale a x _)
  have hsum (S : Finset (Equiv.Perm (Fin n))) :
      Martingale (∑ σ ∈ S, term σ) (signedBaseFiltration n) (constructedLogBrownianMeasure n) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using martingale_zero ℝ (signedBaseFiltration n) (constructedLogBrownianMeasure n)
    | @insert σ S hσ ih => rw [Finset.sum_insert hσ]; exact (hterm σ).add ih
  have heq : signedBaseVandermonde a x = ∑ σ : Equiv.Perm (Fin n), term σ := by
    funext t ω
    rw [signedBaseVandermonde, signed_vandermonde_monomial_expansion, Finset.mul_sum]
    simp only [Finset.sum_apply, term, Pi.smul_apply, smul_eq_mul, signedBaseMonomial]
    apply Finset.sum_congr rfl
    intro σ _
    have hr : (∑ i, signedDualPowerRate a n (σ i).val) = signedDualVandermondeRate a n := by
      rw [Equiv.sum_comp σ (fun i : Fin n => signedDualPowerRate a n i.val), sum_signedDualPowerRate]
    rw [hr]
    ring
  rw [heq]
  exact hsum Finset.univ

/-- The exact full-Vandermonde weight killed at the first real collision. -/
def signedBaseKilledWeight (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  (collisionEvent (fun r ω => signedBaseGeometricPath a x ω r) t)ᶜ.indicator
    (fun ω => signedBaseVandermonde a x t ω / vandermonde x) ω

lemma signedBaseKilledWeight_adapted (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    StronglyAdapted (signedBaseFiltration n) (signedBaseKilledWeight a x) := by
  intro t
  have h : StronglyMeasurable[signedBaseFiltration n t]
      (fun ω => signedBaseVandermonde a x t ω / vandermonde x) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      ((signedBaseVandermonde_martingale a x).stronglyAdapted t).const_mul (vandermonde x)⁻¹
  exact h.indicator ((measurableSet_collisionEvent (signedBaseFiltration n) _ (signedBaseGeometricPath_adapted a x)
    (fun ω => (signedBaseGeometricPath a x ω).continuous) t).compl)

lemma signedBaseKilledWeight_nonneg (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : 0 ≤ signedBaseKilledWeight a x t ω := by
  unfold signedBaseKilledWeight
  by_cases hω : ω ∈ (collisionEvent (fun r ω => signedBaseGeometricPath a x ω r) t)ᶜ
  · rw [indicator_of_mem hω]
    have hmono : StrictMono (signedBaseGeometricPath a x ω t) :=
      strictMono_of_no_collision _ (signedBaseGeometricPath a x ω).continuous
        (by simpa only [signedBaseGeometricPath_zero] using hx) t
        (fun s hs => by
          by_contra hbad
          exact hω ⟨s, hs, hbad⟩)
    exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (vandermonde_pos hmono).le) (vandermonde_pos hx).le
  · rw [indicator_of_notMem hω]

@[simp] lemma signedBaseKilledWeight_zero (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (ω : ConstructedLogBrownianSpace n) : signedBaseKilledWeight a x 0 ω = 1 := by
  have hn : ω ∈ (collisionEvent (fun r ω => signedBaseGeometricPath a x ω r) 0)ᶜ := by
    rintro ⟨s, hs, hbad⟩
    have hs0 : s = 0 := le_antisymm hs bot_le
    exact hbad (by simpa only [hs0, signedBaseGeometricPath_zero] using hx.injective)
  rw [signedBaseKilledWeight, indicator_of_mem hn, signedBaseVandermonde_zero,
    div_self (vandermonde_pos hx).ne']

private lemma signed_stoppedProcess_apply {Ω : Type} (M : Process Ω ℝ) (τ : Ω → Time)
    (s : Time) (ω : Ω) : stoppedProcess M (fun ω => (τ ω : WithTop Time)) s ω = M (min s (τ ω)) ω := by
  change M (min (s : WithTop Time) (τ ω)).untopA ω = _
  rw [← WithTop.coe_min]
  simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

private lemma signed_vandermonde_eq_zero_of_not_injective {n : ℕ} (y : Fin n → ℝ)
    (hy : ¬ Function.Injective y) : vandermonde y = 0 := by
  by_contra h
  exact hy (Matrix.det_vandermonde_ne_zero_iff.mp h)

/-- On any bounded window, the natural killed weight is exactly the stopped
unrestricted eigenfunction, including collisions at the terminal time. -/
theorem signedBaseKilledWeight_eq_stopped (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    {s T : Time} (hsT : s ≤ T) (ω : ConstructedLogBrownianSpace n) :
    signedBaseKilledWeight a x s ω = stoppedProcess
      (fun t ω => signedBaseVandermonde a x t ω / vandermonde x)
      (fun ω => (cappedCollisionTime (fun r ω => signedBaseGeometricPath a x ω r) T ω : WithTop Time)) s ω := by
  let X := fun r ω => signedBaseGeometricPath a x ω r
  let τ := cappedCollisionTime X T
  rw [signed_stoppedProcess_apply]
  change ((collisionEvent X s)ᶜ.indicator (fun ω => signedBaseVandermonde a x s ω / vandermonde x)) ω =
    signedBaseVandermonde a x (min s (τ ω)) ω / vandermonde x
  by_cases hω : ω ∈ collisionEvent X s
  · obtain ⟨v, hv, hbad⟩ := hω
    have hτv : τ ω ≤ v := by
      apply csInf_le ⟨0, fun _ _ => bot_le⟩
      exact Or.inl ⟨hv.trans hsT, (collisionSensor_nonpos_iff _).mpr hbad⟩
    have hτs : τ ω ≤ s := hτv.trans hv
    have hωT : ω ∈ collisionEvent X T := ⟨v, hv.trans hsT, hbad⟩
    have hz := signed_vandermonde_eq_zero_of_not_injective (X (τ ω) ω)
      (not_injective_at_cappedCollisionTime X T ω (signedBaseGeometricPath a x ω).continuous hωT)
    rw [min_eq_right hτs]
    rw [indicator_of_notMem (show ω ∉ (collisionEvent X s)ᶜ from not_not_intro ⟨v, hv, hbad⟩)]
    change vandermonde (signedBaseGeometricPath a x ω (τ ω)) = 0 at hz
    simp only [signedBaseVandermonde, hz, mul_zero, zero_div]
  · have hsτ : s ≤ τ ω := by
      by_contra h
      have hτs : τ ω < s := lt_of_not_ge h
      have hτT : τ ω < T := hτs.trans_le hsT
      have hbad : ¬ Function.Injective (X (τ ω) ω) :=
        (collisionSensor_nonpos_iff _).mp (LaguerreGeneral.Internal.boundedClosedExitTime_touch
          (fun r ω => collisionSensor (X r ω)) T ω
          (continuous_collisionSensor.comp (signedBaseGeometricPath a x ω).continuous) hτT)
      exact hω ⟨τ ω, hτs.le, hbad⟩
    rw [min_eq_left hsτ, indicator_of_mem (show ω ∈ (collisionEvent X s)ᶜ from hω)]

/-- The natural killed Vandermonde weights are true martingales, with no killed-kernel premise. -/
theorem signedBaseKilledWeight_martingale (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    Martingale (signedBaseKilledWeight a x) (signedBaseFiltration n) (constructedLogBrownianMeasure n) := by
  let P := constructedLogBrownianMeasure n
  let F := signedBaseFiltration n
  let M (t : Time) (ω : ConstructedLogBrownianSpace n) := signedBaseVandermonde a x t ω / vandermonde x
  have hM : Martingale M F P := by
    convert Martingale.smul (vandermonde x)⁻¹ (signedBaseVandermonde_martingale a x) using 1
    funext t ω
    simp only [M, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hMc (ω) : Continuous (fun t => M t ω) := (signedBaseVandermonde_continuous a x ω).div_const _
  refine ⟨signedBaseKilledWeight_adapted a x, ?_⟩
  intro s t hst
  let τ (ω : ConstructedLogBrownianSpace n) := cappedCollisionTime (fun r ω => signedBaseGeometricPath a x ω r) t ω
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop Time)) :=
    cappedCollisionTime_isStoppingTime F _ (signedBaseGeometricPath_adapted a x)
      (fun ω => (signedBaseGeometricPath a x ω).continuous) t
  have hstop := martingale_stoppedProcess_of_ae_eq hM.stronglyAdapted hMc hM
    (Eventually.of_forall hMc) hτ (fun _ => EventuallyEq.rfl)
  have hs : signedBaseKilledWeight a x s = stoppedProcess M (fun ω => (τ ω : WithTop Time)) s :=
    funext fun ω => signedBaseKilledWeight_eq_stopped a x hst ω
  have ht : signedBaseKilledWeight a x t = stoppedProcess M (fun ω => (τ ω : WithTop Time)) t :=
    funext fun ω => signedBaseKilledWeight_eq_stopped a x le_rfl ω
  rw [hs, ht]
  exact hstop.condExp_ae_eq hst

/-- Exact unit mass of the actual first-collision survival weight. -/
theorem integral_signedBaseKilledWeight (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (t : Time) :
    (∫ ω, signedBaseKilledWeight a x t ω ∂constructedLogBrownianMeasure n) = 1 := by
  have h := (signedBaseKilledWeight_martingale a x).setIntegral_eq
    (show (0 : Time) ≤ t from bot_le) (MeasurableSet.univ : MeasurableSet[signedBaseFiltration n 0] univ)
  simpa [signedBaseKilledWeight_zero a x hx, measureReal_def] using h.symm

/-- The actual finite-horizon killed Doob change of the canonical Brownian measure. -/
def signedBaseDoobMeasure (a : ℝ) {n : ℕ} (x : StrictY n) (T : Time) :
    Measure (ConstructedLogBrownianSpace n) :=
  (constructedLogBrownianMeasure n).withDensity (fun ω => ENNReal.ofReal (signedBaseKilledWeight a x.val T ω))

instance signedBaseDoobMeasure_probability (a : ℝ) {n : ℕ} (x : StrictY n) (T : Time) :
    IsProbabilityMeasure (signedBaseDoobMeasure a x T) := by
  constructor
  rw [signedBaseDoobMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((signedBaseKilledWeight_martingale a x.val).integrable T)
      (Eventually.of_forall fun ω => signedBaseKilledWeight_nonneg a x.val x.property T ω),
    integral_signedBaseKilledWeight a x.val x.property T, ENNReal.ofReal_one]

/-- The literal horizon weights agree on every event in the original earlier past. -/
theorem signedBaseDoobMeasure_consistent (a : ℝ) {n : ℕ} (x : StrictY n)
    {s T : Time} (hsT : s ≤ T) {A : Set (ConstructedLogBrownianSpace n)}
    (hA : MeasurableSet[signedBaseFiltration n s] A) :
    signedBaseDoobMeasure a x T A = signedBaseDoobMeasure a x s A := by
  have hAm : MeasurableSet A := (signedBaseFiltration n).le s A hA
  simp only [signedBaseDoobMeasure, withDensity_apply _ hAm]
  rw [← ofReal_integral_eq_lintegral_ofReal ((signedBaseKilledWeight_martingale a x.val).integrable T).integrableOn
    (Eventually.of_forall fun ω => signedBaseKilledWeight_nonneg a x.val x.property T ω),
    ← ofReal_integral_eq_lintegral_ofReal ((signedBaseKilledWeight_martingale a x.val).integrable s).integrableOn
    (Eventually.of_forall fun ω => signedBaseKilledWeight_nonneg a x.val x.property s ω)]
  exact congrArg ENNReal.ofReal ((signedBaseKilledWeight_martingale a x.val).setIntegral_eq hsT hA).symm

/-- Collision-free survival is an actual almost-sure event under the finite Doob law. -/
theorem signedBaseDoobMeasure_noCollision (a : ℝ) {n : ℕ} (x : StrictY n) (T : Time) :
    ∀ᵐ ω ∂signedBaseDoobMeasure a x T,
      ω ∉ collisionEvent (fun r ω => signedBaseGeometricPath a x.val ω r) T := by
  rw [signedBaseDoobMeasure, ae_withDensity_iff
    ((((signedBaseKilledWeight_adapted a x.val T).mono ((signedBaseFiltration n).le T)).measurable).ennreal_ofReal)]
  refine Eventually.of_forall fun ω hw hbad => ?_
  have hz : signedBaseKilledWeight a x.val T ω = 0 :=
    indicator_of_notMem (show ω ∉ (collisionEvent (fun r ω => signedBaseGeometricPath a x.val ω r) T)ᶜ from not_not_intro hbad) _
  exact hw (by rw [hz]; exact ENNReal.ofReal_zero)

/-- Every bounded prefix is in the exact strict sign chamber under the actual finite law. -/
theorem signedBaseDoobMeasure_chamber (a : ℝ) {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) (T : Time) :
    ∀ᵐ ω ∂signedBaseDoobMeasure a ⟨x, hx.1⟩ T, ∀ t ≤ T,
      signedBaseGeometricPath a x ω t ∈ signedDualChamber ℓ := by
  filter_upwards [signedBaseDoobMeasure_noCollision a ⟨x, hx.1⟩ T] with ω hω t ht
  refine ⟨strictMono_of_no_collision _ (signedBaseGeometricPath a x ω).continuous
    (by simpa only [signedBaseGeometricPath_zero] using hx.1) t (fun s hs => by
      by_contra hbad
      exact hω ⟨s, hs.trans ht, hbad⟩), ?_, ?_⟩
  · intro i hi
    exact (signedBaseGeometricPath_neg_iff a x ω t i).mpr (hx.2.1 i hi)
  · intro i hi
    exact (signedBaseGeometricPath_pos_iff a x ω t i).mpr (hx.2.2 i hi)

/-- Stop the actual signed geometric path at its deterministic finite horizon. -/
def signedBaseStoppedPath (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (T : Time) :
    ConstructedLogBrownianSpace n → Path (Fin n → ℝ) :=
  fun ω => clipContinuousPath T (signedBaseGeometricPath a x ω)

lemma measurable_signedBaseStoppedPath_past (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (T : Time) :
    Measurable[signedBaseFiltration n T] (signedBaseStoppedPath a x T) := by
  let : MeasurableSpace (ConstructedLogBrownianSpace n) := signedBaseFiltration n T
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((signedBaseGeometricPath_adapted a x (min t T)).mono
    ((signedBaseFiltration n).mono (min_le_right t T))).measurable

lemma measurable_signedBaseStoppedPath (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (T : Time) :
    Measurable (signedBaseStoppedPath a x T) :=
  (measurable_signedBaseStoppedPath_past a x T).mono ((signedBaseFiltration n).le T) le_rfl

/-- The actual normalized finite-horizon law on compact-open continuous paths. -/
def signedBaseDoobStoppedLaw (a : ℝ) {n : ℕ} (x : StrictY n) (T : Time) :
    Measure (Path (Fin n → ℝ)) :=
  (signedBaseDoobMeasure a x T).map (signedBaseStoppedPath a x.val T)

instance signedBaseDoobStoppedLaw_probability (a : ℝ) {n : ℕ} (x : StrictY n) (T : Time) :
    IsProbabilityMeasure (signedBaseDoobStoppedLaw a x T) := by
  unfold signedBaseDoobStoppedLaw
  infer_instance

/-- Exact clipped-path consistency, for every pair of real horizons. -/
theorem signedBaseDoobStoppedLaw_consistent (a : ℝ) {n : ℕ} (x : StrictY n)
    {s T : Time} (hsT : s ≤ T) :
    (signedBaseDoobStoppedLaw a x T).map (clipContinuousPath s) = signedBaseDoobStoppedLaw a x s := by
  rw [signedBaseDoobStoppedLaw,
    Measure.map_map (clipContinuousPath_continuous s).measurable (measurable_signedBaseStoppedPath a x.val T)]
  have he : (clipContinuousPath s) ∘ (signedBaseStoppedPath a x.val T) = signedBaseStoppedPath a x.val s := by
    funext ω
    simp only [Function.comp_apply, signedBaseStoppedPath, clipContinuousPath_comp, min_eq_left hsT]
  rw [he]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_signedBaseStoppedPath a x.val s) hA,
    signedBaseDoobStoppedLaw, Measure.map_apply (measurable_signedBaseStoppedPath a x.val s) hA]
  exact signedBaseDoobMeasure_consistent a x hsT ((measurable_signedBaseStoppedPath_past a x.val s) hA)

lemma measurableSet_signedChamberPathWindow {n : ℕ} (ℓ : Fin (n + 1)) (T : Time) :
    MeasurableSet {p : Path (Fin n → ℝ) | ∀ t : Time, t ≤ T → p t ∈ signedDualChamber ℓ} := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) (Y := Fin n → ℝ)
    (K := Icc 0 T) isCompact_Icc (isOpen_signedDualChamber ℓ)).measurableSet
  simpa [MapsTo] using h

lemma signedBaseDoobStoppedLaw_chamber (a : ℝ) {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) (T : Time) :
    ∀ᵐ p ∂signedBaseDoobStoppedLaw a ⟨x, hx.1⟩ T, ∀ t : Time, t ≤ T → p t ∈ signedDualChamber ℓ := by
  apply (ae_map_iff (measurable_signedBaseStoppedPath a x T).aemeasurable
    (measurableSet_signedChamberPathWindow ℓ T)).mpr
  filter_upwards [signedBaseDoobMeasure_chamber a ℓ x hx T] with ω hω t ht
  simpa only [signedBaseStoppedPath, clipContinuousPath_apply, min_eq_left ht] using hω t ht

/-- Actual normalized global continuous chamber law, retaining the exact finite Doob law
at every real horizon. This statement does not assert the still-separate weak SDE identification. -/
theorem exists_signedBaseGlobalDoobLaw (a : ℝ) {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) :
    ∃ Q : Measure (Path (Fin n → ℝ)), IsProbabilityMeasure Q ∧
      (∀ T : Time, Q.map (clipContinuousPath T) = signedBaseDoobStoppedLaw a ⟨x, hx.1⟩ T) ∧
      ∀ᵐ p ∂Q, ∀ t : Time, p t ∈ signedDualChamber ℓ := by
  obtain ⟨Q, hprob, hQ, hch⟩ := exists_globalContinuousPathLaw_property
    (fun k : ℕ => signedBaseDoobStoppedLaw a ⟨x, hx.1⟩ k)
    (fun k m hkm => signedBaseDoobStoppedLaw_consistent a ⟨x, hx.1⟩ (by exact_mod_cast hkm))
    (fun _ y => y ∈ signedDualChamber ℓ)
    (fun k => signedBaseDoobStoppedLaw_chamber a ℓ x hx k)
  refine ⟨Q, hprob, ?_, hch⟩
  intro T
  obtain ⟨k, hk⟩ := exists_nat_ge T
  have hclip : clipContinuousPath T ∘ clipContinuousPath (k : Time) =
      (clipContinuousPath T : Path (Fin n → ℝ) → Path (Fin n → ℝ)) := by
    funext p
    rw [Function.comp_apply, clipContinuousPath_comp, min_eq_left hk]
  calc
    Q.map (clipContinuousPath T) = (Q.map (clipContinuousPath (k : Time))).map (clipContinuousPath T) := by
      rw [Measure.map_map (clipContinuousPath_continuous T).measurable (clipContinuousPath_continuous k).measurable, hclip]
    _ = _ := by rw [hQ k]; exact signedBaseDoobStoppedLaw_consistent a ⟨x, hx.1⟩ hk

/-- A fixed actual global killed-Doob path probability. -/
def signedBaseGlobalDoobLaw (a : ℝ) {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) : Measure (Path (Fin n → ℝ)) :=
  Classical.choose (exists_signedBaseGlobalDoobLaw a ℓ x hx)

 theorem signedBaseGlobalDoobLaw_spec (a : ℝ) {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) :
    IsProbabilityMeasure (signedBaseGlobalDoobLaw a ℓ x hx) ∧
      (∀ T : Time, (signedBaseGlobalDoobLaw a ℓ x hx).map (clipContinuousPath T) =
        signedBaseDoobStoppedLaw a ⟨x, hx.1⟩ T) ∧
      ∀ᵐ p ∂signedBaseGlobalDoobLaw a ℓ x hx, ∀ t : Time, p t ∈ signedDualChamber ℓ :=
  Classical.choose_spec (exists_signedBaseGlobalDoobLaw a ℓ x hx)

instance signedBaseGlobalDoobLaw_probability (a : ℝ) {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) :
    IsProbabilityMeasure (signedBaseGlobalDoobLaw a ℓ x hx) :=
  (signedBaseGlobalDoobLaw_spec a ℓ x hx).1

/-- Exact physical-time finite-horizon identity of the global law. -/
theorem signedBaseGlobalDoobLaw_clipped (a : ℝ) {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) (T : Time) :
    (signedBaseGlobalDoobLaw a ℓ x hx).map (clipContinuousPath T) =
      (signedBaseDoobMeasure a ⟨x, hx.1⟩ T).map
        (fun ω => clipContinuousPath T (signedBaseGeometricPath a x ω)) :=
  (signedBaseGlobalDoobLaw_spec a ℓ x hx).2.1 T

/-- The constructed global law starts at the prescribed mixed-sign row. -/
theorem signedBaseGlobalDoobLaw_start (a : ℝ) {n : ℕ} (ℓ : Fin (n + 1))
    (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ) :
    ∀ᵐ p ∂signedBaseGlobalDoobLaw a ℓ x hx, p 0 = x := by
  have hm : MeasurableSet {p : Path (Fin n → ℝ) | p 0 = x} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  have hz : ∀ᵐ p ∂signedBaseDoobStoppedLaw a ⟨x, hx.1⟩ 0, p 0 = x := by
    apply (ae_map_iff (measurable_signedBaseStoppedPath a x 0).aemeasurable hm).mpr
    exact Eventually.of_forall fun ω => by simp [signedBaseStoppedPath, clipContinuousPath_apply]
  rw [← (signedBaseGlobalDoobLaw_spec a ℓ x hx).2.1 0] at hz
  exact (ae_of_ae_map (clipContinuousPath_continuous 0).measurable.aemeasurable hz).mono
    (fun p hp => by simpa only [clipContinuousPath_apply, min_self] using hp)

/-- Independence of the full signed geometric coordinate paths, on the actual base space. -/
theorem signedBaseGeometricPath_independent (a : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    iIndepFun (fun i ω t => signedBaseGeometricPath a x ω t i) (constructedLogBrownianMeasure n) := by
  have h := (constructedLogBrownianDriver_independent n).comp
    (fun i (w : Time → ℝ) (t : Time) => x i * Real.exp
      (glLogDrift (-2 * a) n * ((2 * t : Time) : ℝ) + w (2 * t)))
    (fun i => Measurable.of_eval fun t => measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_const.add (measurable_pi_apply (2 * t)))))
  simpa only [Function.comp_def, signedBaseGeometricPath, ContinuousMap.coe_mk, signedBaseLogPath_apply] using h

/-- The actual signed scalar transition density is the law of each base coordinate. -/
theorem signedBaseGeometricPath_scalar_hasLaw (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    {t : Time} (ht : t ≠ 0) (i : Fin n) (hx : x i ≠ 0) :
    HasLaw (fun ω => signedBaseGeometricPath a x ω t i)
      (volume.withDensity (fun y => ENNReal.ofReal (signedDualScalarDensity a n t (x i) y)))
      (constructedLogBrownianMeasure n) := by
  have hG : HasLaw (fun ω => signedBaseLogPath a n ω t i)
      (gaussianReal (2 * glLogDrift (-2 * a) n * (t : ℝ)) (2 * t))
      (constructedLogBrownianMeasure n) := by
    have h := independentLogBrownian_hasLaw (constructedLogBrownianDriver_brownian n) (-2 * a) 0 i (2 * t)
    simpa only [glLogGaussianLaw, Pi.zero_apply, zero_add, independentLogBrownian,
      signedBaseLogPath_apply, NNReal.coe_mul, NNReal.coe_ofNat, mul_left_comm, mul_assoc] using h
  exact signedDualScalar_hasLaw a n t ht (x i) hx hG

end LaguerrePolyaEvolutions
