module

public import HuaPickrell.Lamperti
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.MeanValue

/-! Scalar Siegmund duality through the additive Lamperti equations. The deterministic
reversal below uses the same ordinary substitution as MatrixBougerol.OrdinaryTimeReversal.
That project's BrownianTimeReversal.reversal_hasLaw and
ExtendedBrownianReversal.extendedReversal_isBrownianReal establish noise-law reversal,
but no filtration or endpoint-law adapter is imported or postulated here. 
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace HuaPickrell
namespace ScalarSiegmund

set_option backward.isDefEq.respectTransparency false

/-- The scalar drift after the `arsinh` change of coordinates and its Itô correction. -/
noncomputable def lampertiDrift (b : ℝ → ℝ) (y : ℝ) : ℝ :=
  (b (Real.sinh y) - Real.sinh y) / Real.cosh y

noncomputable def hpLampertiDrift (s : ℂ) (n : ℕ) (y : ℝ) : ℝ :=
  (1 - 2 * (n : ℝ) - 2 * s.re) * Real.tanh y + 2 * s.im / Real.cosh y

theorem lampertiDrift_primal (s : ℂ) (n : ℕ) (y : ℝ) :
    lampertiDrift (drift s n) y = hpLampertiDrift s n y := by
  rw [lampertiDrift, hpLampertiDrift, drift, Real.tanh_eq_sinh_div_cosh]
  ring

theorem primal_add_dual_drift (s : ℂ) (n : ℕ) (x : ℝ) :
    drift s n x + dualDrift s n x = 2 * x := by
  unfold drift dualDrift
  ring

/-- At the same level the additive primal and dual Lamperti drifts are negatives. -/
theorem lampertiDrift_dual (s : ℂ) (n : ℕ) :
    lampertiDrift (dualDrift s n) = -hpLampertiDrift s n := by
  funext y
  change lampertiDrift (dualDrift s n) y = -(hpLampertiDrift s n y)
  rw [← lampertiDrift_primal]
  unfold lampertiDrift drift dualDrift
  ring

/-- The driving path may be nowhere differentiable; only its increments enter. -/
def IsAdditiveSolution (b w X : ℝ → ℝ) (T : ℝ) : Prop :=
  Continuous X ∧ ∀ t ∈ Icc (0 : ℝ) T,
    X t = X 0 + (w t - w 0) + ∫ u in (0 : ℝ)..t, b (X u)

noncomputable def reverseDriver (w : ℝ → ℝ) (T : ℝ) (u : ℝ) : ℝ := w (T - u) - w T

noncomputable def reversePath (X : ℝ → ℝ) (T : ℝ) (u : ℝ) : ℝ := X (T - u)

@[simp] theorem reverseDriver_zero (w : ℝ → ℝ) (T : ℝ) : reverseDriver w T 0 = 0 := by
  simp [reverseDriver]

@[simp] theorem reversePath_zero (X : ℝ → ℝ) (T : ℝ) : reversePath X T 0 = X T := by
  simp [reversePath]

@[simp] theorem reversePath_terminal (X : ℝ → ℝ) (T : ℝ) : reversePath X T T = X 0 := by
  simp [reversePath]

/-- Reversing an additive equation changes the drift to its negative and
the noise to `w(T-u)-w(T)`. No stochastic integral is reversed. -/
theorem reverse_additive_solution {b w X : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hb : Continuous b) (hX : IsAdditiveSolution b w X T) :
    IsAdditiveSolution (-b) (reverseDriver w T) (reversePath X T) T := by
  have hbi : Continuous (fun u => b (X u)) := hb.comp hX.1
  refine ⟨hX.1.comp (continuous_const.sub continuous_id), ?_⟩
  intro u hu
  have hTu : T - u ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
  have hXT := hX.2 T ⟨hT, le_rfl⟩
  have hXTu := hX.2 (T - u) hTu
  have hsplit : (∫ v in (0 : ℝ)..(T - u), b (X v)) +
      (∫ v in (T - u)..T, b (X v)) = ∫ v in (0 : ℝ)..T, b (X v) :=
    intervalIntegral.integral_add_adjacent_intervals (hbi.intervalIntegrable _ _)
      (hbi.intervalIntegrable _ _)
  have hrev : (∫ v in (0 : ℝ)..u, (-b) (reversePath X T v)) =
      -(∫ v in (T - u)..T, b (X v)) := by
    change (∫ v in (0 : ℝ)..u, -(b (X (T - v)))) = _
    rw [intervalIntegral.integral_neg]
    congr 1
    simpa only [sub_zero] using
      (intervalIntegral.integral_comp_sub_left (fun v => b (X v)) T (a := (0 : ℝ)) (b := u))
  rw [hrev, reversePath_zero, reverseDriver_zero]
  change X (T - u) = X T + ((w (T - u) - w T) - 0) - _
  linarith

/-- A differentiable difference with a Lipschitz-type derivative bound cannot
hit zero unless its initial value was already zero. -/
theorem zero_initial_of_zero_at {d d' : ℝ → ℝ} {T K t : ℝ}
    (hd : Continuous d) (hderiv : ∀ u ∈ Icc (0 : ℝ) T, HasDerivAt d (d' u) u)
    (hbound : ∀ u ∈ Icc (0 : ℝ) T, ‖d' u‖ ≤ K * ‖d u‖)
    (ht : t ∈ Icc (0 : ℝ) T) (hzero : d t = 0) : d 0 = 0 := by
  let e := fun u : ℝ => d (t - u)
  let e' := fun u : ℝ => -d' (t - u)
  have he : Continuous e := hd.comp (continuous_const.sub continuous_id)
  have hederiv (u : ℝ) (hu : u ∈ Ico (0 : ℝ) t) :
      HasDerivWithinAt e (e' u) (Ici u) u := by
    have htu : t - u ∈ Icc (0 : ℝ) T := ⟨by linarith [hu.2], by linarith [hu.1, ht.2]⟩
    have h := (hderiv (t - u) htu).comp u ((hasDerivAt_const u t).sub (hasDerivAt_id u))
    simpa [e, e', Function.comp_def] using h.hasDerivWithinAt
  have hebound (u : ℝ) (hu : u ∈ Ico (0 : ℝ) t) : ‖e' u‖ ≤ K * ‖e u‖ := by
    have htu : t - u ∈ Icc (0 : ℝ) T := ⟨by linarith [hu.2], by linarith [hu.1, ht.2]⟩
    simpa only [e, e', norm_neg] using hbound (t - u) htu
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    he.continuousOn hederiv (show e 0 = 0 by simpa [e] using hzero) hebound t ⟨ht.1, le_rfl⟩
  simpa only [e, sub_self] using h

theorem nonpos_iff_initial_of_derivative_bound {d d' : ℝ → ℝ} {T K : ℝ}
    (hT : 0 ≤ T) (hd : Continuous d)
    (hderiv : ∀ u ∈ Icc (0 : ℝ) T, HasDerivAt d (d' u) u)
    (hbound : ∀ u ∈ Icc (0 : ℝ) T, ‖d' u‖ ≤ K * ‖d u‖) :
    d T ≤ 0 ↔ d 0 ≤ 0 := by
  have hforward (hzero : d 0 = 0) : d T = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hd.continuousOn
      (fun u hu => (hderiv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) hzero
      (fun u hu => hbound u ⟨hu.1, hu.2.le⟩) T ⟨hT, le_rfl⟩
  constructor
  · intro hterminal
    by_contra hi
    have hinit : 0 < d 0 := lt_of_not_ge hi
    obtain ⟨t, ht, hzero⟩ := isPreconnected_Icc.intermediate_value₂
      (a := (0 : ℝ)) (b := T) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
      continuousOn_const hd.continuousOn hinit.le hterminal
    exact hinit.ne' (zero_initial_of_zero_at hd hderiv hbound ht hzero.symm)
  · intro hinit
    by_contra ht
    have hterminal : 0 < d T := lt_of_not_ge ht
    obtain ⟨t, ht, hzero⟩ := isPreconnected_Icc.intermediate_value₂
      (a := (0 : ℝ)) (b := T) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
      hd.continuousOn continuousOn_const hinit hterminal.le
    have hzero0 := zero_initial_of_zero_at hd hderiv hbound ht hzero
    exact hterminal.ne' (hforward hzero0)

/-- Under a common additive driver, scalar Lipschitz flows preserve and reflect order. -/
theorem same_driver_order_iff {b w X Y : ℝ → ℝ} {T : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hb : LipschitzWith K b)
    (hX : IsAdditiveSolution b w X T) (hY : IsAdditiveSolution b w Y T) :
    X T ≤ Y T ↔ X 0 ≤ Y 0 := by
  have hbx : Continuous (fun u => b (X u)) := hb.continuous.comp hX.1
  have hby : Continuous (fun u => b (Y u)) := hb.continuous.comp hY.1
  have hbi : Continuous (fun u => b (X u) - b (Y u)) := hbx.sub hby
  let d := fun t : ℝ => X 0 - Y 0 + ∫ u in (0 : ℝ)..t, b (X u) - b (Y u)
  have hderiv (t : ℝ) : HasDerivAt d (b (X t) - b (Y t)) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hbi.intervalIntegrable (0 : ℝ) t)
      hbi.stronglyMeasurable.stronglyMeasurableAtFilter hbi.continuousAt
    simpa only [d, zero_add] using! (hasDerivAt_const t (X 0 - Y 0)).add hi
  have hd : Continuous d := continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : d t = X t - Y t := by
    dsimp [d]
    rw [intervalIntegral.integral_sub (hbx.intervalIntegrable _ _) (hby.intervalIntegrable _ _)]
    linarith [hX.2 t ht, hY.2 t ht]
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖b (X t) - b (Y t)‖ ≤ (K : ℝ) * ‖d t‖ := by
    rw [heq t ht]
    simpa only [dist_eq_norm] using hb.dist_le_mul (X t) (Y t)
  have horder := nonpos_iff_initial_of_derivative_bound hT hd (fun t _ => hderiv t) hbound
  rw [heq T ⟨hT, le_rfl⟩, heq 0 ⟨le_rfl, hT⟩, sub_nonpos, sub_nonpos] at horder
  exact horder

/-- The deterministic Siegmund event identity for the reversed additive equation. -/
theorem terminal_order_reversal {b w X Z : ℝ → ℝ} {T : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hb : LipschitzWith K b)
    (hX : IsAdditiveSolution b w X T)
    (hZ : IsAdditiveSolution (-b) (reverseDriver w T) Z T) :
    X T ≤ Z 0 ↔ X 0 ≤ Z T := by
  have hR := reverse_additive_solution hT hb.continuous hX
  have horder := same_driver_order_iff hT hb.neg hR hZ
  simpa only [reversePath_zero, reversePath_terminal] using horder.symm

/-- Law-level CDF transfer: the missing probabilistic bridge is exactly the
realization of the dual endpoint law on the reversed driver. -/
theorem cdf_eq_tail_of_reversed_realization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {μ ν : Measure ℝ} {b : ℝ → ℝ} {K : ℝ≥0} {T x y : ℝ}
    (hT : 0 ≤ T) (hb : LipschitzWith K b)
    (w X Z : ℝ → Ω → ℝ)
    (hXlaw : HasLaw (X T) μ P) (hZlaw : HasLaw (Z T) ν P)
    (hpaths : ∀ᵐ ω ∂P,
      IsAdditiveSolution b (fun t => w t ω) (fun t => X t ω) T ∧
      IsAdditiveSolution (-b) (reverseDriver (fun t => w t ω) T) (fun t => Z t ω) T ∧
      X 0 ω = x ∧ Z 0 ω = y) : μ (Iic y) = ν (Ici x) := by
  have hevents : {ω | X T ω ≤ y} =ᵐ[P] {ω | x ≤ Z T ω} := by
    filter_upwards [hpaths] with ω hω
    have heq := terminal_order_reversal hT hb hω.1 hω.2.1
    rw [hω.2.2.1, hω.2.2.2] at heq
    exact propext heq
  exact (hXlaw.measure_eq (p := fun v => v ≤ y) measurableSet_Iic).symm.trans
    ((measure_congr hevents).trans (hZlaw.measure_eq (p := fun v => x ≤ v) measurableSet_Ici))

/-- Precise remaining probabilistic input for a pair of scalar endpoint laws.
It asks for actual additive paths and their laws, rather than a CDF identity. -/
def ReversedEndpointRealization (b : ℝ → ℝ) (T x y : ℝ) (μ ν : Measure ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ w X Z : ℝ → Ω → ℝ,
      HasLaw (X T) μ P ∧ HasLaw (Z T) ν P ∧
      ∀ᵐ ω ∂P,
        IsAdditiveSolution b (fun t => w t ω) (fun t => X t ω) T ∧
        IsAdditiveSolution (-b) (reverseDriver (fun t => w t ω) T) (fun t => Z t ω) T ∧
        X 0 ω = x ∧ Z 0 ω = y

theorem cdf_eq_tail_of_realization {b : ℝ → ℝ} {K : ℝ≥0} {T x y : ℝ}
    {μ ν : Measure ℝ} (hT : 0 ≤ T) (hb : LipschitzWith K b)
    (h : ReversedEndpointRealization b T x y μ ν) : μ (Iic y) = ν (Ici x) := by
  obtain ⟨Ω, mΩ, P, _, w, X, Z, hX, hZ, hpaths⟩ := h
  exact cdf_eq_tail_of_reversed_realization P hT hb w X Z hX hZ hpaths

private theorem hasDerivAt_arsinh_cosh (x : ℝ) :
    HasDerivAt Real.arsinh (Real.cosh (Real.arsinh x))⁻¹ x := by
  rw [Real.cosh_arsinh]
  exact Real.hasDerivAt_arsinh x

private theorem arsinh_second_at_sinh (y : ℝ) :
    deriv (deriv Real.arsinh) (Real.sinh y) = -Real.sinh y / Real.cosh y ^ 3 := by
  have h : deriv Real.arsinh = fun x => (Real.cosh (Real.arsinh x))⁻¹ :=
    funext fun x => (hasDerivAt_arsinh_cosh x).deriv
  rw [h]
  have hc := (Real.hasDerivAt_cosh (Real.arsinh (Real.sinh y))).comp _
    (hasDerivAt_arsinh_cosh (Real.sinh y))
  have hi : deriv (fun x => (Real.cosh (Real.arsinh x))⁻¹) (Real.sinh y) = _ :=
    (hc.inv (Real.cosh_pos _).ne').deriv
  rw [hi]
  simp only [Function.comp_apply, Real.arsinh_sinh]
  field_simp [(Real.cosh_pos y).ne']

/-- The rational Lamperti drift includes the complete second-order Itô correction. -/
theorem lampertiDrift_eq_ito_coefficient (b : ℝ → ℝ) (y : ℝ) :
    a (Real.sinh y) * deriv (deriv Real.arsinh) (Real.sinh y) +
      deriv Real.arsinh (Real.sinh y) * b (Real.sinh y) = lampertiDrift b y := by
  rw [arsinh_second_at_sinh, (hasDerivAt_arsinh_cosh (Real.sinh y)).deriv,
    Real.arsinh_sinh, lampertiDrift, a, ← Real.cosh_sq']
  field_simp [(Real.cosh_pos y).ne']
  ring

theorem hp_lamperti_coefficients (s : ℂ) (n : ℕ) (y : ℝ) :
    deriv Real.arsinh (Real.sinh y) * sigma (Real.sinh y) = Real.sqrt 2 ∧
    (a (Real.sinh y) * deriv (deriv Real.arsinh) (Real.sinh y) +
      deriv Real.arsinh (Real.sinh y) * drift s n (Real.sinh y) = hpLampertiDrift s n y) ∧
    (a (Real.sinh y) * deriv (deriv Real.arsinh) (Real.sinh y) +
      deriv Real.arsinh (Real.sinh y) * dualDrift s n (Real.sinh y) = -hpLampertiDrift s n y) := by
  refine ⟨lamperti_diffusion y, ?_, ?_⟩
  · rw [lampertiDrift_eq_ito_coefficient, lampertiDrift_primal]
  · rw [lampertiDrift_eq_ito_coefficient, lampertiDrift_dual]
    rfl

noncomputable def hpLipschitzConstant (s : ℂ) (n : ℕ) : ℝ≥0 :=
  ⟨|1 - 2 * (n : ℝ) - 2 * s.re| + |2 * s.im|, by positivity⟩

/-- The scalar additive HP drift is globally Lipschitz for every complex parameter. -/
theorem hpLampertiDrift_lipschitz (s : ℂ) (n : ℕ) :
    LipschitzWith (hpLipschitzConstant s n) (hpLampertiDrift s n) := by
  let A := 1 - 2 * (n : ℝ) - 2 * s.re
  let C := 2 * s.im
  have hfun : hpLampertiDrift s n = fun y => (A * Real.sinh y + C) / Real.cosh y := by
    funext y
    rw [hpLampertiDrift, Real.tanh_eq_sinh_div_cosh]
    dsimp [A, C]
    ring
  have hd (y : ℝ) : HasDerivAt (hpLampertiDrift s n)
      ((A - C * Real.sinh y) / Real.cosh y ^ 2) y := by
    rw [hfun]
    have h := (((Real.hasDerivAt_sinh y).const_mul A).add_const C).div
      (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
    convert h using 1
    field_simp [(Real.cosh_pos y).ne']
    nlinarith [congrArg (fun z : ℝ => A * z) (Real.cosh_sq_sub_sinh_sq y)]
  apply lipschitzWith_of_nnnorm_deriv_le (fun y => (hd y).differentiableAt)
  intro y
  apply NNReal.coe_le_coe.mp
  change ‖deriv (hpLampertiDrift s n) y‖ ≤ |A| + |C|
  rw [(hd y).deriv, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (Real.cosh_pos y))]
  apply (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos y))).2
  have hc : 1 ≤ Real.cosh y ^ 2 := by nlinarith [Real.one_le_cosh y]
  have hs : |Real.sinh y| ≤ Real.cosh y ^ 2 := by
    have heq := Real.cosh_sq_sub_sinh_sq y
    have habs : |Real.sinh y| ^ 2 = Real.sinh y ^ 2 := sq_abs _
    nlinarith [abs_nonneg (Real.sinh y), sq_nonneg (|Real.sinh y| - 1 / 2)]
  calc
    |A - C * Real.sinh y| ≤ |A| + |C| * |Real.sinh y| := by
      simpa only [abs_mul] using abs_sub A (C * Real.sinh y)
    _ ≤ |A| * Real.cosh y ^ 2 + |C| * Real.cosh y ^ 2 :=
      add_le_add (by nlinarith [abs_nonneg A]) (mul_le_mul_of_nonneg_left hs (abs_nonneg C))
    _ = (|A| + |C|) * Real.cosh y ^ 2 := by ring

/-- The Lamperti-coordinate CDF equality transports back to the original real line. -/
theorem hp_cdf_eq_tail_of_realization (s : ℂ) (n : ℕ) {T x y : ℝ}
    {μ ν : Measure ℝ} (hT : 0 ≤ T)
    (h : ReversedEndpointRealization (hpLampertiDrift s n) T (Real.arsinh x) (Real.arsinh y)
      (μ.map Real.arsinh) (ν.map Real.arsinh)) : μ (Iic y) = ν (Ici x) := by
  have heq := cdf_eq_tail_of_realization hT (hpLampertiDrift_lipschitz s n) h
  rw [Measure.map_apply Real.continuous_arsinh.measurable measurableSet_Iic,
    Measure.map_apply Real.continuous_arsinh.measurable measurableSet_Ici] at heq
  have hleft : Real.arsinh ⁻¹' Iic (Real.arsinh y) = Iic y := by
    ext z
    exact Real.arsinh_strictMono.le_iff_le
  have hright : Real.arsinh ⁻¹' Ici (Real.arsinh x) = Ici x := by
    ext z
    exact Real.arsinh_strictMono.le_iff_le
  rw [hleft, hright] at heq
  exact heq

/-- Endpoint realizations give the real scalar-density CDF duality used in §8. -/
theorem hp_density_cdf_duality (s : ℂ) (n : ℕ) {T x y : ℝ}
    (p q : ℝ → ℝ) (hT : 0 ≤ T) (hp : Integrable p volume) (hq : Integrable q volume)
    (hp0 : ∀ u, 0 ≤ p u) (hq0 : ∀ u, 0 ≤ q u)
    (h : ReversedEndpointRealization (hpLampertiDrift s n) T (Real.arsinh x) (Real.arsinh y)
      (((volume : Measure ℝ).withDensity (fun u => ENNReal.ofReal (p u))).map Real.arsinh)
      (((volume : Measure ℝ).withDensity (fun u => ENNReal.ofReal (q u))).map Real.arsinh)) :
    (∫ u in Iic y, p u) = ∫ u in Ici x, q u := by
  have heq := hp_cdf_eq_tail_of_realization s n hT h
  rw [withDensity_apply _ measurableSet_Iic,
    withDensity_apply _ measurableSet_Ici] at heq
  rw [← ofReal_integral_eq_lintegral_ofReal hp.restrict (Filter.Eventually.of_forall hp0),
    ← ofReal_integral_eq_lintegral_ofReal hq.restrict (Filter.Eventually.of_forall hq0)] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp0) (integral_nonneg hq0)).mp heq

/-- Precise remaining reversed-driver endpoint-law input for the scalar HP kernels.
The additive driver includes the factor `√2`. -/
def HPReversedRealizationInput (s : ℂ) (n : ℕ) (p q : TransitionDensity) : Prop :=
  ∀ t : Time, 0 < t → ∀ x y : ℝ,
    ReversedEndpointRealization (hpLampertiDrift s n) (t : ℝ) (Real.arsinh x) (Real.arsinh y)
      (((volume : Measure ℝ).withDensity (fun u => ENNReal.ofReal (p t x u))).map Real.arsinh)
      (((volume : Measure ℝ).withDensity (fun u => ENNReal.ofReal (q t y u))).map Real.arsinh)

theorem scalarCDFDuality_of_reversed_realizations (s : ℂ) (n : ℕ)
    (p q : TransitionDensity) (hreal : HPReversedRealizationInput s n p q)
    (hp : ∀ t : Time, 0 < t → ∀ x, Integrable (p t x) volume)
    (hq : ∀ t : Time, 0 < t → ∀ y, Integrable (q t y) volume)
    (hp0 : ∀ t : Time, 0 < t → ∀ x u, 0 ≤ p t x u)
    (hq0 : ∀ t : Time, 0 < t → ∀ y u, 0 ≤ q t y u) :
    ∀ t : Time, 0 < t → ∀ x y,
      (∫ u in Iic y, p t x u) = ∫ u in Ici x, q t y u := by
  intro t ht x y
  exact hp_density_cdf_duality s n (p t x) (q t y) t.coe_nonneg
    (hp t ht x) (hq t ht y) (hp0 t ht x) (hq0 t ht y) (hreal t ht x y)

end ScalarSiegmund
end HuaPickrell
