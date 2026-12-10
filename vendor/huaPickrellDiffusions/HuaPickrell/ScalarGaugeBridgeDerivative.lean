module

public import HuaPickrell.ScalarGauge
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! First derivatives of the potential and of the Gaussian bridge factor.
The bridge depends affinely on its initial endpoint. Both derivative passages
through the integrals use global bounds independent of the sampled path. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology Interval

namespace HuaPickrell.ScalarGauge

def betaSecondDerivative (c d y : ℝ) : ℝ :=
  -d / Real.cosh y - (2 * Real.tanh y) * betaDerivative c d y

def potentialDerivative (c d y : ℝ) : ℝ :=
  beta c d y * betaDerivative c d y / 2 + betaSecondDerivative c d y / 2

def potentialDerivativeBound (c d : ℝ) : ℝ :=
  driftBound c d ^ 2 / 2 + (|d| + 2 * driftBound c d) / 2

theorem hasDerivAt_betaDerivative (c d y : ℝ) :
    HasDerivAt (betaDerivative c d) (betaSecondDerivative c d y) y := by
  have hC : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have hnum := ((Real.hasDerivAt_sinh y).const_mul d).const_sub (c - 1)
  have h := hnum.div ((Real.hasDerivAt_cosh y).pow 2) (pow_ne_zero _ hC)
  convert h using 1 <;> try rfl
  unfold betaSecondDerivative betaDerivative
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [Pi.pow_apply]
  field_simp [hC]
  ring

theorem hasDerivAt_potential (c d y : ℝ) :
    HasDerivAt (potential c d) (potentialDerivative c d y) y := by
  have h₁ := ((hasDerivAt_beta c d y).pow 2).div_const 4
  have h₂ := (hasDerivAt_betaDerivative c d y).div_const 2
  convert h₁.add h₂ using 1 <;> try rfl
  unfold potentialDerivative
  ring

theorem continuous_potentialDerivative (c d : ℝ) : Continuous (potentialDerivative c d) := by
  have hβ := continuous_beta c d
  have hd : Continuous (betaDerivative c d) :=
    Differentiable.continuous (fun y => (hasDerivAt_betaDerivative c d y).differentiableAt)
  have hc : ∀ y : ℝ, Real.cosh y ≠ 0 := fun y => (Real.cosh_pos y).ne'
  unfold potentialDerivative betaSecondDerivative
  simp only [Real.tanh_eq_sinh_div_cosh]
  fun_prop

private theorem abs_betaSecondDerivative_le (c d y : ℝ) :
    |betaSecondDerivative c d y| ≤ |d| + 2 * driftBound c d := by
  unfold betaSecondDerivative
  have hC := Real.cosh_pos y
  have hD : 0 ≤ driftBound c d := by unfold driftBound; positivity
  calc
    _ ≤ |-d / Real.cosh y| + |(2 * Real.tanh y) * betaDerivative c d y| := abs_sub _ _
    _ = |d| / Real.cosh y + 2 * |Real.tanh y| * |betaDerivative c d y| := by
      rw [abs_div, abs_neg, abs_of_pos hC, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (2 : ℝ) ≥ 0)]
    _ ≤ _ := by
      refine add_le_add ((div_le_iff₀ hC).mpr (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh y))) ?_
      apply mul_le_mul
      · simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one y).le (by norm_num : 0 ≤ (2 : ℝ))
      · exact abs_betaDerivative_le c d y
      · exact abs_nonneg _
      · positivity

theorem abs_potentialDerivative_le (c d y : ℝ) :
    |potentialDerivative c d y| ≤ potentialDerivativeBound c d := by
  unfold potentialDerivative potentialDerivativeBound
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_div, abs_mul, abs_of_nonneg (by norm_num : (2 : ℝ) ≥ 0)]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by norm_num))
    (div_le_div_of_nonneg_right (abs_betaSecondDerivative_le c d y) (by norm_num))
  rw [pow_two]
  exact mul_le_mul (abs_beta_le c d y) (abs_betaDerivative_le c d y)
    (abs_nonneg _) (by unfold driftBound; positivity)

def bridgeEnergyStartDerivative (DV : ℝ → ℝ) (t : Time) (x y : ℝ) (w : WienerPath) : ℝ :=
  ∫ u in (0 : ℝ)..1, DV (bridgePoint t x y w u) * (1 - u)

def bridgeWeightStartDerivative (V DV : ℝ → ℝ) (t : Time) (x y : ℝ) (w : WienerPath) : ℝ :=
  -(t : ℝ) * bridgeEnergyStartDerivative DV t x y w * bridgeWeight V t x y w

def bridgeExpectationStartDerivative (V DV : ℝ → ℝ) (t : Time) (x y : ℝ) : ℝ :=
  ∫ w, bridgeWeightStartDerivative V DV t x y w ∂wienerMeasure

private theorem hasDerivAt_bridgePoint_start (t : Time) (x y : ℝ) (w : WienerPath) (u : ℝ) :
    HasDerivAt (fun z => bridgePoint t z y w u) (1 - u) x := by
  have h := (((hasDerivAt_id x).const_mul (1 - u)).add_const (u * y)).add_const
    (Real.sqrt (2 * (t : ℝ)) * (w u.toNNReal - u * w 1))
  simpa only [bridgePoint, mul_one, id_eq] using h

private theorem norm_weightedSlope_le (DV : ℝ → ℝ) {C : ℝ} (hC : ∀ z, |DV z| ≤ C)
    (z : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ‖DV z * (1 - u)‖ ≤ C := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hu.1])).trans (hC z)

theorem abs_bridgeEnergyStartDerivative_le (DV : ℝ → ℝ) {C : ℝ}
    (hC : ∀ z, |DV z| ≤ C) (t : Time) (x y : ℝ) (w : WienerPath) :
    |bridgeEnergyStartDerivative DV t x y w| ≤ C := by
  simpa [bridgeEnergyStartDerivative, Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun u => DV (bridgePoint t x y w u) * (1 - u)) (fun u hu => by
        rw [uIoc_of_le zero_le_one] at hu
        exact norm_weightedSlope_le DV hC _ ⟨hu.1.le, hu.2⟩))

theorem hasDerivAt_bridgeEnergy_start (V DV : ℝ → ℝ)
    (hV : ∀ z, HasDerivAt V (DV z) z) (hDV : Continuous DV)
    {C : ℝ} (hC : ∀ z, |DV z| ≤ C) (t : Time) (x y : ℝ) (w : WienerPath) :
    HasDerivAt (fun z => bridgeEnergy V t z y w) (bridgeEnergyStartDerivative DV t x y w) x := by
  have hVcont : Continuous V :=
    Differentiable.continuous (fun z => (hV z).differentiableAt)
  let F := fun z u => V (bridgePoint t z y w u)
  let DF := fun z u => DV (bridgePoint t z y w u) * (1 - u)
  have hm (z : ℝ) : Continuous (F z) := hVcont.comp (continuous_bridgePoint_timeFraction _ _ _ _)
  have hd (z : ℝ) : Continuous (DF z) :=
    (hDV.comp (continuous_bridgePoint_timeFraction _ _ _ _)).mul (continuous_const.sub continuous_id)
  have hi : Integrable (F x) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hm x).continuousOn.integrableOn_compact isCompact_Icc
  have hderiv : HasDerivAt
      (fun z => ∫ u in Icc (0 : ℝ) 1, F z u) (∫ u in Icc (0 : ℝ) 1, DF x u) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := DF) (bound := fun _ => C) (s := univ)
      univ_mem (Eventually.of_forall fun z => (hm z).aestronglyMeasurable) hi
      (hd x).aestronglyMeasurable ?_ (integrableOn_const measure_Icc_lt_top.ne) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      intro z _
      exact norm_weightedSlope_le DV hC _ hu
    · exact Eventually.of_forall fun u z _ =>
        (hV (bridgePoint t z y w u)).comp z (hasDerivAt_bridgePoint_start t z y w u)
  simpa only [bridgeEnergy, bridgeEnergyStartDerivative, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc, F, DF] using hderiv

private theorem continuous_bridgeEnergyStartDerivative (DV : ℝ → ℝ)
    (hDV : Continuous DV) {C : ℝ} (hC : ∀ z, |DV z| ≤ C) (t : Time) :
    Continuous (fun p : (ℝ × ℝ) × WienerPath => bridgeEnergyStartDerivative DV t p.1.1 p.1.2 p.2) := by
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => C)
  · intro p
    exact ((hDV.comp (continuous_bridgePoint_timeFraction t p.1.1 p.1.2 p.2)).mul
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact fun p => Eventually.of_forall fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      exact norm_weightedSlope_le DV hC _ ⟨hu.1.le, hu.2⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun u _ =>
      (hDV.comp (continuous_bridgePoint_params t u)).mul continuous_const

private theorem hasDerivAt_bridgeWeight_start (V DV : ℝ → ℝ)
    (hV : ∀ z, HasDerivAt V (DV z) z) (hDV : Continuous DV)
    {C : ℝ} (hC : ∀ z, |DV z| ≤ C) (t : Time) (x y : ℝ) (w : WienerPath) :
    HasDerivAt (fun z => bridgeWeight V t z y w) (bridgeWeightStartDerivative V DV t x y w) x := by
  have h := ((hasDerivAt_bridgeEnergy_start V DV hV hDV hC t x y w).const_mul (-(t : ℝ))).exp
  convert h using 1 <;> try rfl
  unfold bridgeWeightStartDerivative bridgeWeight
  ring

private theorem continuous_bridgeWeightStartDerivative (V DV : ℝ → ℝ)
    (hV : Continuous V) (hDV : Continuous DV) {C D : ℝ}
    (hC : ∀ z, |V z| ≤ C) (hD : ∀ z, |DV z| ≤ D) (t : Time) :
    Continuous (fun p : (ℝ × ℝ) × WienerPath => bridgeWeightStartDerivative V DV t p.1.1 p.1.2 p.2) :=
  ((continuous_bridgeEnergyStartDerivative DV hDV hD t).const_mul (-(t : ℝ))).mul
    (continuous_bridgeWeight V hV hC t)

theorem abs_bridgeWeightStartDerivative_le (V DV : ℝ → ℝ) {C D : ℝ}
    (hC : ∀ z, |V z| ≤ C) (hD : ∀ z, |DV z| ≤ D)
    (t : Time) (x y : ℝ) (w : WienerPath) :
    |bridgeWeightStartDerivative V DV t x y w| ≤ (t : ℝ) * D * Real.exp ((t : ℝ) * C) := by
  have hp : 0 ≤ bridgeWeight V t x y w := Real.exp_nonneg _
  unfold bridgeWeightStartDerivative
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg t.coe_nonneg, abs_of_nonneg hp]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (abs_bridgeEnergyStartDerivative_le DV hD t x y w) t.coe_nonneg)
    (bridgeWeight_bounds V hC t x y w).2 hp
    (mul_nonneg t.coe_nonneg ((abs_nonneg (DV 0)).trans (hD 0)))

theorem hasDerivAt_bridgeExpectation_start (V DV : ℝ → ℝ)
    (hV : ∀ z, HasDerivAt V (DV z) z) (hDV : Continuous DV)
    {C D : ℝ} (hC : ∀ z, |V z| ≤ C) (hD : ∀ z, |DV z| ≤ D)
    (t : Time) (x y : ℝ) :
    HasDerivAt (fun z => bridgeExpectation V t z y) (bridgeExpectationStartDerivative V DV t x y) x := by
  have hVcont : Continuous V :=
    Differentiable.continuous (fun z => (hV z).differentiableAt)
  have h₁ (z : ℝ) := integrable_bridgeWeight V hVcont hC t z y
  have h₂ : Continuous (bridgeWeightStartDerivative V DV t x y) :=
    (continuous_bridgeWeightStartDerivative V DV hVcont hDV hC hD t).comp
      (continuous_const.prodMk continuous_id : Continuous fun w : WienerPath => ((x, y), w))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z => bridgeWeight V t z y) (F' := fun z => bridgeWeightStartDerivative V DV t z y)
    (bound := fun _ => (t : ℝ) * D * Real.exp ((t : ℝ) * C)) (s := univ)
    univ_mem (Eventually.of_forall fun z => (h₁ z).aestronglyMeasurable) (h₁ x)
    h₂.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · exact Eventually.of_forall fun w z _ => by
      rw [Real.norm_eq_abs]
      exact abs_bridgeWeightStartDerivative_le V DV hC hD t z y w
  · exact Eventually.of_forall fun w z _ => hasDerivAt_bridgeWeight_start V DV hV hDV hD t z y w

theorem continuous_bridgeExpectationStartDerivative (V DV : ℝ → ℝ)
    (hV : Continuous V) (hDV : Continuous DV) {C D : ℝ}
    (hC : ∀ z, |V z| ≤ C) (hD : ∀ z, |DV z| ≤ D) (t : Time) :
    Continuous (fun p : ℝ × ℝ => bridgeExpectationStartDerivative V DV t p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hW := continuous_bridgeWeightStartDerivative V DV hV hDV hC hD t
  apply continuousAt_of_dominated (bound := fun _ => (t : ℝ) * D * Real.exp ((t : ℝ) * C))
  · exact Eventually.of_forall fun q => ((hW.comp
      (continuous_const.prodMk continuous_id : Continuous fun w : WienerPath => (q, w))).aestronglyMeasurable)
  · exact Eventually.of_forall fun q => Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact abs_bridgeWeightStartDerivative_le V DV hC hD t q.1 q.2 w
  · exact integrable_const _
  · exact Eventually.of_forall fun w => ((hW.comp
      (continuous_id.prodMk continuous_const : Continuous fun q : ℝ × ℝ => (q, w))).continuousAt)

theorem abs_bridgeExpectationStartDerivative_le (V DV : ℝ → ℝ) {C D : ℝ}
    (hC : ∀ z, |V z| ≤ C) (hD : ∀ z, |DV z| ≤ D) (t : Time) (x y : ℝ) :
    |bridgeExpectationStartDerivative V DV t x y| ≤ (t : ℝ) * D * Real.exp ((t : ℝ) * C) := by
  simpa only [bridgeExpectationStartDerivative, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := wienerMeasure) (f := bridgeWeightStartDerivative V DV t x y)
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact abs_bridgeWeightStartDerivative_le V DV hC hD t x y w)

end HuaPickrell.ScalarGauge
