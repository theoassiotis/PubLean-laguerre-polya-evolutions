module

public import OrbitalBeta.Foundations.DirichletMoments
public import OrbitalBeta.Foundations.TraceMoments
public import OrbitalBeta.Foundations.DiagonalFourthMoments
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Homogeneous polynomial moments of actual normalized independent Gamma weights.
No radial/weight independence is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators ENNReal NNReal Topology
namespace OrbitalBeta.Foundations
open Draft

lemma eval_monomial_fin {N : ℕ} (d : Fin N →₀ ℕ) (c : ℝ) (x : Fin N → ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial d c) = c * ∏ i, (x i)^(d i) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

lemma integrable_eval_gammaPi (N : ℕ) (t : PositiveTheta) (p : MvPolynomial (Fin N) ℝ) :
    Integrable (fun g => MvPolynomial.eval g p)
      (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)) := by
  let : ∀ i : Fin N, IsProbabilityMeasure (gammaMeasure t.val 1) :=
    fun _ => isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp only [eval_monomial_fin]
    exact (Integrable.fintype_prod (fun i : Fin N =>
      integrable_pow_gammaMeasure t.property zero_lt_one (d i))).const_mul c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

lemma integrable_eval_dirichletWeights {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (p : MvPolynomial (Fin N) ℝ) :
    Integrable (fun w => MvPolynomial.eval w p) (dirichletWeights N t) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp only [eval_monomial_fin]
    exact (integrable_monomial_dirichletWeights hN t d).const_mul c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

lemma integral_monomial_gammaPi (N : ℕ) (t : PositiveTheta) (d : Fin N → ℕ) :
    (∫ g : Fin N → ℝ, ∏ i, (g i)^(d i)
      ∂Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)) =
      ∏ i, Gamma (t.val + d i) / Gamma t.val := by
  let : ∀ i : Fin N, IsProbabilityMeasure (gammaMeasure t.val 1) :=
    fun _ => isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => x^(d i))]
  simp only [integral_pow_gammaMeasure t.property zero_lt_one, one_pow, mul_one]

lemma eval_eq_sum_monomials {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    MvPolynomial.eval x p = ∑ d ∈ p.support, p.coeff d * ∏ i, (x i)^(d i) := by
  simpa only [map_sum, eval_monomial_fin] using
    congrArg (MvPolynomial.eval x) (MvPolynomial.as_sum p)

/-- The exact homogeneous moment normalization for the actual Dirichlet law.
Every integrability hypothesis is proved from the monomial formulas. -/
theorem integral_homogeneous_dirichletWeights {N K : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (p : MvPolynomial (Fin N) ℝ) (hp : p.IsHomogeneous K) :
    (∫ w, MvPolynomial.eval w p ∂dirichletWeights N t) =
      (Gamma ((N:ℝ)*t.val) / Gamma ((N:ℝ)*t.val + K)) *
        ∫ g, MvPolynomial.eval g p ∂Measure.pi (fun _ : Fin N => gammaMeasure t.val 1) := by
  classical
  let : ∀ i : Fin N, IsProbabilityMeasure (gammaMeasure t.val 1) :=
    fun _ => isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  have hdeg (d : Fin N →₀ ℕ) (hd : d ∈ p.support) : (∑ i, d i) = K := by
    have h := hp.degree_eq_sum_deg_support hd
    change K = d.sum (fun _ n => n) at h
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.symm
  simp_rw [eval_eq_sum_monomials]
  rw [integral_finsetSum p.support (fun d _ =>
    (integrable_monomial_dirichletWeights hN t d).const_mul (p.coeff d)),
    integral_finsetSum p.support (fun d _ =>
      (Integrable.fintype_prod (fun i : Fin N =>
        integrable_pow_gammaMeasure t.property zero_lt_one (d i))).const_mul (p.coeff d))]
  simp_rw [integral_const_mul, integral_monomial_dirichletWeights hN t,
    integral_monomial_gammaPi N t]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hdeg d hd]
  ring

def weightedTracePolynomial {N : ℕ} (x : Fin N → ℝ) : MvPolynomial (Fin N) ℝ :=
  ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i

lemma eval_weightedTracePolynomial {N : ℕ} (x w : Fin N → ℝ) :
    MvPolynomial.eval w (weightedTracePolynomial x) = weightedTrace x w := by
  simp only [weightedTracePolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, weightedTrace]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma weightedTracePolynomial_isHomogeneous {N : ℕ} (x : Fin N → ℝ) :
    (weightedTracePolynomial x).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem integral_weightedTrace_pow_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (x : Fin N → ℝ) (K : ℕ) :
    (∫ w, (weightedTrace x w)^K ∂dirichletWeights N t) =
      (Gamma ((N:ℝ)*t.val) / Gamma ((N:ℝ)*t.val + K)) *
        ∫ g, (weightedTrace x g)^K ∂Measure.pi (fun _ : Fin N => gammaMeasure t.val 1) := by
  have hp : ((weightedTracePolynomial x)^K).IsHomogeneous K := by
    simpa only [one_mul] using (weightedTracePolynomial_isHomogeneous x).pow K
  simpa only [map_pow, eval_weightedTracePolynomial] using
    integral_homogeneous_dirichletWeights hN t ((weightedTracePolynomial x)^K) hp

lemma memLp_four_sub_shape_gammaMeasure_rate_one (t : PositiveTheta) :
    MemLp (fun z : ℝ => z-t.val) 4 (gammaMeasure t.val 1) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  exact (memLp_four_id_gammaMeasure t.property zero_lt_one).sub (memLp_const t.val)

lemma integral_sub_shape_gammaMeasure_rate_one (t : PositiveTheta) :
    (∫ z : ℝ, z-t.val ∂gammaMeasure t.val 1) = 0 := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  rw [integral_sub (integrable_id_gammaMeasure t.property zero_lt_one) (integrable_const t.val),
    integral_id_gammaMeasure t.property zero_lt_one]
  simp

lemma integral_sub_shape_sq_gammaMeasure_rate_one (t : PositiveTheta) :
    (∫ z : ℝ, (z-t.val)^2 ∂gammaMeasure t.val 1) = t.val := by
  have h := variance_eq_integral (μ := gammaMeasure t.val 1) (X := fun z : ℝ => z)
    measurable_id.aemeasurable
  rw [integral_id_gammaMeasure t.property zero_lt_one,
    variance_id_gammaMeasure t.property zero_lt_one] at h
  simpa only [div_one, one_pow] using h.symm

lemma integral_sub_shape_pow_four_gammaMeasure_rate_one (t : PositiveTheta) :
    (∫ z : ℝ, (z-t.val)^4 ∂gammaMeasure t.val 1) = 3*t.val^2+6*t.val := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  have h1 := integrable_id_gammaMeasure t.property zero_lt_one
  have h2 := integrable_pow_gammaMeasure t.property zero_lt_one 2
  have h3 := integrable_pow_gammaMeasure t.property zero_lt_one 3
  have h4 := integrable_pow_gammaMeasure t.property zero_lt_one 4
  have h43 : Integrable (fun z : ℝ => z^4-4*t.val*z^3) (gammaMeasure t.val 1) :=
    h4.sub (h3.const_mul (4*t.val))
  have h432 : Integrable (fun z : ℝ => z^4-4*t.val*z^3+6*t.val^2*z^2)
      (gammaMeasure t.val 1) := h43.add (h2.const_mul (6*t.val^2))
  have h4321 : Integrable (fun z : ℝ => z^4-4*t.val*z^3+6*t.val^2*z^2-4*t.val^3*z)
      (gammaMeasure t.val 1) := h432.sub (h1.const_mul (4*t.val^3))
  rw [show (fun z : ℝ => (z-t.val)^4) =
      (fun z : ℝ => z^4-4*t.val*z^3+6*t.val^2*z^2-4*t.val^3*z+t.val^4) by funext z; ring,
    integral_add h4321 (integrable_const (t.val^4)),
    integral_sub h432 (h1.const_mul (4*t.val^3)),
    integral_add h43 (h2.const_mul (6*t.val^2)), integral_sub h4 (h3.const_mul (4*t.val)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow_four_gammaMeasure t.property zero_lt_one,
    integral_cube_gammaMeasure t.property zero_lt_one,
    integral_sq_gammaMeasure t.property zero_lt_one,
    integral_id_gammaMeasure t.property zero_lt_one]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, one_pow, div_one]
  ring

theorem integral_weightedTrace_pow_four_gammaPi_centered {N : ℕ} (t : PositiveTheta)
    (x : Fin N → ℝ) (hx : ∑ i, x i = 0) :
    (∫ g, (weightedTrace x g)^4 ∂Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)) =
      3*t.val^2*(∑ i, (x i)^2)^2 + 6*t.val*(∑ i, (x i)^4) := by
  classical
  let μ := Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  let : ∀ i : Fin N, IsProbabilityMeasure (gammaMeasure t.val 1) :=
    fun _ => isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  let X : Fin N → (Fin N → ℝ) → ℝ := fun i g => x i * (g i-t.val)
  have hmap (i : Fin N) : Measure.map (fun g : Fin N → ℝ => g i) μ = gammaMeasure t.val 1 :=
    (measurePreserving_eval (fun _ : Fin N => gammaMeasure t.val 1) i).map_eq
  have hev (i : Fin N) (p : ℕ) :
      (∫ g, (g i-t.val)^p ∂μ) = ∫ z : ℝ, (z-t.val)^p ∂gammaMeasure t.val 1 := by
    rw [← integral_map (μ := μ) (φ := fun g : Fin N → ℝ => g i)
      (f := fun z : ℝ => (z-t.val)^p) (measurable_pi_apply i).aemeasurable (by fun_prop), hmap]
  have hXm (i : Fin N) : Measurable (X i) := by
    dsimp [X]
    fun_prop
  have hLp (i : Fin N) : MemLp (X i) 4 μ := by
    have h : MemLp (fun z : ℝ => z-t.val) 4 (Measure.map (fun g : Fin N → ℝ => g i) μ) := by
      rw [hmap]
      exact memLp_four_sub_shape_gammaMeasure_rate_one t
    exact (h.comp_of_map (measurable_pi_apply i).aemeasurable).const_mul (x i)
  have hmean (i : Fin N) : ∫ g, X i g ∂μ = 0 := by
    change (∫ g, x i * (g i-t.val) ∂μ) = 0
    rw [integral_const_mul]
    have h := hev i 1
    simp only [pow_one, integral_sub_shape_gammaMeasure_rate_one t] at h
    rw [h, mul_zero]
  have hind : iIndepFun X μ :=
    iIndepFun_pi (X := fun i (z : ℝ) => x i * (z-t.val))
      (fun _ => (measurable_const.mul (measurable_id.sub_const t.val)).aemeasurable)
  have htwo (i : Fin N) : (∫ g, (X i g)^2 ∂μ) = t.val * (x i)^2 := by
    change (∫ g, (x i * (g i-t.val))^2 ∂μ) = _
    simp_rw [mul_pow]
    rw [integral_const_mul, hev, integral_sub_shape_sq_gammaMeasure_rate_one]
    ring
  have hfour (i : Fin N) : (∫ g, (X i g)^4 ∂μ) = (x i)^4*(3*t.val^2+6*t.val) := by
    change (∫ g, (x i * (g i-t.val))^4 ∂μ) = _
    simp_rw [mul_pow]
    rw [integral_const_mul, hev, integral_sub_shape_pow_four_gammaMeasure_rate_one]
  have h := integral_pow_four_finset_sum_of_independent_centered hXm hLp hmean hind Finset.univ
  simp_rw [htwo, hfour] at h
  have hdiag : (∑ i : Fin N, ((x i)^4*(3*t.val^2+6*t.val) - 3*(t.val*(x i)^2)^2)) =
      6*t.val*(∑ i, (x i)^4) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdiag, ← Finset.mul_sum] at h
  have he (g : Fin N → ℝ) : weightedTrace x g = ∑ i, X i g := by
    change (∑ i, g i * x i) = ∑ i, x i * (g i-t.val)
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hx, zero_mul, sub_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [he]
  rw [h]
  ring

/-- The fourth moment of a centered weighted average under the actual Dirichlet law. -/
theorem integral_weightedTrace_pow_four_dirichletWeights_centered {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (x : Fin N → ℝ) (hx : ∑ i, x i = 0) :
    (∫ w, (weightedTrace x w)^4 ∂dirichletWeights N t) =
      (3*t.val*(∑ i, (x i)^2)^2 + 6*(∑ i, (x i)^4)) /
        ((N:ℝ)*((N:ℝ)*t.val+1)*((N:ℝ)*t.val+2)*((N:ℝ)*t.val+3)) := by
  rw [integral_weightedTrace_pow_dirichletWeights hN t x 4,
    integral_weightedTrace_pow_four_gammaPi_centered t x hx]
  have hA : 0 < (N:ℝ)*t.val := mul_pos (by exact_mod_cast hN) t.property
  rw [show (N:ℝ)*t.val+(4:ℕ) = ((((N:ℝ)*t.val+1)+1)+1)+1 by push_cast; ring,
    Gamma_add_one (by linarith : (((N:ℝ)*t.val+1)+1)+1 ≠ 0),
    Gamma_add_one (by linarith : ((N:ℝ)*t.val+1)+1 ≠ 0),
    Gamma_add_one (by linarith : (N:ℝ)*t.val+1 ≠ 0), Gamma_add_one hA.ne']
  field_simp [(Gamma_pos_of_pos hA).ne', t.property.ne']
  ring

lemma integrable_weightedTrace_pow_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (x : Fin N → ℝ) (K : ℕ) :
    Integrable (fun w => (weightedTrace x w)^K) (dirichletWeights N t) := by
  simpa only [map_pow, eval_weightedTracePolynomial] using
    integrable_eval_dirichletWeights hN t ((weightedTracePolynomial x)^K)

lemma integrable_weightedTrace_pow_gammaPi (N : ℕ)
    (t : PositiveTheta) (x : Fin N → ℝ) (K : ℕ) :
    Integrable (fun g => (weightedTrace x g)^K)
      (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)) := by
  simpa only [map_pow, eval_weightedTracePolynomial] using
    integrable_eval_gammaPi N t ((weightedTracePolynomial x)^K)

/-- A uniform fourth-moment/variance bound for the centered actual weighted trace. -/
theorem integral_weightedTrace_pow_four_le_variance_sq {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (x : Fin N → ℝ) (hx : ∑ i, x i = 0) :
    (∫ w, (weightedTrace x w)^4 ∂dirichletWeights N t) ≤
      (3+6/t.val) * (variance (weightedTrace x) (dirichletWeights N t))^2 := by
  let S : ℝ := ∑ i, (x i)^2
  let Q : ℝ := ∑ i, (x i)^4
  let A : ℝ := (N:ℝ)*t.val
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht : 0 < t.val := t.property
  have hA : 0 < A := mul_pos hNpos t.property
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQS : Q ≤ S^2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin N)))
      (fun i _ => sq_nonneg (x i))
    simpa only [← pow_mul] using h
  have hvar : variance (weightedTrace x) (dirichletWeights N t) = S / ((N:ℝ)*(A+1)) := by
    rw [variance_weightedTrace hN t x, hx]
    dsimp [S,A]
    field_simp
    norm_num
  have hbound : (3*t.val*S^2+6*Q) / ((N:ℝ)*(A+1)*(A+2)*(A+3)) ≤
      (3*t.val+6)*S^2 / ((N:ℝ)*(A+1)*(A+2)*(A+3)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hR : A*(A+1)/((A+2)*(A+3)) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (A+2)*(A+3))).mpr
    nlinarith
  have hb : 0 ≤ (3+6/t.val)*(S/((N:ℝ)*(A+1)))^2 := by positivity
  have h1 : A+1 ≠ 0 := by positivity
  have h2 : A+2 ≠ 0 := by positivity
  have h3 : A+3 ≠ 0 := by positivity
  have hid : (3*t.val+6)*S^2 / ((N:ℝ)*(A+1)*(A+2)*(A+3)) =
      ((3+6/t.val)*(S/((N:ℝ)*(A+1)))^2) * (A*(A+1)/((A+2)*(A+3))) := by
    field_simp [hNpos.ne', t.property.ne', h1,h2,h3]
    dsimp [A]
    ring
  calc
    _ = (3*t.val*S^2+6*Q) / ((N:ℝ)*(A+1)*(A+2)*(A+3)) :=
      integral_weightedTrace_pow_four_dirichletWeights_centered hN t x hx
    _ ≤ (3*t.val+6)*S^2 / ((N:ℝ)*(A+1)*(A+2)*(A+3)) := hbound
    _ = ((3+6/t.val)*(S/((N:ℝ)*(A+1)))^2) * (A*(A+1)/((A+2)*(A+3))) := hid
    _ ≤ ((3+6/t.val)*(S/((N:ℝ)*(A+1)))^2) * 1 := mul_le_mul_of_nonneg_left hR hb
    _ = _ := by rw [mul_one, hvar]

end OrbitalBeta.Foundations
