module

public import OrbitalBeta.Foundations.CoherentRowExponentialMoments
public import OrbitalBeta.Foundations.JointDiagonalVector
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Real polynomial integrability from positive exponential sup-norm moments,
and its actual coherent-row and iid-prefix-diagonal applications. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

section Generic
variable {α σ : Type*} [MeasurableSpace α] [Fintype σ]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → σ → ℝ}

/-- A positive exponential sup-norm moment controls all real polynomial
observables of a measurable finite real vector. -/
theorem integrable_eval_of_exp_norm (hf : Measurable f) {r : ℝ} (hr : 0 < r)
    (hi : Integrable (fun a => Real.exp (r * ‖f a‖)) μ) (p : MvPolynomial σ ℝ) :
    Integrable (fun a => eval (f a) p) μ := by
  classical
  have hneg : Integrable (fun a => Real.exp (-r * ‖f a‖)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((hf.norm.const_mul (-r)).exp).aestronglyMeasurable
    · filter_upwards [] with a
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))
  have hpowers (n : ℕ) : Integrable (fun a => ‖f a‖ ^ n) μ :=
    integrable_pow_of_integrable_exp_mul hr.ne' hi hneg n
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    apply ((hpowers (∑ i ∈ d.support, d i)).const_mul |c|).mono'
    · exact ((MvPolynomial.continuous_eval (monomial d c)).measurable.comp hf).aestronglyMeasurable
    · filter_upwards [] with a
      simp only [eval_monomial, Finsupp.prod, norm_mul, norm_prod, norm_pow, Real.norm_eq_abs]
      calc
        |c| * (∏ i ∈ d.support, |f a i| ^ d i) ≤
            |c| * (∏ i ∈ d.support, ‖f a‖ ^ d i) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _)
            (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm (f a) i) _)
        _ = |c| * ‖f a‖ ^ (∑ i ∈ d.support, d i) := by
          rw [Finset.prod_pow_eq_pow_sum]
  | add p q hp hq =>
    convert! hp.add hq using 1
    ext a
    exact map_add (eval (f a)) p q

/-- Coordinatewise exponential absolute moments at the SAME positive rate
control a finite-vector exponential sup-norm moment; independence is unnecessary. -/
theorem integrable_exp_norm_of_coordinate_exp_abs (hf : Measurable f) {r : ℝ}
    (hi : ∀ i, Integrable (fun a => Real.exp (r * |f a i|)) μ) :
    Integrable (fun a => Real.exp (r * ‖f a‖)) μ := by
  classical
  apply ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ (fun i _ => hi i))).mono'
  · exact (hf.norm.const_mul r).exp.aestronglyMeasurable
  · filter_upwards [] with a
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    change Real.exp (r * ‖f a‖) ≤ 1 + ∑ i : σ, Real.exp (r * |f a i|)
    cases isEmpty_or_nonempty σ with
    | inl he =>
      have : ‖f a‖ = 0 := by
        have hx : f a = 0 := Subsingleton.elim _ _
        rw [hx, norm_zero]
      simp [this]
    | inr hn =>
      obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖f a i‖)
        Finset.univ_nonempty
      have heq : ‖f a‖ = |f a i| := by
        rw [← Real.norm_eq_abs]
        exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
          (fun j => hmax j (Finset.mem_univ j))) (norm_le_pi_norm (f a) i)
      rw [heq]
      have hsum : Real.exp (r * |f a i|) ≤ ∑ j : σ, Real.exp (r * |f a j|) :=
        Finset.single_le_sum (f := fun j : σ => Real.exp (r * |f a j|))
          (fun j _ => (Real.exp_pos (r * |f a j|)).le) (Finset.mem_univ i)
      linarith
end Generic

/-- Every real polynomial in an actual coherent fixed-rank row is integrable
when the whole diagonal sequence has the specified iid law. -/
theorem coherent_integrable_eval_row_of_iid_diagonalLaw (t : PositiveTheta)
    (M : Draft.Law) (hc : Coherent (OrbitalBeta.dixonAnderson (.finite t)) M)
    (ω : Omega) (hd : diagonalLaw M = iidDiagonalLaw t ω) (n : ℕ)
    (p : MvPolynomial (Fin (n+1)) ℝ) :
    Integrable (fun b : Row (n+1) => eval b.val p)
      (lawRowMarginals M n : Measure (Row (n+1))) := by
  obtain ⟨r, hr, hi⟩ := exists_integrable_exp_row_norm_of_iid_diagonalLaw t M hc ω hd n
  exact integrable_eval_of_exp_norm measurable_subtype_coe hr hi p

/-- Every real polynomial in the first n+1 actual diagonal coordinates is
integrable under a law with the specified whole iid diagonal law. -/
theorem integrable_eval_diagonal_of_iid_diagonalLaw (t : PositiveTheta)
    (M : Draft.Law) (ω : Omega) (hd : diagonalLaw M = iidDiagonalLaw t ω)
    (n : ℕ) (p : MvPolynomial (Fin (n+1)) ℝ) :
    Integrable (fun a : Draft.Array => eval (fun i : Fin (n+1) => diagonal a i.val) p)
      (M : Measure Draft.Array) := by
  obtain ⟨r, hr, hs⟩ := exists_pos_mul_lt t.property (max (ω.alphaPlus 0) (ω.alphaMinus 0))
  have hi := integrable_exp_abs_finiteDiagonalLaw_of_partialSeries t ω hr
    (by simpa only [mul_comm] using hs)
  have hcoord (i : Fin (n+1)) :
      Integrable (fun a : Draft.Array => Real.exp (r * |diagonal a i.val|))
        (M : Measure Draft.Array) := by
    have hm := map_diagonal_eq_finiteDiagonalLaw_of_diagonalLaw_eq t ω M hd i.val
    rw [← hm] at hi
    exact (integrable_map_measure (by fun_prop) (measurable_diagonal i.val).aemeasurable).mp hi
  have hf : Measurable (fun a : Draft.Array => fun i : Fin (n+1) => diagonal a i.val) :=
    Measurable.of_eval (fun i => measurable_diagonal i.val)
  exact integrable_eval_of_exp_norm hf hr (integrable_exp_norm_of_coordinate_exp_abs hf hcoord) p

/-- The corresponding polynomial in the actual orbital-prefix diagonal
vector is integrable under the actual coherent prefix law. -/
theorem coherent_integrable_eval_prefixDiagonal_of_iid_diagonalLaw (t : PositiveTheta)
    (M : Draft.Law) (hc : Coherent (OrbitalBeta.dixonAnderson (.finite t)) M)
    (ω : Omega) (hd : diagonalLaw M = iidDiagonalLaw t ω) (n : ℕ)
    (p : MvPolynomial (Fin (n+1)) ℝ) :
    Integrable (fun a => eval (prefixDiagonalVector n a) p)
      (orbitalBetaPrefix (.finite t) n ∘ₘ
        (lawRowMarginals M n : Measure (Row (n+1)))) := by
  have hi := integrable_eval_diagonal_of_iid_diagonalLaw t M ω hd n p
  have hm : orbitalBetaPrefix (.finite t) n ∘ₘ
      (lawRowMarginals M n : Measure (Row (n+1))) =
      Measure.map (arrayPrefix n) (M : Measure Draft.Array) :=
    (coherent_prefix_marginal (OrbitalBeta.dixonAnderson (.finite t)) M hc n).symm
  rw [hm]
  apply (integrable_map_measure
    (((MvPolynomial.continuous_eval p).comp (continuous_prefixDiagonalVector n)).aestronglyMeasurable)
    (measurable_arrayPrefix n).aemeasurable).mpr
  simpa only [Function.comp_def, prefixDiagonalVector_arrayPrefix] using hi

end OrbitalBeta.Foundations
