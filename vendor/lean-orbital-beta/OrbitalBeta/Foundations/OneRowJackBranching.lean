module

public import OrbitalBeta.Foundations.DirichletBranchingPolynomials
public import OrbitalBeta.Foundations.DirichletTraceBranching
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! All-degree one-row generalized complete homogeneous branching under the
actual Dixon--Anderson law. This is a consequence of the independently proved
Dirichlet trace coherence; that proof imports no one-row polynomial candidate. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The exact scalar converting a one-row polynomial into a Dirichlet trace moment. -/
def oneRowMomentFactor (t : PositiveTheta) (N K : ℕ) : ℝ :=
  (Nat.factorial K:ℝ) * (Real.Gamma ((N:ℝ)*t.val) / Real.Gamma ((N:ℝ)*t.val+K))

lemma oneRowMomentFactor_pos (t : PositiveTheta) {N : ℕ} (hN : 0 < N) (K : ℕ) :
    0 < oneRowMomentFactor t N K := by
  have hA : 0 < (N:ℝ)*t.val := mul_pos (by exact_mod_cast hN) t.property
  exact mul_pos (by exact_mod_cast Nat.factorial_pos K)
    (div_pos (Real.Gamma_pos_of_pos hA)
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hA (Nat.cast_nonneg K))))

lemma integral_pow_dirichletTraceKernel_eq_oneRow (t : PositiveTheta) (n K : ℕ)
    (a : Row (n+1)) :
    (∫ x : ℝ, x^K ∂dirichletTraceKernel t n a) =
      oneRowMomentFactor t (n+1) K *
        MvPolynomial.eval a.val (dirichletOneRowPolynomial (n+1) K t) := by
  rw [dirichletTraceKernel_apply,
    integral_map (measurable_weightedTrace a.val).aemeasurable (by fun_prop)]
  exact integral_weightedTrace_pow_eq_oneRow (Nat.succ_pos n) t a.val K

lemma integrable_pow_dirichletTraceKernel_comp (t : PositiveTheta) (n K : ℕ)
    (b : Row (n+2)) :
    Integrable (fun x : ℝ => x^K)
      ((dirichletTraceKernel t n ∘ₖ OrbitalBeta.dixonAnderson (.finite t) n) b) := by
  have hc : Continuous (fun x : ℝ => x^K) := by fun_prop
  have h := hc.continuousOn.integrableOn_compact
    (isCompact_Icc (a := b.val (Fin.last (n+1))) (b := b.val 0))
    (μ := (dirichletTraceKernel t n ∘ₖ OrbitalBeta.dixonAnderson (.finite t) n) b)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
    (dirichletTraceKernel_comp_ae_mem_Icc t n b)] at h

/-- Every one-row polynomial observable is integrable under the actual link,
including all weak collision strata and arbitrary signed upper coordinates. -/
theorem integrable_oneRowJack_dixonAnderson (t : PositiveTheta) (n K : ℕ)
    (b : Row (n+2)) :
    Integrable (fun a => MvPolynomial.eval a.val (dirichletOneRowPolynomial (n+1) K t))
      (OrbitalBeta.dixonAnderson (.finite t) n b) := by
  have hi := (integrable_pow_dirichletTraceKernel_comp t n K b).integral_comp
  have hc : oneRowMomentFactor t (n+1) K ≠ 0 :=
    (oneRowMomentFactor_pos t (Nat.succ_pos n) K).ne'
  have hscaled := hi.const_mul (oneRowMomentFactor t (n+1) K)⁻¹
  simpa only [integral_pow_dirichletTraceKernel_eq_oneRow, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul] using hscaled

/-- Coherence equates the corresponding normalized one-row moments. -/
theorem oneRowJack_branching_normalized (t : PositiveTheta) (n K : ℕ)
    (b : Row (n+2)) :
    oneRowMomentFactor t (n+1) K *
      (∫ a, MvPolynomial.eval a.val (dirichletOneRowPolynomial (n+1) K t)
        ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      oneRowMomentFactor t (n+2) K *
        MvPolynomial.eval b.val (dirichletOneRowPolynomial (n+2) K t) := by
  have h := Kernel.integral_comp (integrable_pow_dirichletTraceKernel_comp t n K b)
  rw [dirichletTraceKernel_comp_dixonAnderson] at h
  simp_rw [integral_pow_dirichletTraceKernel_eq_oneRow, integral_const_mul] at h
  exact h.symm

/-- Exact all-degree one-row Jack/generalized complete homogeneous branching.
The Gamma quotient is `((n+1)*theta)_K / ((n+2)*theta)_K`.
No lower-rank restriction, strict chamber hypothesis or sign condition is used. -/
theorem integral_oneRowJack_dixonAnderson (t : PositiveTheta) (n K : ℕ)
    (b : Row (n+2)) :
    (∫ a, MvPolynomial.eval a.val (dirichletOneRowPolynomial (n+1) K t)
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      (Real.Gamma (((n+2:ℕ):ℝ)*t.val) /
        Real.Gamma (((n+2:ℕ):ℝ)*t.val+K)) *
      (Real.Gamma (((n+1:ℕ):ℝ)*t.val+K) /
        Real.Gamma (((n+1:ℕ):ℝ)*t.val)) *
      MvPolynomial.eval b.val (dirichletOneRowPolynomial (n+2) K t) := by
  have hL : 0 < ((n+1:ℕ):ℝ)*t.val := mul_pos (by positivity) t.property
  have hU : 0 < ((n+2:ℕ):ℝ)*t.val := mul_pos (by positivity) t.property
  have hL0 := (Real.Gamma_pos_of_pos hL).ne'
  have hU0 := (Real.Gamma_pos_of_pos hU).ne'
  have hLK0 := (Real.Gamma_pos_of_pos
    (add_pos_of_pos_of_nonneg hL (Nat.cast_nonneg K))).ne'
  have hUK0 := (Real.Gamma_pos_of_pos
    (add_pos_of_pos_of_nonneg hU (Nat.cast_nonneg K))).ne'
  have hfactor : oneRowMomentFactor t (n+1) K *
      ((Real.Gamma (((n+2:ℕ):ℝ)*t.val) / Real.Gamma (((n+2:ℕ):ℝ)*t.val+K)) *
       (Real.Gamma (((n+1:ℕ):ℝ)*t.val+K) / Real.Gamma (((n+1:ℕ):ℝ)*t.val))) =
        oneRowMomentFactor t (n+2) K := by
    unfold oneRowMomentFactor
    field_simp [hL0, hU0, hLK0, hUK0]
  apply mul_left_cancel₀ (oneRowMomentFactor_pos t (Nat.succ_pos n) K).ne'
  rw [← mul_assoc, hfactor]
  exact oneRowJack_branching_normalized t n K b

lemma gammaRatio_eq_ascPochhammer {a : ℝ} (ha : 0 < a) (K : ℕ) :
    Real.Gamma (a+K) / Real.Gamma a = (ascPochhammer ℝ K).eval a := by
  induction K with
  | zero => simp [Real.Gamma_pos_of_pos ha |>.ne']
  | succ K ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one
      (ne_of_gt (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg K))),
      ascPochhammer_succ_eval, ← ih]
    ring

/-- The literal coefficient formula uses the standard positive-shape rising
factorials, in precisely the normalization fixed by the one-row candidate. -/
lemma dirichletOneRowPolynomial_eq_ascPochhammer (N K : ℕ) (t : PositiveTheta) :
    dirichletOneRowPolynomial N K t =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) K,
        MvPolynomial.C (∏ i, (ascPochhammer ℝ (k i)).eval t.val /
          (Nat.factorial (k i):ℝ)) * ∏ i, MvPolynomial.X i ^ k i := by
  unfold dirichletOneRowPolynomial
  simp_rw [gammaRatio_eq_ascPochhammer t.property]

/-- The same all-degree branching identity in literal ascending-Pochhammer form. -/
theorem integral_oneRowJack_dixonAnderson_pochhammer (t : PositiveTheta) (n K : ℕ)
    (b : Row (n+2)) :
    (∫ a, MvPolynomial.eval a.val (dirichletOneRowPolynomial (n+1) K t)
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      ((ascPochhammer ℝ K).eval (((n+1:ℕ):ℝ)*t.val) /
        (ascPochhammer ℝ K).eval (((n+2:ℕ):ℝ)*t.val)) *
      MvPolynomial.eval b.val (dirichletOneRowPolynomial (n+2) K t) := by
  have hL : 0 < ((n+1:ℕ):ℝ)*t.val := mul_pos (by positivity) t.property
  have hU : 0 < ((n+2:ℕ):ℝ)*t.val := mul_pos (by positivity) t.property
  rw [integral_oneRowJack_dixonAnderson,
    ← gammaRatio_eq_ascPochhammer hL K, ← gammaRatio_eq_ascPochhammer hU K]
  field_simp [(Real.Gamma_pos_of_pos hL).ne', (Real.Gamma_pos_of_pos hU).ne',
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hL (Nat.cast_nonneg K))).ne',
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hU (Nat.cast_nonneg K))).ne']

end OrbitalBeta.Foundations
