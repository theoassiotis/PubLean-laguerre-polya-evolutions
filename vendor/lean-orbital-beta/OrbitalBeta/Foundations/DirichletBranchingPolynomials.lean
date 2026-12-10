module

public import OrbitalBeta.Foundations.DirichletBranching
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.MvPolynomial.Funext

/-! The one-row generalized complete homogeneous polynomial, in a literal finite
multinomial representation, and its actual Dirichlet weighted-trace moments.
The coefficients use Gamma ratios equal to positive-shape rising factorials.
The all-rank branching equality remains a separate algebraic obligation. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The generalized complete homogeneous polynomial of degree `K`.
Its monomial coefficient is the product of `(theta)_(k_i)/k_i!`. -/
def dirichletOneRowPolynomial (N K : ℕ) (t : PositiveTheta) : MvPolynomial (Fin N) ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) K,
    MvPolynomial.C (∏ i, (Real.Gamma (t.val+k i) / Real.Gamma t.val) /
      (Nat.factorial (k i):ℝ)) * ∏ i, MvPolynomial.X i ^ k i

lemma eval_dirichletOneRowPolynomial (N K : ℕ) (t : PositiveTheta) (x : Fin N → ℝ) :
    MvPolynomial.eval x (dirichletOneRowPolynomial N K t) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) K,
        (∏ i, (Real.Gamma (t.val+k i) / Real.Gamma t.val) /
          (Nat.factorial (k i):ℝ)) * ∏ i, (x i)^k i := by
  simp only [dirichletOneRowPolynomial, map_sum, map_mul, map_prod, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma dirichletOneRowPolynomial_isHomogeneous (N K : ℕ) (t : PositiveTheta) :
    (dirichletOneRowPolynomial N K t).IsHomogeneous K := by
  apply MvPolynomial.IsHomogeneous.sum
  intro k hk
  have hsum := (Finset.mem_piAntidiag.mp hk).1
  apply MvPolynomial.IsHomogeneous.C_mul
  simpa only [hsum] using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin N => MvPolynomial.X (R := ℝ) i ^ k i) k
    (fun i _ => by simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℝ i).pow (k i))

lemma multinomial_mul_gammaProduct {N K : ℕ} (t : PositiveTheta) (k : Fin N → ℕ)
    (hk : ∑ i, k i = K) :
    (Nat.multinomial Finset.univ k : ℝ) *
        (∏ i, Real.Gamma (t.val+k i) / Real.Gamma t.val) =
      (Nat.factorial K:ℝ) *
        ∏ i, (Real.Gamma (t.val+k i) / Real.Gamma t.val) / (Nat.factorial (k i):ℝ) := by
  have hm := Nat.multinomial_spec Finset.univ k
  rw [hk] at hm
  have hmr : (∏ i, (Nat.factorial (k i):ℝ)) * (Nat.multinomial Finset.univ k : ℝ) =
      (Nat.factorial K:ℝ) := by exact_mod_cast hm
  have hn : (∏ i, (Nat.factorial (k i):ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero (k i)
  have hp : (∏ i, (Real.Gamma (t.val+k i) / Real.Gamma t.val) / (Nat.factorial (k i):ℝ)) =
      (∏ i, Real.Gamma (t.val+k i) / Real.Gamma t.val) /
        (∏ i, (Nat.factorial (k i):ℝ)) := Finset.prod_div_distrib _ _
  rw [hp, ← hmr]
  field_simp [hn]

/-- The exact degree-`K` Dirichlet weighted-trace moment, expressed through the
explicit one-row polynomial. This holds for arbitrary signed coordinates. -/
theorem integral_weightedTrace_pow_eq_oneRow {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (x : Fin N → ℝ) (K : ℕ) :
    (∫ w, (weightedTrace x w)^K ∂dirichletWeights N t) =
      (Nat.factorial K:ℝ) *
        (Real.Gamma ((N:ℝ)*t.val) / Real.Gamma ((N:ℝ)*t.val+K)) *
          MvPolynomial.eval x (dirichletOneRowPolynomial N K t) := by
  classical
  have hexp (w : Fin N → ℝ) : (weightedTrace x w)^K =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) K,
        ((Nat.multinomial Finset.univ k:ℝ) * ∏ i, (x i)^k i) * ∏ i, (w i)^k i := by
    rw [weightedTrace, Finset.sum_pow_eq_sum_piAntidiag]
    apply Finset.sum_congr rfl
    intro k _
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun k _ =>
    (integrable_monomial_dirichletWeights hN t k).const_mul _),
    eval_dirichletOneRowPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hsum := (Finset.mem_piAntidiag.mp hk).1
  rw [integral_const_mul, integral_monomial_dirichletWeights hN t, hsum]
  have hprod := multinomial_mul_gammaProduct t k hsum
  calc
    _ = (Real.Gamma ((N:ℝ)*t.val) / Real.Gamma ((N:ℝ)*t.val+K)) *
        ((Nat.multinomial Finset.univ k:ℝ) *
          ∏ i, Real.Gamma (t.val+k i) / Real.Gamma t.val) * ∏ i, (x i)^k i := by ring
    _ = _ := by rw [hprod]; ring

lemma weightedTrace_comp_perm {N : ℕ} (x w : Fin N → ℝ)
    (e : Equiv.Perm (Fin N)) :
    weightedTrace (x ∘ e) w = weightedTrace x (w ∘ e.symm) := by
  simpa only [weightedTrace, Function.comp_apply, Equiv.symm_apply_apply] using
    Equiv.sum_comp e (fun j => w (e.symm j) * x j)

lemma integral_weightedTrace_pow_comp_perm {N : ℕ} (t : PositiveTheta)
    (x : Fin N → ℝ) (K : ℕ) (e : Equiv.Perm (Fin N)) :
    (∫ w, (weightedTrace (x ∘ e) w)^K ∂dirichletWeights N t) =
      ∫ w, (weightedTrace x w)^K ∂dirichletWeights N t := by
  simp_rw [weightedTrace_comp_perm]
  rw [← integral_map (μ := dirichletWeights N t)
    (φ := fun w : Fin N → ℝ => w ∘ e.symm)
    (f := fun w => (weightedTrace x w)^K)
    ((Measurable.of_eval fun i => measurable_pi_apply (e.symm i)).aemeasurable)
    (((measurable_weightedTrace x).pow_const K).aestronglyMeasurable),
    dirichletWeights_map_perm]

/-- The explicit generalized complete homogeneous polynomial is symmetric. -/
lemma dirichletOneRowPolynomial_isSymmetric (N K : ℕ) (t : PositiveTheta) :
    (dirichletOneRowPolynomial N K t).IsSymmetric := by
  intro e
  cases N with
  | zero =>
    have he : e = Equiv.refl (Fin 0) := Subsingleton.elim _ _
    simp only [he, Equiv.coe_refl, MvPolynomial.rename_id, AlgHom.id_apply]
  | succ N =>
    apply MvPolynomial.funext
    intro x
    rw [MvPolynomial.eval_rename]
    have h := integral_weightedTrace_pow_comp_perm t x K e
    rw [integral_weightedTrace_pow_eq_oneRow (Nat.succ_pos N),
      integral_weightedTrace_pow_eq_oneRow (Nat.succ_pos N)] at h
    have hA : 0 < ((N+1:ℕ):ℝ)*t.val :=
      mul_pos (by positivity) t.property
    exact mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero K)
      (div_ne_zero (Real.Gamma_pos_of_pos hA).ne'
        (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hA (Nat.cast_nonneg K))).ne')) h

end OrbitalBeta.Foundations
