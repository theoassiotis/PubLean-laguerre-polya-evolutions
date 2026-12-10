module

public import OrbitalBeta.Foundations.DunklHomogeneousTaylor
public import OrbitalBeta.Foundations.DunklTaylorDuality

/-! Covariance and real-parameter homogeneity of the actual finite Dunkl Taylor
polynomials. No convergence or global analytic kernel is asserted. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Permuting polynomial variables transports the actual finite representer
by the inverse permutation of its spectral parameter. -/
theorem dunklTaylorPolynomial_rename (κ : ℝ) (hκ : 0 ≤ κ)
    (e : Equiv.Perm σ) (a : σ → ℝ) (n : ℕ) :
    rename e (dunklTaylorPolynomial κ hκ a n) =
      dunklTaylorPolynomial κ hκ (a ∘ e.symm) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      apply dunklPolynomial_eq_of_derivatives_eq κ hκ
      · intro i
        calc
          _ = rename e (dunklPolynomial κ (e.symm i)
              (dunklTaylorPolynomial κ hκ a (n+1))) := by
            simpa only [e.apply_symm_apply] using dunklPolynomial_rename κ e (e.symm i)
              (dunklTaylorPolynomial κ hκ a (n+1))
          _ = a (e.symm i) • rename e (dunklTaylorPolynomial κ hκ a n) := by
            rw [dunklPolynomial_dunklTaylorPolynomial, map_smul]
          _ = (a ∘ e.symm) i • dunklTaylorPolynomial κ hκ (a ∘ e.symm) n := by rw [ih]; rfl
          _ = _ := (dunklPolynomial_dunklTaylorPolynomial κ hκ (a ∘ e.symm) n i).symm
      · change constantCoeff (rename e (dunklTaylorPolynomial κ hκ a (n+1))) =
          constantCoeff (dunklTaylorPolynomial κ hκ (a ∘ e.symm) (n+1))
        rw [constantCoeff_rename]
        simp only [constantCoeff_eq, dunklTaylorPolynomial_coeff_zero]

/-- Homogeneous Taylor terms have the same permutation covariance. -/
theorem dunklHomogeneousTaylor_rename (κ : ℝ) (hκ : 0 ≤ κ)
    (e : Equiv.Perm σ) (a : σ → ℝ) (n : ℕ) :
    rename e (dunklHomogeneousTaylor κ hκ a n) =
      dunklHomogeneousTaylor κ hκ (a ∘ e.symm) n := by
  simp only [dunklHomogeneousTaylor, rename_homogeneousComponent, dunklTaylorPolynomial_rename]

/-- The nth actual homogeneous Taylor term is homogeneous of degree n also
in its real spectral parameter, including every negative or zero scaling. -/
theorem dunklHomogeneousTaylor_spectral_smul (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (r : ℝ) (n : ℕ) :
    dunklHomogeneousTaylor κ hκ (r • a) n = r^n • dunklHomogeneousTaylor κ hκ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
      apply dunklPolynomial_eq_of_derivatives_eq κ hκ
      · intro i
        rw [dunklPolynomial_dunklHomogeneousTaylor, map_smul,
          dunklPolynomial_dunklHomogeneousTaylor, ih]
        simp only [Pi.smul_apply, smul_eq_mul, smul_smul, pow_succ]
        congr 1
        ring
      · simp [dunklHomogeneousTaylor, coeff_homogeneousComponent]

/-- A zero spectral parameter has no positive-degree homogeneous Taylor terms. -/
theorem dunklHomogeneousTaylor_zero_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (n : ℕ) (hn : 0 < n) : dunklHomogeneousTaylor κ hκ (0 : σ → ℝ) n = 0 := by
  simpa only [zero_smul, zero_pow (Nat.ne_of_gt hn)] using
    dunklHomogeneousTaylor_spectral_smul κ hκ (0 : σ → ℝ) 0 n

/-- The actual finite Taylor representer at zero spectrum is one. -/
@[simp] theorem dunklTaylorPolynomial_zero_spectrum (κ : ℝ) (hκ : 0 ≤ κ)
    (n : ℕ) : dunklTaylorPolynomial κ hκ (0 : σ → ℝ) n = 1 := by
  cases n with
  | zero => simp
  | succ n =>
      have hD (i : σ) : dunklPolynomial κ i
          (dunklTaylorPolynomial κ hκ (0 : σ → ℝ) (n+1)) = 0 := by
        rw [dunklPolynomial_dunklTaylorPolynomial]
        simp
      simpa only [dunklTaylorPolynomial_coeff_zero, C_1] using
        dunklPolynomial_commonKernel κ hκ _ hD

omit [Fintype σ] [DecidableEq σ] in
/-- Evaluation of any homogeneous polynomial scales by the exact degree,
including complex evaluation of a real-coefficient polynomial. -/
theorem eval₂Hom_smul_of_isHomogeneous {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) (n : ℕ) (hp : p.IsHomogeneous n)
    (z : σ → S) (r : S) : eval₂Hom f (r • z) p = r^n*eval₂Hom f z p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => rw [map_add, map_add, ihp, ihq, mul_add]
  | monomial d c hd =>
      have hd' : d.degree = n := by
        simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd
      simp only [eval₂Hom_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Finsupp.degree_apply, hd']
      ring

/-- Radial scaling in complex evaluation variables of the actual homogeneous terms. -/
theorem dunklHomogeneousTaylor_eval₂Hom_smul (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (z : σ → ℂ) (r : ℂ) :
    eval₂Hom Complex.ofRealHom (r • z) (dunklHomogeneousTaylor κ hκ a n) =
      r^n*eval₂Hom Complex.ofRealHom z (dunklHomogeneousTaylor κ hκ a n) :=
  eval₂Hom_smul_of_isHomogeneous _ _ n (dunklHomogeneousTaylor_isHomogeneous κ hκ a n) z r

end OrbitalBeta.Foundations
