module

public import OrbitalBeta.Foundations.DunklEuler
public import Mathlib.Analysis.Complex.Basic

/-! Complex-coefficient common-kernel uniqueness for real nonnegative Dunkl
parameters. This is polynomial algebra and asserts no analytic eigensystem. -/
@[expose] public section
noncomputable section
open MvPolynomial ComplexConjugate
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
lemma exists_max_norm_coeff (p : MvPolynomial σ ℂ) (hp : p ≠ 0) :
    ∃ d : σ →₀ ℕ, p.coeff d ≠ 0 ∧ ∀ e, ‖p.coeff e‖ ≤ ‖p.coeff d‖ := by
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image p.support (fun d => ‖p.coeff d‖)
    (support_nonempty.mpr hp)
  refine ⟨d, mem_support_iff.mp hd, fun e => ?_⟩
  by_cases he : e ∈ p.support
  · exact hmax e he
  · rw [notMem_support_iff.mp he, norm_zero]
    exact norm_nonneg _

/-- At a nonnegative real parameter, a complex common-kernel polynomial with
zero constant coefficient vanishes. -/
theorem dunklPolynomial_complex_commonKernel_zero (κ : ℝ) (hκ : 0 ≤ κ)
    (p : MvPolynomial σ ℂ) (hD : ∀ i, dunklPolynomial (κ : ℂ) i p = 0)
    (h0 : p.coeff 0 = 0) : p = 0 := by
  by_contra hp
  obtain ⟨d, hd, hmax⟩ := exists_max_norm_coeff p hp
  have hd0 : d ≠ 0 := by intro h; subst d; exact hd h0
  have hdegree : 0 < ∑ i : σ, (d i : ℝ) := by
    have hex : ∃ i, d i ≠ 0 := by
      by_contra h
      apply hd0
      ext i
      simpa using not_exists.mp h i
    obtain ⟨i, hi⟩ := hex
    apply Finset.sum_pos'
    · intro j _; exact Nat.cast_nonneg _
    · exact ⟨i, Finset.mem_univ i, by exact_mod_cast Nat.pos_of_ne_zero hi⟩
  have hs (i j : σ) : 0 ≤ (conj (p.coeff d)*
      (p.coeff d-(rename (Equiv.swap i j) p).coeff d)).re := by
    rw [coeff_rename_swap]
    have hb := hmax (d.mapDomain (Equiv.swap i j))
    have hh : (conj (p.coeff d)*p.coeff (d.mapDomain (Equiv.swap i j))).re ≤ ‖p.coeff d‖^2 := calc
      _ ≤ ‖conj (p.coeff d)*p.coeff (d.mapDomain (Equiv.swap i j))‖ := Complex.re_le_norm _
      _ = ‖p.coeff d‖*‖p.coeff (d.mapDomain (Equiv.swap i j))‖ := by simp only [norm_mul, Complex.norm_conj]
      _ ≤ ‖p.coeff d‖*‖p.coeff d‖ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by ring
    rw [mul_sub, Complex.sub_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hsum : 0 ≤ (conj (p.coeff d)*(∑ i : σ,∑ j : σ,
      (p.coeff d-(rename (Equiv.swap i j) p).coeff d))).re := by
    simp_rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hs i j
  have he := coeff_dunklEuler_eq_zero (κ : ℂ) p hD d
  have hcast : (∑ i : σ, (d i : ℂ)) = Complex.ofReal (∑ i : σ, (d i : ℝ)) := by norm_cast
  rw [hcast] at he
  let c : ℂ := p.coeff d
  let m : ℝ := ∑ i : σ, (d i : ℝ)
  let S : ℂ := ∑ i : σ,∑ j : σ,
    (p.coeff d-(rename (Equiv.swap i j) p).coeff d)
  change (0 : ℂ) = 2*((m : ℂ)*c)+(κ : ℂ)*S at he
  have hec : (0 : ℂ) = Complex.ofReal (2*m*‖c‖^2)+(κ : ℂ)*(conj c*S) := calc
    _ = conj c*0 := by simp
    _ = conj c*(2*((m : ℂ)*c)+(κ : ℂ)*S) := congrArg (fun x : ℂ => conj c*x) he
    _ = Complex.ofReal (2*m)*(conj c*c)+(κ : ℂ)*(conj c*S) := by push_cast; ring
    _ = _ := by rw [Complex.conj_mul']; push_cast; ring
  have he'' : 0 = 2*m*‖c‖^2+κ*(conj c*S).re := by
    simpa only [Complex.zero_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul] using congrArg Complex.re hec
  have hc : 0 < ‖p.coeff d‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hm := mul_pos hdegree hc
  have hk := mul_nonneg hκ hsum
  nlinarith

/-- Complex constants are the full common kernel at a nonnegative real parameter. -/
theorem dunklPolynomial_complex_commonKernel (κ : ℝ) (hκ : 0 ≤ κ)
    (p : MvPolynomial σ ℂ) (hD : ∀ i, dunklPolynomial (κ : ℂ) i p = 0) :
    p = C (p.coeff 0) := by
  have hz := dunklPolynomial_complex_commonKernel_zero κ hκ (p-C (p.coeff 0))
    (fun i => by simp [map_sub, hD i]) (by simp)
  exact sub_eq_zero.mp hz

/-- Complex polynomials are determined by their Dunkl derivatives and constant coefficient. -/
theorem dunklPolynomial_complex_eq_of_derivatives_eq (κ : ℝ) (hκ : 0 ≤ κ)
    (p q : MvPolynomial σ ℂ)
    (hD : ∀ i, dunklPolynomial (κ : ℂ) i p = dunklPolynomial (κ : ℂ) i q)
    (h0 : p.coeff 0 = q.coeff 0) : p = q := by
  apply sub_eq_zero.mp
  apply dunklPolynomial_complex_commonKernel_zero κ hκ
  · intro i; simp only [map_sub, hD i, sub_self]
  · simp [h0]

end OrbitalBeta.Foundations
