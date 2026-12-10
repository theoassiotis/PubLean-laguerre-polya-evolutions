import GLNSpde.Entire.Calculus
import GLNSpde.Finite.HPPolynomial
import GLNSpde.Finite.PolynomialPath
import Mathlib.Analysis.Calculus.DSlope

/-! A finite-particle route to the drift in (70), using the entire-function jets at a marked root. -/

noncomputable section
open Filter Set
open scoped Topology BigOperators

namespace GLNSpde
open Draft

/-- The regular logarithmic derivative at a simple zero depends only on
the first two entire-function jets at that zero. -/
theorem regularLogDerivative_eq_jetRatio (f : Entire) (u : ℂ) :
    logDeriv (dslope f.val u) u = deriv₂ f.val u / (2 * deriv f.val u) := by
  let g := dslope f.val u
  have hg : Differentiable ℂ g :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ)
      (Filter.univ_mem : univ ∈ 𝓝 u)).mpr f.property.differentiableOn)
  have hF : (f.val : ℂ → ℂ) = fun z => (z - u) * g z + f.val u := by
    funext z
    have h : (z-u) * g z = f.val z - f.val u := by
      simpa only [smul_eq_mul] using (sub_smul_dslope (f := (f.val : ℂ → ℂ)) u z)
    rw [h, sub_add_cancel]
  have hD : deriv f.val = fun z => g z + (z - u) * deriv g z := by
    funext z
    have hd := (((hasDerivAt_id z).sub_const u).fun_mul (hg z).hasDerivAt).add_const (f.val u)
    rw [hF]
    simpa only [one_mul, id_eq] using hd.deriv
  have hg' : Differentiable ℂ (deriv g) := hg.deriv
  have hD2 : deriv₂ f.val u = 2 * deriv g u := by
    unfold deriv₂
    rw [hD]
    have hd := (hg u).hasDerivAt.fun_add (((hasDerivAt_id u).sub_const u).fun_mul (hg' u).hasDerivAt)
    simpa only [id_eq, sub_self, one_mul, zero_mul, add_zero, two_mul] using hd.deriv
  have hG : g u = deriv f.val u := dslope_same _ _
  rw [logDeriv_apply, hD2, ← hG, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)]

/-- The jet quotient is continuous on the simple-root chart, even when
the marked spectral point moves with the entire function. -/
theorem continuousOn_regularLogDerivative :
    ContinuousOn (fun p : Entire × ℂ => logDeriv (dslope p.1.val p.2) p.2)
      {p | deriv p.1.val p.2 ≠ 0} := by
  have h₁ : Continuous (fun p : Entire × ℂ => deriv p.1.val p.2) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous (fun p : Entire × ℂ => deriv₂ p.1.val p.2) :=
    continuous_entire_eval.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).comp continuous_fst).prodMk continuous_snd)
  simp_rw [regularLogDerivative_eq_jetRatio]
  exact h₂.continuousOn.div (h₁.const_mul 2).continuousOn
    (fun _ h => mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) h)

/-- At an injective finite row, deleting one nonzero root gives the
sum of the logarithmic derivatives of the remaining linear factors. -/
theorem finiteRegularLogDerivative_eq_sum {n : ℕ} (y : Fin n → ℝ)
    (hy : Function.Injective y) (i : Fin n) (hyi : y i ≠ 0) :
    logDeriv (dslope (reversePolynomial y) ((y i : ℂ)⁻¹)) ((y i : ℂ)⁻¹) =
      ((∑ j ∈ Finset.univ.erase i, -(y i * y j) / (y i - y j) : ℝ) : ℂ) := by
  classical
  let u := (y i : ℂ)⁻¹
  let S := Finset.univ.erase i
  let A (j : Fin n) (z : ℂ) := 1 - z * (y j : ℂ)
  let g (z : ℂ) := ∏ j ∈ S, A j z
  have hyi' : (y i : ℂ) ≠ 0 := by exact_mod_cast hyi
  have hA (j : Fin n) (z : ℂ) : HasDerivAt (A j) (-(y j : ℂ)) z := by
    unfold A
    simpa only [id_eq, one_mul, zero_sub] using
      (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).mul_const (y j : ℂ))
  have hG (z : ℂ) : DifferentiableAt ℂ g z :=
    DifferentiableAt.fun_finsetProd (u := S) fun j _ => (hA j z).differentiableAt
  have hFactor (z : ℂ) : (z-u) * -(y i : ℂ) = A i z := by
    dsimp only [u, A]
    rw [sub_mul, mul_neg, mul_neg, inv_mul_cancel₀ hyi']
    ring
  have hP : reversePolynomial y = fun z => (z-u) • (-(y i : ℂ) * g z) := by
    funext z
    rw [smul_eq_mul, ← mul_assoc, hFactor]
    exact (Finset.mul_prod_erase Finset.univ (fun j => A j z) (Finset.mem_univ i)).symm
  have hDS : dslope (reversePolynomial y) u = fun z => -(y i : ℂ) * g z := by
    funext z
    by_cases hz : z = u
    · subst z
      rw [dslope_same, hP]
      simpa only [smul_eq_mul, id_eq, sub_self, one_mul, zero_mul, add_zero] using
        (((hasDerivAt_id u).sub_const u).fun_mul ((hG u).hasDerivAt.const_mul (-(y i : ℂ)))).deriv
    · rw [hP, dslope_sub_smul_of_ne _ hz]
  have hDiff (j : Fin n) (hj : j ∈ S) : y i ≠ y j :=
    fun h => (Finset.mem_erase.mp hj).1 (hy h).symm
  have hAnz (j : Fin n) (hj : j ∈ S) : A j u ≠ 0 := by
    have hsub : (y i : ℂ) - (y j : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hDiff j hj)
    have hval : A j u = ((y i : ℂ) - (y j : ℂ)) / (y i : ℂ) := by
      dsimp only [u, A]
      field_simp
    exact hval ▸ div_ne_zero hsub hyi'
  have hLog : logDeriv g u = ∑ j ∈ S, logDeriv (A j) u :=
    logDeriv_fun_prod hAnz (fun j _ => (hA j u).differentiableAt)
  change logDeriv (dslope (reversePolynomial y) u) u = _
  rw [hDS, logDeriv_const_mul _ _ (neg_ne_zero.mpr hyi'), hLog]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hval : A j u = ((y i : ℂ) - (y j : ℂ)) / (y i : ℂ) := by
    dsimp only [u, A]
    field_simp
  rw [logDeriv_apply, (hA j u).deriv, hval, div_div_eq_mul_div]
  ring

/-- The drift of the finite coordinate divided by the physical rank,
written in terms of the regular logarithmic derivative at the reciprocal root.
The rank corrections vanish on each chart away from zero. -/
theorem hpFinite_scaledDrift_eq_regularLogDerivative {n : ℕ} (s : ℂ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (i : Fin n) (hxi : x i ≠ 0) :
    let y := scaledRow x
    let u := (y i : ℂ)⁻¹
    let ρ := (logDeriv (dslope (reversePolynomial y) u) u).re
    hpFiniteDrift s x i / n =
      -2 * s.re * y i - 2 * (1 + (y i)⁻¹ ^ 2 / (n : ℝ)^2) * ρ +
        2 * s.im / n + 2 * ((n : ℝ)-1) / ((n : ℝ)^2 * y i) := by
  classical
  dsimp only
  let N : ℝ := n
  let y := scaledRow x
  have hNnat : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hNpos : 0 < N := Nat.cast_pos.mpr hNnat
  have hN : N ≠ 0 := hNpos.ne'
  have he (j : Fin n) : x j = N * y j := by
    change x j = N * (x j / N)
    field_simp
  have hy : Function.Injective y := fun j k h => hx (by rw [he j, he k, h])
  have hi : y i ≠ 0 := div_ne_zero hxi hN
  let r (j : Fin n) := -(y i * y j) / (y i-y j)
  let A := 1 + (y i)⁻¹ ^ 2 / N^2
  let B := 1 / (N^2 * y i)
  let S := Finset.univ.erase i
  have hterm (j : Fin n) (hj : j ∈ S) :
      (x i * x j + 1) / (x i - x j) / N = -A * r j + B := by
    have hij : y i - y j ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hy h).symm
    rw [he i, he j, ← mul_sub]
    dsimp only [A, B, r]
    field_simp [hN, hi, hij]
    <;> ring
  have hSum : (∑ j ∈ S, (x i * x j + 1) / (x i - x j)) / N =
      -A * (∑ j ∈ S, r j) + (N - 1) * B := by
    rw [Finset.sum_div, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [S, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hNnat, Nat.cast_one]
    rfl
  change hpFiniteDrift s x i / N = -2 * s.re * y i - 2 * A *
    (logDeriv (dslope (reversePolynomial y) ((y i : ℂ)⁻¹)) ((y i : ℂ)⁻¹)).re +
      2 * s.im / N + 2 * (N-1) / (N^2 * y i)
  rw [finiteRegularLogDerivative_eq_sum y hy i hi, Complex.ofReal_re, hpFiniteDrift,
    add_div, finiteInteraction]
  simp only [mul_div_assoc]
  rw [hSum, he i]
  change 2 * ((-s.re * (N * y i) + s.im) / N) + 2 * (-A * (∑ j ∈ S, r j) + (N-1)*B) =
    -2 * s.re * y i - 2 * A * (∑ j ∈ S, r j) + 2 * (s.im / N) + 2 * ((N-1) / (N^2 * y i))
  unfold B
  field_simp [hN, hi]
  <;> ring

end GLNSpde
