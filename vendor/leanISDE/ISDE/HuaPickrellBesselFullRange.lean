import CauchyMoments.ScaledPolynomialWronskian
import ISDE.HuaPickrellBesselConvergence
import ISDE.HuaPickrellPseudoJacobiFullRange

/-! Real-parameter extension of the signed kernel limit in
Borodin–Olshanski, §2. The top polynomial in the two-polynomial kernel is
constructed via its differential shift from the last square-integrable
polynomial, so all reverse-profile estimates apply with parameter `s + 1`. -/

open Filter Polynomial Set
open scoped BigOperators ContDiff Topology

namespace ISDE

open CauchyMoments

private theorem huaPickrellFiniteKernel_eq_contraction_last (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) (x y : ℝ) :
    let A := s + ((N + 1 : ℕ) : ℝ)
    let Q := pseudoJacobiPolynomial A N (by dsimp [A]; push_cast; linarith)
    let h := pseudoJacobiNorm A N (by dsimp [A]; push_cast; linarith)
    huaPickrellFiniteKernel s (N + 1) hs x y =
      (Real.sqrt (cauchyWeight A x) * Real.sqrt (cauchyWeight A y)) *
        (pseudoJacobiContraction A N (by dsimp [A]; push_cast; linarith) x y + h⁻¹ * Q.eval x * Q.eval y) := by
  dsimp only
  let A := s + ((N + 1 : ℕ) : ℝ)
  let W (z : ℝ) := Real.sqrt (cauchyWeight A z)
  have hfeature (i : Fin (N + 1)) :
      huaPickrellFiniteFeature s (N + 1) hs i x * huaPickrellFiniteFeature s (N + 1) hs i y =
        W x * W y * ((generalizedCauchyFiniteNorm s (N + 1) hs i)⁻¹ *
          (generalizedCauchyFinitePolynomial s (N + 1) hs i).eval x *
          (generalizedCauchyFinitePolynomial s (N + 1) hs i).eval y) := by
    let d := generalizedCauchyFiniteNorm s (N + 1) hs i
    have hd : 0 < d := generalizedCauchyFiniteNorm_pos s (N + 1) hs i
    let p := generalizedCauchyFinitePolynomial s (N + 1) hs i
    change ((Real.sqrt d)⁻¹ * (W x * p.eval x)) * ((Real.sqrt d)⁻¹ * (W y * p.eval y)) =
      W x * W y * (d⁻¹ * p.eval x * p.eval y)
    calc
      _ = (Real.sqrt d * Real.sqrt d)⁻¹ * (W x * W y * p.eval x * p.eval y) := by
        rw [mul_inv_rev]
        ring
      _ = _ := by rw [Real.mul_self_sqrt hd.le]; ring
  unfold huaPickrellFiniteKernel
  simp_rw [hfeature]
  rw [← Finset.mul_sum, Fin.sum_univ_castSucc]
  rfl

private theorem pseudoJacobiContraction_with_top (A : ℝ) (N : ℕ)
    (hN : (N : ℝ) < A - 1 / 2) (x y : ℝ) :
    let Q := pseudoJacobiPolynomial A N (by linarith)
    let h := pseudoJacobiNorm A N hN
    (x - y) * (pseudoJacobiContraction A N (by linarith) x y + h⁻¹ * Q.eval x * Q.eval y) =
      h⁻¹ * ((pseudoJacobiTop A N hN).eval x * Q.eval y - Q.eval x * (pseudoJacobiTop A N hN).eval y) := by
  dsimp only
  rcases N with _ | N
  · rw [pseudoJacobiTop_zero]
    simp [pseudoJacobiContraction, pseudoJacobiPolynomial]
    ring
  · rw [mul_add, pseudoJacobiContraction_mul_sub, pseudoJacobiTop]
    let Q := pseudoJacobiPolynomial A (N + 1) (by linarith)
    let R := pseudoJacobiPolynomial A N (by push_cast at hN; linarith)
    let ρ := pseudoJacobiNorm A (N + 1) hN
    let ρ' := pseudoJacobiNorm A N (by push_cast at hN; linarith)
    let β := pseudoJacobiBeta A (N + 1)
    have hnorm : ρ = β * ρ' := by
      simpa only [ρ, ρ', β, Nat.add_sub_cancel] using
        pseudoJacobiNorm_recurrence_of_squareIntegrable A (N + 1) hN (by omega)
    have hρ : ρ ≠ 0 := pseudoJacobiNorm_ne_zero A (N + 1) hN
    have hρ' : ρ' ≠ 0 := pseudoJacobiNorm_ne_zero A N (by push_cast at hN; linarith)
    have hβ : ρ'⁻¹ = ρ⁻¹ * β := by
      rw [inv_mul_eq_div, inv_eq_one_div]
      apply (div_eq_div_iff hρ' hρ).mpr
      simpa only [one_mul] using hnorm
    simp only [Nat.add_sub_cancel, eval_sub, eval_mul, eval_X, eval_C]
    change ρ'⁻¹ * (Q.eval x * R.eval y - R.eval x * Q.eval y) +
      (x - y) * (ρ⁻¹ * Q.eval x * Q.eval y) = ρ⁻¹ *
      ((x * Q.eval x - β * R.eval x) * Q.eval y - Q.eval x * (y * Q.eval y - β * R.eval y))
    rw [hβ]
    ring

/-- The finite Christoffel–Darboux quotient on the exact square-integrable
range. This is the real shift form of the modified numerator in (1.16). -/
theorem huaPickrellFiniteKernel_succ_eq_cd_full (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    (x y : ℝ) (hxy : x ≠ y) :
    let A := s + ((N + 1 : ℕ) : ℝ)
    let P := pseudoJacobiTop A N (by dsimp [A]; push_cast; linarith)
    let Q := pseudoJacobiPolynomial A N (by dsimp [A]; push_cast; linarith)
    huaPickrellFiniteKernel s (N + 1) hs x y =
      (Real.sqrt (cauchyWeight A x) * Real.sqrt (cauchyWeight A y)) *
        (pseudoJacobiNorm A N (by dsimp [A]; push_cast; linarith))⁻¹ *
        ((P.eval x * Q.eval y - Q.eval x * P.eval y) / (x - y)) := by
  dsimp only
  rw [huaPickrellFiniteKernel_eq_contraction_last]
  let A := s + ((N + 1 : ℕ) : ℝ)
  let P := pseudoJacobiTop A N (by dsimp [A]; push_cast; linarith)
  let Q := pseudoJacobiPolynomial A N (by dsimp [A]; push_cast; linarith)
  let h := pseudoJacobiNorm A N (by dsimp [A]; push_cast; linarith)
  have he : pseudoJacobiContraction A N (by dsimp [A]; push_cast; linarith) x y + h⁻¹ * Q.eval x * Q.eval y =
      (h⁻¹ * (P.eval x * Q.eval y - Q.eval x * P.eval y)) / (x - y) := by
    apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr
    rw [mul_comm]
    exact pseudoJacobiContraction_with_top A N (by dsimp [A]; push_cast; linarith) x y
  change (Real.sqrt (cauchyWeight A x) * Real.sqrt (cauchyWeight A y)) *
    (pseudoJacobiContraction A N _ x y + h⁻¹ * Q.eval x * Q.eval y) = _
  rw [he]
  ring

private noncomputable def rankReciprocal (N : ℕ) : ℝ := (((N + 1 : ℕ) : ℝ))⁻¹

private theorem tendsto_rankReciprocal :
    Tendsto rankReciprocal atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))

private noncomputable def topReversePolynomial (s : ℝ) (N : ℕ) : ℂ[X] :=
  let q := scaledJacobiReverse (s + 1) N 0
  let a := rankReciprocal N
  q + C (((2 * s + 1)⁻¹ : ℝ) : ℂ) *
    ((X + C ((a ^ 2 : ℝ) : ℂ) * X ^ 3) * q.derivative - C ((a - a ^ 2 : ℝ) : ℂ) * X ^ 2 * q)

private noncomputable def topReverseLimit (s : ℝ) (z : ℂ) : ℂ :=
  jacobiBesselLimit (s + 1) z + (((2 * s + 1)⁻¹ : ℝ) : ℂ) * (z * deriv (jacobiBesselLimit (s + 1)) z)

private theorem tendstoLocallyUniformlyOn_topReversePolynomial (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    TendstoLocallyUniformlyOn (fun N z => (topReversePolynomial s N).eval z)
      (topReverseLimit s) atTop univ := by
  let q := fun N => scaledJacobiReverse (s + 1) N 0
  let Q := jacobiBesselLimit (s + 1)
  have hQ : Differentiable ℂ Q := differentiable_jacobiBesselLimit (s + 1) (by linarith)
  have h := tendstoLocallyUniformlyOn_scaledJacobiReverse (s + 1) 0 (by linarith) (by omega)
  have hD := tendstoLocallyUniformlyOn_deriv_scaledJacobiReverse (s + 1) 0 (by linarith) (by omega)
  have hQ' : Continuous (deriv Q) := (hQ.contDiff (n := 1)).continuous_deriv (by norm_num)
  have ha2 : Tendsto (fun N => ((rankReciprocal N ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : 2 ≠ 0), Complex.ofReal_zero, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_rankReciprocal.pow 2)
  have haB : Tendsto (fun N => ((rankReciprocal N - rankReciprocal N ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    have ht := tendsto_rankReciprocal.sub (tendsto_rankReciprocal.pow 2)
    simpa only [zero_pow (by omega : 2 ≠ 0), sub_zero, Complex.ofReal_zero, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have ha := locallyUniformly_constant (U := (univ : Set ℂ)) ha2
  have hb := locallyUniformly_constant (U := (univ : Set ℂ)) haB
  have hu₂ := (continuous_id.pow (2 : ℕ)).continuousOn (s := (univ : Set ℂ))
  have hu₃ := (continuous_id.pow (3 : ℕ)).continuousOn (s := (univ : Set ℂ))
  have hC₁ := (locallyUniformly_fixed (fun z : ℂ => z)).add
    (ha.mul₀ (locallyUniformly_fixed (fun z : ℂ => z ^ 3)) continuousOn_const hu₃)
  have hC₂ := hb.mul₀ (locallyUniformly_fixed (fun z : ℂ => z ^ 2)) continuousOn_const hu₂
  have hf₁ := hC₁.mul₀ hD (continuousOn_id.add (continuousOn_const.mul hu₃)) hQ'.continuousOn
  have hf₂ := hC₂.mul₀ h (continuousOn_const.mul hu₂) hQ.continuous.continuousOn
  have hm := (locallyUniformly_fixed (fun _ : ℂ => (((2 * s + 1)⁻¹ : ℝ) : ℂ))).mul₀
    (hf₁.sub hf₂) continuousOn_const
    (((continuousOn_id.add (continuousOn_const.mul hu₃)).mul hQ'.continuousOn).sub
      ((continuousOn_const.mul hu₂).mul hQ.continuous.continuousOn))
  apply (h.add hm).congr_right ?_ |>.congr ?_
  · intro z _
    simp only [topReverseLimit, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, zero_mul, sub_zero, add_zero]
  · intro N z _
    simp only [topReversePolynomial, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, eval_add,
      eval_sub, eval_mul, eval_pow, eval_X, eval_C, Polynomial.deriv]

private theorem deriv_re_comp_inv {f : ℂ → ℂ} {x : ℝ} (hx : x ≠ 0)
    (hf : DifferentiableAt ℂ f ((x⁻¹ : ℝ) : ℂ)) :
    deriv (fun y : ℝ => (f ((y⁻¹ : ℝ) : ℂ)).re) x =
      (-x ^ 2)⁻¹ * (deriv f ((x⁻¹ : ℝ) : ℂ)).re := by
  have hd := (hf.hasDerivAt.real_of_complex.comp x (hasDerivAt_inv hx)).deriv
  change deriv (fun y : ℝ => (f ((y⁻¹ : ℝ) : ℂ)).re) x = _ at hd
  rw [hd, inv_neg]
  ring

private theorem besselProfile_eq_power_besselJ (r x : ℝ) (hx : 0 < x) :
    jacobiBesselProfile r x = (2 : ℝ) ^ (r - 1 / 2) * Real.Gamma (r + 1 / 2) *
      (x ^ (r - 1 / 2) * realBesselJ (r - 1 / 2) x⁻¹) := by
  unfold jacobiBesselProfile
  rw [Real.div_rpow (inv_nonneg.mpr hx.le) (by norm_num : (0 : ℝ) ≤ 2),
    Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
    div_eq_mul_inv (x ^ (-(1 / 2 - r))) ((2 : ℝ) ^ (1 / 2 - r)),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    show -(1 / 2 - r) = r - 1 / 2 by ring]
  ring

private theorem besselProfile_contiguous (s x : ℝ) (hs : (-1 / 2 : ℝ) < s) (hx : 0 < x) :
    jacobiBesselProfile (s + 1) x - x * deriv (jacobiBesselProfile (s + 1)) x / (2 * s + 1) =
      jacobiBesselProfile s x := by
  let v := s + 1 / 2
  have hv : 0 < v := by dsimp [v]; linarith
  have hv₁ : s + 1 - 1 / 2 = v := by dsimp [v]; ring
  have hvΓ : s + 1 + 1 / 2 = v + 1 := by dsimp [v]; ring
  let D := (2 : ℝ) ^ v * Real.Gamma (v + 1)
  have he : jacobiBesselProfile (s + 1) =ᶠ[𝓝 x]
      (fun y => D * (y ^ v * realBesselJ v y⁻¹)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [besselProfile_eq_power_besselJ _ _ hy, hv₁, hvΓ]
  have hJ := (hasDerivAt_realBesselJ v x⁻¹ (inv_pos.mpr hx)).comp x (hasDerivAt_inv hx.ne')
  have hp := (Real.hasDerivAt_rpow_const (p := v) (Or.inl hx.ne')).mul hJ
  have h := (hp.const_mul D).deriv
  simp only [Pi.mul_apply, Function.comp_apply] at h
  have hxpow : x ^ (v - 1) = x ^ v / x := by rw [Real.rpow_sub hx, Real.rpow_one]
  have hdi : deriv (jacobiBesselProfile (s + 1)) x = D * (x ^ v * realBesselJ (v + 1) x⁻¹ / x ^ 2) := by
    rw [he.deriv_eq, h]
    rw [hxpow]
    field_simp [hx.ne']
    ring
  rw [he.eq_of_nhds, hdi, show 2 * s + 1 = 2 * v by dsimp [v]; ring,
    besselProfile_eq_power_besselJ _ _ hx,
    show s - 1 / 2 = v - 1 by dsimp [v]; ring, show s + 1 / 2 = v from rfl]
  have hJshift := besselJ_recurrence_real_full (v - 1) x⁻¹ (by linarith) (inv_pos.mpr hx)
  rw [show v - 1 + 1 = v by ring, show v - 1 + 2 = v + 1 by ring] at hJshift
  rw [hJshift, hxpow, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  dsimp only [D]
  rw [Real.Gamma_add_one hv.ne']
  field_simp [hx.ne', hv.ne']

private theorem topReverseLimit_reciprocal (s x : ℝ) (hs : (-1 / 2 : ℝ) < s) (hx : 0 < x) :
    (topReverseLimit s ((x⁻¹ : ℝ) : ℂ)).re = jacobiBesselProfile s x := by
  let Q := jacobiBesselLimit (s + 1)
  have hQ : Differentiable ℂ Q := differentiable_jacobiBesselLimit (s + 1) (by linarith)
  have he : jacobiBesselProfile (s + 1) =ᶠ[𝓝 x] (fun y : ℝ => (Q ((y⁻¹ : ℝ) : ℂ)).re) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    dsimp only [Q]
    rw [← jacobiBesselProfile_eq_limit _ _ hy, Complex.ofReal_re]
  rw [← besselProfile_contiguous s x hs hx, he.eq_of_nhds, he.deriv_eq,
    deriv_re_comp_inv hx.ne' (hQ _)]
  unfold topReverseLimit
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (Q ((x⁻¹ : ℝ) : ℂ)).re + (2 * s + 1)⁻¹ *
    (x⁻¹ * (deriv Q ((x⁻¹ : ℝ) : ℂ)).re) = _
  field_simp [hx.ne', show 2 * s + 1 ≠ 0 by linarith]
  ring

private noncomputable def topPolynomialRatio (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    (x : ℝ) : ℝ :=
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  (pseudoJacobiTop (s + M) N (by dsimp [M]; push_cast; linarith)).eval (M * x) / (M * x) ^ (N + 1)

private theorem topReversePolynomial_reciprocal (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    (x : ℝ) (hx : 0 < x) :
    ((topReversePolynomial s N).eval ((x⁻¹ : ℝ) : ℂ)).re = topPolynomialRatio s N hs x := by
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  let A := s + M
  let Q := pseudoJacobiPolynomial A N (by dsimp [A, M]; push_cast; linarith)
  let P := pseudoJacobiTop A N (by dsimp [A, M]; push_cast; linarith)
  let R := scaledPseudoJacobiRatio (s + 1) N 0 (by linarith)
  let q := scaledJacobiReverse (s + 1) N 0
  let a := rankReciprocal N
  have hM : 0 < M := by dsimp [M]; positivity
  have ht : 0 < M * x := mul_pos hM hx
  have hc : 2 * s + 1 ≠ 0 := by linarith
  have hRq : ((q.eval ((x⁻¹ : ℝ) : ℂ)).re) = R x := by
    change ((scaledJacobiReverse (s + 1) N 0).eval ((x⁻¹ : ℝ) : ℂ)).re = R x
    rw [← scaledPseudoJacobiRatio_eq_reverse (s + 1) N 0 (by linarith) x hx.ne', Complex.ofReal_re]
  have hDq : (q.derivative.eval ((x⁻¹ : ℝ) : ℂ)).re = (-x ^ 2) * deriv R x := by
    rw [← Polynomial.deriv]
    dsimp only [q, R]
    rw [deriv_scaledPseudoJacobiRatio _ _ _ _ _ hx]
    field_simp [hx.ne']
  have hReverse : ((topReversePolynomial s N).eval ((x⁻¹ : ℝ) : ℂ)).re =
      R x + (2 * s + 1)⁻¹ *
        ((x⁻¹ + a ^ 2 * (x⁻¹) ^ 3) * ((-x ^ 2) * deriv R x) - (a - a ^ 2) * (x⁻¹) ^ 2 * R x) := by
    let z : ℂ := ((x⁻¹ : ℝ) : ℂ)
    have hEval : (topReversePolynomial s N).eval z =
        q.eval z + (((2 * s + 1)⁻¹ : ℝ) : ℂ) *
          ((((x⁻¹ + a ^ 2 * (x⁻¹) ^ 3 : ℝ) : ℂ)) * q.derivative.eval z -
            (((a - a ^ 2) * (x⁻¹) ^ 2 : ℝ) : ℂ) * q.eval z) := by
      simp only [topReversePolynomial, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_pow,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, q, a, z]
    rw [hEval]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    dsimp only [z]
    rw [hRq, hDq]
  have hR : R = fun y => Q.eval (M * y) / (M * y) ^ N := by
    funext y
    unfold R scaledPseudoJacobiRatio Q A
    have hA : s + 1 + (N : ℝ) = s + M := by dsimp [M]; push_cast; ring
    simp only [Nat.add_zero, hA]
    rfl
  have hdR := deriv_normalizedPolynomial Q N M x hM hx
  have hP : P.eval (M * x) = (M * x) * Q.eval (M * x) - (2 * s + 1)⁻¹ *
      ((1 + (M * x) ^ 2) * Q.derivative.eval (M * x) - (N : ℝ) * (M * x) * Q.eval (M * x)) := by
    have hh : 2 * A - 2 * (N : ℝ) - 1 = 2 * s + 1 := by
      dsimp [A, M]
      push_cast
      ring
    unfold P
    rw [pseudoJacobiTop_eq_shift, hh]
    simp only [pseudoJacobiShift, eval_sub, eval_mul, eval_C, eval_add, eval_X,
      eval_pow, eval_one, neg_mul, ← sub_eq_add_neg]
    rfl
  have hab : a - a ^ 2 = (N : ℝ) / M ^ 2 := by
    change M⁻¹ - (M⁻¹) ^ 2 = (N : ℝ) / M ^ 2
    field_simp [hM.ne']
    dsimp [M]
    push_cast
    ring
  rw [hReverse, hab, hR, hdR]
  change _ = P.eval (M * x) / (M * x) ^ (N + 1)
  rw [hP, pow_succ]
  change _ + (2 * s + 1)⁻¹ *
    ((x⁻¹ + M⁻¹ ^ 2 * (x⁻¹) ^ 3) * _ - _) = _
  field_simp [hM.ne', hx.ne', ht.ne', pow_ne_zero N ht.ne', hc]
  ring

private theorem contDiffAt_topPolynomialRatio (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 (topPolynomialRatio s N hs) x := by
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  let P := pseudoJacobiTop (s + M) N (by dsimp [M]; push_cast; linarith)
  change ContDiffAt ℝ 1 (fun y => P.eval (M * y) / (M * y) ^ (N + 1)) x
  have hp (p : ℝ[X]) : ContDiff ℝ 1 (fun y : ℝ => p.eval y) := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
    | monomial k a =>
      simpa only [Polynomial.eval_monomial, id_eq] using
        (contDiff_const (c := a)).mul (contDiff_id.pow k)
  have hM : ContDiffAt ℝ 1 (fun y : ℝ => M * y) x := contDiffAt_const.mul contDiffAt_id
  have ht : M * x ≠ 0 := (mul_pos (by dsimp [M]; positivity) hx).ne'
  exact ((hp P).contDiffAt.comp x hM).div (hM.pow _) (pow_ne_zero _ ht)

private theorem contDiffAt_besselProfile_full (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 1 (jacobiBesselProfile s) x := by
  have hb (y : ℝ) (hy : 0 < y) : besselPower s s y ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hy _)).ne'
  refine ((contDiffAt_huaPickrellBesselY1 s hx.ne').div (contDiffAt_besselPower s s hx)
    (hb x hx)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  change jacobiBesselProfile s y = huaPickrellBesselY1 s y / besselPower s s y
  rw [huaPickrellBesselY1_eq_besselLimitP s y hy, besselLimitP_eq_profile s y hy]
  have h : (2 : ℝ) ^ s * y ^ (-s) = besselPower s s y := rfl
  rw [h, mul_div_cancel_left₀ _ (hb y hy)]

private theorem tendstoLocallyUniformlyOn_topPolynomialRatio (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    TendstoLocallyUniformlyOn (fun N => topPolynomialRatio s N hs) (jacobiBesselProfile s) atTop (Ioi 0) := by
  have hI : ContinuousOn (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.inv₀ (fun _ hx => hx.ne'))
  have h := (tendstoLocallyUniformlyOn_topReversePolynomial s hs).comp _ (mapsTo_univ _ _) hI
  exact ((Complex.uniformContinuous_re.comp_tendstoLocallyUniformlyOn h).congr
    (fun N x hx => topReversePolynomial_reciprocal s N hs x hx)).congr_right
    (fun x hx => topReverseLimit_reciprocal s x hs hx)

private theorem tendstoLocallyUniformlyOn_deriv_topPolynomialRatio (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    TendstoLocallyUniformlyOn (fun N => deriv (topPolynomialRatio s N hs))
      (deriv (jacobiBesselProfile s)) atTop (Ioi 0) := by
  let R (N : ℕ) := fun z : ℂ => (topReversePolynomial s N).eval z
  let r := topReverseLimit s
  have h := tendstoLocallyUniformlyOn_topReversePolynomial s hs
  have hRd (N : ℕ) : Differentiable ℂ (R N) := (topReversePolynomial s N).differentiable
  have hE : ∀ᶠ N in (atTop : Filter ℕ), DifferentiableOn ℂ (R N) univ :=
    Eventually.of_forall (fun N => (hRd N).differentiableOn)
  have hrd : Differentiable ℂ r := differentiableOn_univ.mp (h.differentiableOn hE isOpen_univ)
  have hI : ContinuousOn (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.inv₀ (fun _ hx => hx.ne'))
  have hCore := (h.deriv hE isOpen_univ).comp _ (mapsTo_univ _ _) hI
  have hRe := Complex.uniformContinuous_re.comp_tendstoLocallyUniformlyOn hCore
  have hLim : ContinuousOn (fun x : ℝ => (deriv r ((x⁻¹ : ℝ) : ℂ)).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      (((hrd.contDiff (n := 1)).continuous_deriv (by norm_num)).comp_continuousOn hI)
  have hInv : ContinuousOn (fun x : ℝ => (-x ^ 2)⁻¹) (Ioi 0) :=
    ((continuous_id.pow 2).neg.continuousOn).inv₀ (fun _ hx => neg_ne_zero.mpr (pow_ne_zero 2 hx.ne'))
  have hMul := (locallyUniformly_fixed (fun x : ℝ => (-x ^ 2)⁻¹)).mul₀ hRe hInv hLim
  apply hMul.congr_right ?_ |>.congr ?_
  · intro x hx
    have he : (fun y : ℝ => (r ((y⁻¹ : ℝ) : ℂ)).re) =ᶠ[𝓝 x] jacobiBesselProfile s := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact topReverseLimit_reciprocal s y hs hy
    change (-x ^ 2)⁻¹ * (deriv r ((x⁻¹ : ℝ) : ℂ)).re = deriv (jacobiBesselProfile s) x
    rw [← he.deriv_eq, deriv_re_comp_inv hx.ne' (hrd _)]
  · intro N x hx
    have he : (fun y : ℝ => (R N ((y⁻¹ : ℝ) : ℂ)).re) =ᶠ[𝓝 x] topPolynomialRatio s N hs := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact topReversePolynomial_reciprocal s N hs y hy
    change (-x ^ 2)⁻¹ * (deriv (R N) ((x⁻¹ : ℝ) : ℂ)).re = deriv (topPolynomialRatio s N hs) x
    rw [← he.deriv_eq, deriv_re_comp_inv hx.ne' (hRd N _)]

private noncomputable def finiteBesselFirstFull (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) : ℝ → ℝ :=
  signExtension 0 (besselPower s s * topPolynomialRatio s N hs)

private noncomputable def finiteBesselSecondFull (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) : ℝ → ℝ :=
  signExtension 1 (normalizedFiniteBesselProfile s (s + 1) N 0 (by linarith))

private theorem contDiffAt_finiteBesselFirstFull (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ 1 (finiteBesselFirstFull s N hs) x :=
  contDiffAt_signExtension 0 hx ((contDiffAt_besselPower s s (abs_pos.mpr hx)).mul
    (contDiffAt_topPolynomialRatio s N hs (abs_pos.mpr hx)))

private theorem contDiffAt_finiteBesselSecondFull (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ 1 (finiteBesselSecondFull s N hs) x :=
  contDiffAt_signExtension 1 hx
    (contDiffAt_normalizedFiniteBesselProfile s (s + 1) N 0 (by linarith) (abs_pos.mpr hx))

private theorem tendstoLocallyUniformlyOn_finiteBesselFirstFull (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    TendstoLocallyUniformlyOn (fun N => finiteBesselFirstFull s N hs) (huaPickrellBesselY1 s)
      atTop huaPickrellPointSpace ∧
    TendstoLocallyUniformlyOn (fun N => deriv (finiteBesselFirstFull s N hs))
      (deriv (huaPickrellBesselY1 s)) atTop huaPickrellPointSpace := by
  let W := besselPower s s
  let F := fun N => topPolynomialRatio s N hs
  let f := jacobiBesselProfile s
  have hWF N x (hx : 0 < x) : ContDiffAt ℝ 1 (W * F N) x :=
    (contDiffAt_besselPower s s hx).mul (contDiffAt_topPolynomialRatio s N hs hx)
  have hWf x (hx : 0 < x) : ContDiffAt ℝ 1 (W * f) x :=
    (contDiffAt_besselPower s s hx).mul (contDiffAt_besselProfile_full s hx)
  have hF := tendstoLocallyUniformlyOn_topPolynomialRatio s hs
  have hFD := tendstoLocallyUniformlyOn_deriv_topPolynomialRatio s hs
  have hWc : ContinuousOn W (Ioi 0) := fun _ hx =>
    (contDiffAt_besselPower s s hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Ioi 0) := fun _ hx =>
    (contDiffAt_besselProfile_full s hx).continuousAt.continuousWithinAt
  have hfdc : ContinuousOn (deriv f) (Ioi 0) := fun _ hx =>
    (continuousAt_deriv_of_contDiffAt_one (contDiffAt_besselProfile_full s hx)).continuousWithinAt
  have hm := (locallyUniformly_fixed W).mul₀ hF hWc hfc
  have hdm := tendstoLocallyUniformlyOn_mul_deriv hF hFD
    (fun N _ hx => (contDiffAt_topPolynomialRatio s N hs hx).differentiableAt one_ne_zero)
    (fun _ hx => (contDiffAt_besselProfile_full s hx).differentiableAt one_ne_zero) hfdc
    (fun _ hx => contDiffAt_besselPower s s hx)
  refine ⟨(tendstoLocallyUniformlyOn_signExtension 0 hm (hWc.mul hfc)).congr_right
    (fun x hx => signExtension_limit_eq_Y1 s x hx), ?_⟩
  have h := tendstoLocallyUniformlyOn_deriv_signExtension 0 hdm
    (fun n x hx => (hWF n x hx).differentiableAt one_ne_zero)
    (fun x hx => (hWf x hx).differentiableAt one_ne_zero)
    (fun x hx => (continuousAt_deriv_of_contDiffAt_one (hWf x hx)).continuousWithinAt)
  apply h.congr_right
  intro x hx
  have he : signExtension 0 (W * f) =ᶠ[𝓝 x] huaPickrellBesselY1 s := by
    filter_upwards [isOpen_huaPickrellPointSpace.mem_nhds hx] with y hy
    exact signExtension_limit_eq_Y1 s y hy
  exact he.deriv_eq

private theorem tendstoLocallyUniformlyOn_finiteBesselWeight_full (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    TendstoLocallyUniformlyOn (finiteBesselWeight s) (fun _ => 1) atTop huaPickrellPointSpace := by
  rcases le_or_gt 0 s with hs0 | hs0
  · exact tendstoLocallyUniformlyOn_finiteBesselWeight s hs0
  have hbase (N : ℕ) (x : ℝ) :
      1 ≤ 1 + ((((N + 1 : ℕ) : ℝ) * x) ^ 2)⁻¹ :=
    le_add_of_nonneg_right (inv_nonneg.mpr (sq_nonneg _))
  have hlow (N : ℕ) (x : ℝ) : finiteBesselWeight 0 N x ≤ finiteBesselWeight s N x := by
    unfold finiteBesselWeight cauchyScalingWeight
    apply Real.sqrt_le_sqrt
    exact Real.rpow_le_rpow_of_exponent_le (hbase N x) (by linarith)
  have hhigh (N : ℕ) (x : ℝ) : finiteBesselWeight s N x ≤ 1 := by
    rw [← Real.sqrt_one]
    unfold finiteBesselWeight cauchyScalingWeight
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_one_of_one_le_of_nonpos (hbase N x)
    have hN : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
    linarith
  have h := tendstoLocallyUniformlyOn_finiteBesselWeight 0 le_rfl
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  obtain ⟨T, hT, hnear⟩ := h ε hε x hx
  refine ⟨T, hT, ?_⟩
  filter_upwards [hnear] with N hN y hy
  have hn := hN y hy
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hhigh N y))]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((hlow N y).trans (hhigh N y)))] at hn
  exact (sub_le_sub_left (hlow N y) 1).trans_lt hn

private theorem pseudoJacobiTop_eval_abs_mul (A M : ℝ) (N : ℕ) (hA : (N : ℝ) < A - 1 / 2)
    {x : ℝ} (hx : x ≠ 0) : (pseudoJacobiTop A N hA).eval (M * |x|) =
      Real.sign x ^ (N + 1) * (pseudoJacobiTop A N hA).eval (M * x) := by
  have habs : Real.sign x * x = |x| := by
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn, neg_one_mul]
    · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]
  have hsign : (Real.sign x) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hx with hn | hp
    · norm_num [Real.sign_of_neg hn]
    · rw [Real.sign_of_pos hp, one_pow]
  rcases N with _ | N
  · rw [pseudoJacobiTop_zero, eval_X, eval_X, pow_one, ← habs]
    ring
  · simp only [pseudoJacobiTop, Nat.add_sub_cancel, eval_sub, eval_mul, eval_X, eval_C]
    rw [pseudoJacobiPolynomial_eval_abs_mul _ _ (N + 1) _ hx,
      pseudoJacobiPolynomial_eval_abs_mul _ _ N _ hx, ← habs]
    have hpow : Real.sign x ^ (N + 1 + 1) = Real.sign x ^ N := by
      rw [show N + 1 + 1 = N + 2 by omega, pow_add, hsign, mul_one]
    let Q := (pseudoJacobiPolynomial A (N + 1) (by linarith)).eval (M * x)
    let P := (pseudoJacobiPolynomial A N (by push_cast at hA; linarith)).eval (M * x)
    let β := pseudoJacobiBeta A (N + 1)
    change M * (Real.sign x * x) * (Real.sign x ^ (N + 1) * Q) - β * (Real.sign x ^ N * P) =
      Real.sign x ^ (N + 1 + 1) * (M * x * Q - β * P)
    rw [← hpow]
    rw [pow_succ (Real.sign x) (N + 1)]
    ring

private theorem finiteBesselFirstFull_weight (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) :
    let M : ℝ := ((N + 1 : ℕ) : ℝ)
    let P := pseudoJacobiTop (s + M) N (by dsimp [M]; push_cast; linarith)
    finiteBesselWeight s N x * finiteBesselFirstFull s N hs x =
      ((2 : ℝ) ^ s * M ^ s) * Real.sign x ^ (N + 1) *
        Real.sqrt (cauchyWeight (s + M) (M * x)) * P.eval (M * x) := by
  dsimp only
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  let P := pseudoJacobiTop (s + M) N (by dsimp [M]; push_cast; linarith)
  have hM : 0 < M := by dsimp [M]; positivity
  have ht := mul_pos hM (abs_pos.mpr hx)
  have he : M ^ s * (M * |x|) ^ (-(s + M)) = |x| ^ (-s) / (M * |x|) ^ (N + 1) := by
    rw [show -(s + M) = -s - M by ring, Real.rpow_sub ht,
      show (M * |x|) ^ M = (M * |x|) ^ (N + 1) from Real.rpow_natCast _ _,
      ← mul_div_assoc, Real.mul_rpow hM.le (abs_nonneg x), ← mul_assoc,
      ← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero, one_mul]
  have hW : Real.sqrt (cauchyWeight (s + M) (M * x)) =
      (M * |x|) ^ (-(s + M)) * finiteBesselWeight s N x := by
    rw [sqrt_cauchyWeight_factor _ _ (mul_ne_zero hM.ne' hx), abs_mul, abs_of_pos hM]
    unfold finiteBesselWeight cauchyScalingWeight
    change _ * √((1 + ((M * x) ^ 2)⁻¹) ^ (-(s + M))) =
      _ * √((1 + ((M * x) ^ 2)⁻¹) ^ (-s - M))
    rw [show -(s + M) = -s - M by ring]
  change finiteBesselWeight s N x * (Real.sign x ^ 0 *
      ((2 : ℝ) ^ s * |x| ^ (-s) * (P.eval (M * |x|) / (M * |x|) ^ (N + 1)))) = _
  rw [pow_zero, one_mul, pseudoJacobiTop_eval_abs_mul _ _ _ _ hx, hW]
  calc
    _ = (2 : ℝ) ^ s * (|x| ^ (-s) / (M * |x|) ^ (N + 1)) * Real.sign x ^ (N + 1) *
        finiteBesselWeight s N x * P.eval (M * x) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [← he]; ring

private theorem finiteBesselSecondFull_weight (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    {x : ℝ} (hx : x ≠ 0) :
    let M : ℝ := ((N + 1 : ℕ) : ℝ)
    let Q := pseudoJacobiPolynomial (s + M) N (by dsimp [M]; push_cast; linarith)
    finiteBesselWeight s N x * finiteBesselSecondFull s N hs x =
      ((2 : ℝ) ^ s * M ^ (s + 1)) * Real.sign x ^ (N + 1) *
        Real.sqrt (cauchyWeight (s + M) (M * x)) * Q.eval (M * x) := by
  have hA : s + 1 + ((N + 0 : ℕ) : ℝ) = s + ((N + 1 : ℕ) : ℝ) := by push_cast; ring
  have hA' : s + 1 + (N : ℝ) = s + ((N + 1 : ℕ) : ℝ) := by simpa only [Nat.add_zero] using hA
  have h := normalizedFiniteBesselProfile_weight_signed s (s + 1) N 0 1 (by linarith) hA hx
  simpa only [finiteBesselSecondFull, Nat.add_zero, Nat.add_comm 1 N, hA'] using h

private noncomputable def finiteBesselCoefficientFull (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) : ℝ :=
  cauchyDensityScaleConstantFull s N hs * (2 : ℝ) ^ (-(2 * s))

private theorem finiteBesselCoefficientFull_mul_power (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) :
    let M : ℝ := ((N + 1 : ℕ) : ℝ)
    finiteBesselCoefficientFull s N hs * (((2 : ℝ) ^ s * M ^ s) * ((2 : ℝ) ^ s * M ^ (s + 1))) =
      (pseudoJacobiNorm (s + M) N (by dsimp [M]; push_cast; linarith))⁻¹ := by
  dsimp only
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  let nrm := pseudoJacobiNorm (s + M) N (by dsimp [M]; push_cast; linarith)
  have hMp : 0 < M := by dsimp [M]; positivity
  have hpow (x y z : ℝ) (hx : 0 < x) : x ^ (-(y + z)) * (x ^ y * x ^ z) = 1 := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  change (M ^ (-2 * s - 1) / nrm * (2 : ℝ) ^ (-(2 * s))) *
    ((2 : ℝ) ^ s * M ^ s * ((2 : ℝ) ^ s * M ^ (s + 1))) = nrm⁻¹
  rw [show -2 * s - 1 = -(s + (s + 1)) by ring, show 2 * s = s + s by ring, div_eq_mul_inv]
  calc
    _ = nrm⁻¹ * ((2 : ℝ) ^ (-(s + s)) * ((2 : ℝ) ^ s * (2 : ℝ) ^ s)) *
        (M ^ (-(s + (s + 1))) * (M ^ s * M ^ (s + 1))) := by ring
    _ = _ := by rw [hpow 2 s s (by norm_num), hpow M s (s + 1) hMp, mul_one, mul_one]

private noncomputable def gaugedProjection (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    (z w : ℝ) : ℝ :=
  (Real.sign z * Real.sign w) ^ (N + 1) * ((N + 1 : ℕ) : ℝ) *
    huaPickrellFiniteKernel s (N + 1) hs (((N + 1 : ℕ) : ℝ) * z) (((N + 1 : ℕ) : ℝ) * w)

private noncomputable def finiteKernelFormulaFull (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) :
    ℝ → ℝ → ℝ :=
  besselKernelFormula (finiteBesselCoefficientFull s N hs) (finiteBesselWeight s N)
    (finiteBesselFirstFull s N hs) (finiteBesselSecondFull s N hs)

private theorem gaugedProjection_eq_kernelFormula_of_ne (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    {z w : ℝ} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z ≠ w) :
    gaugedProjection s N hs z w = finiteKernelFormulaFull s N hs z w := by
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  let A := s + M
  let P := pseudoJacobiTop A N (by dsimp [A, M]; push_cast; linarith)
  let Q := pseudoJacobiPolynomial A N (by dsimp [A, M]; push_cast; linarith)
  let ρ := (pseudoJacobiNorm A N (by dsimp [A, M]; push_cast; linarith))⁻¹
  let W (x : ℝ) := Real.sqrt (cauchyWeight A (M * x))
  let G (x : ℝ) := Real.sign x ^ (N + 1)
  let b₁ := (2 : ℝ) ^ s * M ^ s
  let b₂ := (2 : ℝ) ^ s * M ^ (s + 1)
  let c := finiteBesselCoefficientFull s N hs
  have hM : M ≠ 0 := by dsimp [M]; positivity
  have hMzMw : M * z ≠ M * w := fun h => hzw (mul_left_cancel₀ hM h)
  have hC : c * (b₁ * b₂) = ρ := finiteBesselCoefficientFull_mul_power s N hs
  let u := finiteBesselFirstFull s N hs
  let v := finiteBesselSecondFull s N hs
  let H := finiteBesselWeight s N
  have hp₁ (x : ℝ) (hx : x ≠ 0) : H x * u x = b₁ * G x * W x * P.eval (M * x) :=
    finiteBesselFirstFull_weight s N hs hx
  have hp₂ (x : ℝ) (hx : x ≠ 0) : H x * v x = b₂ * G x * W x * Q.eval (M * x) :=
    finiteBesselSecondFull_weight s N hs hx
  have hcd : huaPickrellFiniteKernel s (N + 1) hs (M * z) (M * w) =
      (W z * W w) * ρ * ((P.eval (M * z) * Q.eval (M * w) -
        Q.eval (M * z) * P.eval (M * w)) / (M * z - M * w)) :=
    huaPickrellFiniteKernel_succ_eq_cd_full s N hs _ _ hMzMw
  change (Real.sign z * Real.sign w) ^ (N + 1) * M *
      huaPickrellFiniteKernel s (N + 1) hs (M * z) (M * w) = besselKernelFormula c H u v z w
  rw [besselKernelFormula_of_ne _ _ _ _ _ _ hzw, hp₁ z hz, hp₂ w hw, hp₁ w hw, hp₂ z hz,
    hcd, mul_pow, show M * z - M * w = M * (z - w) by ring]
  change G z * G w * M * (W z * W w * ρ * _) = _
  rw [← hC]
  field_simp [hM, sub_ne_zero.mpr hzw]

private theorem continuousAt_gaugedProjection (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    {z w : ℝ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => gaugedProjection s N hs p.1 p.2) (z, w) := by
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  have hf : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (z, w) := continuous_fst.continuousAt
  have hg : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (z, w) := continuous_snd.continuousAt
  have hsz := (contDiffAt_sign_of_ne_zero hz).continuousAt.comp hf
  have hsw := (contDiffAt_sign_of_ne_zero hw).continuousAt.comp hg
  have hS : ContinuousAt (fun x : ℝ × ℝ => (M * x.1, M * x.2)) (z, w) :=
    (continuousAt_const.mul hf).prodMk (continuousAt_const.mul hg)
  have hK := (continuous_huaPickrellFiniteKernel s (N + 1) hs).continuousAt.comp hS
  exact (((hsz.mul hsw).pow (N + 1)).mul continuousAt_const).mul hK

private theorem gaugedProjection_eq_kernelFormula (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    {z w : ℝ} (hz : z ≠ 0) (hw : w ≠ 0) :
    gaugedProjection s N hs z w = finiteKernelFormulaFull s N hs z w :=
  eqOn_punctured_product_of_eq_off_diagonal
    (fun _ _ hx hy => continuousAt_gaugedProjection s N hs hx hy)
    (fun _ _ hx hy => continuousAt_besselKernelFormula (finiteBesselCoefficientFull s N hs)
      (continuousAt_finiteBesselWeight s N hx) (continuousAt_finiteBesselWeight s N hy)
      (contDiffAt_finiteBesselFirstFull s N hs hx) (contDiffAt_finiteBesselFirstFull s N hs hy)
      (contDiffAt_finiteBesselSecondFull s N hs hx) (contDiffAt_finiteBesselSecondFull s N hs hy))
    (fun _ _ hx hy hxy => gaugedProjection_eq_kernelFormula_of_ne s N hs hx hy hxy) hz hw

/-- Borodin–Olshanski's signed compact kernel limit for the whole real
parameter range, including the removable diagonal and the Cauchy case. -/
theorem tendstoLocallyUniformlyOn_huaPickrellFiniteKernelSignGauged_full
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    TendstoLocallyUniformlyOn
      (fun N (p : ℝ × ℝ) => (Real.sign p.1 * Real.sign p.2) ^ (N + 1) * ((N + 1 : ℕ) : ℝ) *
        huaPickrellFiniteKernel s (N + 1) hs
          (((N + 1 : ℕ) : ℝ) * p.1) (((N + 1 : ℕ) : ℝ) * p.2))
      (fun p => huaPickrellBesselKernel s p.1 p.2) atTop
      (huaPickrellPointSpace ×ˢ huaPickrellPointSpace) := by
  have h₁ := tendstoLocallyUniformlyOn_finiteBesselFirstFull s hs
  have h₂ := tendstoLocallyUniformlyOn_signedNormalizedBesselProfile s (s + 1) 0 1
    (by linarith) (by omega) (huaPickrellBesselY2 s) (fun x hx => signExtension_limit_eq_Y2 s x hx)
  have hcoef : Tendsto (fun N => finiteBesselCoefficientFull s N hs) atTop
      (𝓝 (huaPickrellBesselCoefficient s)) := by
    rw [besselCoefficient_eq_scaleLimit s hs]
    exact (tendsto_cauchyDensityScaleConstantFull s hs).mul_const _
  exact (tendstoLocallyUniformlyOn_besselKernelFormula s h₁ h₂
    (fun N _ hx => contDiffAt_finiteBesselFirstFull s N hs hx)
    (fun N _ hx => contDiffAt_finiteBesselSecondFull s N hs hx)
    (tendstoLocallyUniformlyOn_finiteBesselWeight_full s hs) hcoef).congr
    (fun N _ hp => (gaugedProjection_eq_kernelFormula s N hs hp.1 hp.2).symm)

theorem tendstoUniformlyOn_huaPickrellFiniteKernelSignGauged_full (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (K : Set ℝ) (hK : IsCompact K) (hKsub : K ⊆ huaPickrellPointSpace) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) => (Real.sign p.1 * Real.sign p.2) ^ (N + 1) * ((N + 1 : ℕ) : ℝ) *
        huaPickrellFiniteKernel s (N + 1) hs
          (((N + 1 : ℕ) : ℝ) * p.1) (((N + 1 : ℕ) : ℝ) * p.2))
      (fun p => huaPickrellBesselKernel s p.1 p.2) atTop (K ×ˢ K) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_huaPickrellPointSpace.prod isOpen_huaPickrellPointSpace)).mp
    (tendstoLocallyUniformlyOn_huaPickrellFiniteKernelSignGauged_full s hs) (K ×ˢ K)
    (Set.prod_mono hKsub hKsub) (hK.prod hK)

end ISDE
