import GLNSpde.Entire.HuaPickrellFiniteRegularDrift
import GLNSpde.Entire.HuaPickrellProposition18Reduction
import GLNSpde.Entire.HuaPickrellRegularPart

/-! Continuity of the finite-rank local coefficients at simple nonzero
signed zeros under compact-open convergence. -/

noncomputable section
open Filter Set
open scoped Topology

namespace GLNSpde
open Draft

private theorem tendsto_inverse_succ_rank :
    Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      (tendsto_add_atTop_nat 1))

/-- The scaled finite coordinate diffusion tends to `√2 * |y|`.
The signed coefficient in (70) is obtained by changing the sign of
the negative-branch Brownian drivers. -/
theorem tendsto_hpFinite_scaledDiffusion (x : ∀ n, Fin (n+1) → ℝ) (i : ∀ n, Fin (n+1))
    {y : ℝ} (h : Tendsto (fun n => scaledRow (x n) (i n)) atTop (𝓝 y)) :
    Tendsto (fun n => hpFiniteDiffusion (x n) (i n) / ((n+1 : ℕ) : ℝ)) atTop
      (𝓝 (Real.sqrt 2 * |y|)) := by
  have he (n : ℕ) : hpFiniteDiffusion (x n) (i n) / ((n+1 : ℕ) : ℝ) =
      Real.sqrt (2 * (scaledRow (x n) (i n)^2 + (((n+1 : ℕ) : ℝ)⁻¹)^2)) := by
    let N : ℝ := (n+1 : ℕ)
    have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
    change Real.sqrt (2 * ((x n (i n))^2+1)) / N =
      Real.sqrt (2 * ((x n (i n) / N)^2 + (N⁻¹)^2))
    calc
      _ = Real.sqrt (2 * ((x n (i n))^2 + 1) / N^2) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hN.le]
      _ = _ := by
        congr 1
        field_simp [hN.ne']
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((h.pow 2).add (tendsto_inverse_succ_rank.pow 2) |>.const_mul (2 : ℝ))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
    Real.sqrt_sq_eq_abs] at ht
  exact ht.congr' (Eventually.of_forall fun n => (he n).symm)

/-- The contour drift (70) is the rank-zero jet expression at the
marked simple zero. -/
theorem hpEnhancedReciprocalDrift_eq_regularLogDerivative (s : ℂ) (f : LP (1/2))
    (j : ZeroIndex) (hj : signedParticle (signedCanonicalHomeomorph.symm f) j ≠ 0)
    (hs : deriv f.val.val ((signedParticle (signedCanonicalHomeomorph.symm f) j : ℂ)⁻¹) ≠ 0) :
    let v := signedCanonicalHomeomorph.symm f
    let y := signedParticle v j
    let u := (y : ℂ)⁻¹
    hpEnhancedReciprocalDrift s v j = -2 * s.re * y - 2 * (logDeriv (dslope f.val.val u) u).re := by
  dsimp only
  have hγ : gammaHP f.val = (signedCanonicalHomeomorph.symm f).val.2.2.1 := by
    have h := gammaHP_signedCanonicalHomeomorph (signedCanonicalHomeomorph.symm f)
    simpa only [Homeomorph.apply_symm_apply] using h
  rw [huaPickrell_regularLogDerivative_of_simpleParticle f j hj hs, Complex.ofReal_re, hγ]
  unfold hpEnhancedReciprocalDrift hpReciprocalDrift hpSquareMassExcess
  ring

private theorem tendsto_realRegularLogDerivative {f : Entire} {u : ℂ}
    (x : ℕ → Entire × ℂ) (hx : Tendsto x atTop (𝓝 (f,u))) (hs : deriv f.val u ≠ 0) :
    Tendsto (fun n => (logDeriv (dslope (x n).1.val (x n).2) (x n).2).re) atTop
      (𝓝 ((logDeriv (dslope f.val u) u).re)) := by
  let D := {p : Entire × ℂ | deriv p.1.val p.2 ≠ 0}
  let G (p : Entire × ℂ) := logDeriv (dslope p.1.val p.2) p.2
  have hOpen : IsOpen D := by
    apply isOpen_ne_fun _ continuous_const
    exact continuous_entire_eval.comp ((continuous_entireDeriv.comp continuous_fst).prodMk continuous_snd)
  have hs' : (f,u) ∈ D := hs
  have hc : ContinuousAt G (f,u) :=
    (continuousOn_regularLogDerivative (f,u) hs').continuousAt (hOpen.mem_nhds hs')
  exact (Complex.continuous_re.continuousAt.comp hc).tendsto.comp hx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The finite signed drift converges to the pre-excess drift (70)
whenever the finite polynomials and marked particles converge to a
simple nonzero mark of the limiting entire function. -/
theorem tendsto_hpFinite_scaledDrift (s : ℂ) (x : ∀ n, W (n+1))
    (i : ∀ n, Fin (n+1)) (f : LP (1/2)) (j : ZeroIndex)
    (hx : ∀ᶠ n in atTop, Function.Injective (x n).val)
    (hf : Tendsto (fun n => finiteSignedPolynomial (n+1) (x n)) atTop (𝓝 f))
    (hy : Tendsto (fun n => scaledRow (x n).val (i n)) atTop
      (𝓝 (signedParticle (signedCanonicalHomeomorph.symm f) j)))
    (hj : signedParticle (signedCanonicalHomeomorph.symm f) j ≠ 0)
    (hs : deriv f.val.val ((signedParticle (signedCanonicalHomeomorph.symm f) j : ℂ)⁻¹) ≠ 0) :
    Tendsto (fun n => hpFiniteDrift s (x n).val (i n) / ((n+1 : ℕ) : ℝ)) atTop
      (𝓝 (hpEnhancedReciprocalDrift s (signedCanonicalHomeomorph.symm f) j)) := by
  let v := signedCanonicalHomeomorph.symm f
  let y := signedParticle v j
  let yN (n : ℕ) := scaledRow (x n).val (i n)
  let u := (y : ℂ)⁻¹
  let uN (n : ℕ) := (yN n : ℂ)⁻¹
  let fN (n : ℕ) : Entire := (finiteSignedPolynomial (n+1) (x n)).val
  have hNZ : ∀ᶠ n in atTop, yN n ≠ 0 := hy.eventually_ne hj
  have hu : Tendsto uN atTop (𝓝 u) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hy).inv₀ (by exact_mod_cast hj)
  have hF := continuous_subtype_val.continuousAt.tendsto.comp hf
  have hp : Tendsto (fun n => (fN n, uN n)) atTop (𝓝 (f.val, u)) := hF.prodMk_nhds hu
  have hρ : Tendsto (fun n => (logDeriv (dslope (fN n).val (uN n)) (uN n)).re) atTop
      (𝓝 ((logDeriv (dslope f.val.val u) u).re)) :=
    tendsto_realRegularLogDerivative (fun n => (fN n, uN n)) hp hs
  have hLimit : -2 * s.re * y - 2 * (logDeriv (dslope f.val.val u) u).re = hpEnhancedReciprocalDrift s v j :=
    (hpEnhancedReciprocalDrift_eq_regularLogDerivative s f j hj hs).symm
  let ε (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_inverse_succ_rank
  have hInv : Tendsto (fun n => (yN n)⁻¹) atTop (𝓝 y⁻¹) := hy.inv₀ hj
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ht := (((hy.const_mul (-2 * s.re)).sub
      (((hOne.add ((hInv.pow 2).mul (hε.pow 2))).const_mul 2).mul hρ)).add
        (hε.const_mul (2 * s.im))).add
      ((((hOne.sub hε).mul hε).mul hInv).const_mul 2)
  have ht' : Tendsto (fun n => -2 * s.re * yN n - 2 * (1 + (yN n)⁻¹^2 * (ε n)^2) *
      (logDeriv (dslope (fN n).val (uN n)) (uN n)).re + 2 * s.im * ε n +
      2 * ((1 - ε n) * ε n * (yN n)⁻¹)) atTop
      (𝓝 (-2 * s.re * y - 2 * (logDeriv (dslope f.val.val u) u).re)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero, sub_zero, one_mul, mul_one] using ht
  rw [hLimit] at ht'
  apply ht'.congr'
  filter_upwards [hx, hNZ] with n hxn hyn
  have hxN : (x n).val (i n) ≠ 0 := fun h => hyn (by simp [yN, scaledRow, h])
  rw [hpFinite_scaledDrift_eq_regularLogDerivative s (x n).val hxn (i n) hxN]
  let N : ℝ := (n+1 : ℕ)
  have hN : N ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos n) : 0 < N).ne'
  change -2 * s.re * yN n - 2 * (1 + (yN n)⁻¹^2 * (N⁻¹)^2) *
      (logDeriv (dslope (fN n).val (uN n)) (uN n)).re + 2 * s.im * N⁻¹ +
      2 * ((1 - N⁻¹) * N⁻¹ * (yN n)⁻¹) =
    -2 * s.re * yN n - 2 * (1 + (yN n)⁻¹^2 / N^2) *
      (logDeriv (dslope (fN n).val (uN n)) (uN n)).re + 2 * s.im / N +
      2 * (N-1) / (N^2 * yN n)
  field_simp [hN, hyn]
  <;> ring

end GLNSpde
