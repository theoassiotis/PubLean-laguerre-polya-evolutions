module

public import HuaPickrell.Definitions
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic

/-! The change of coordinates used in the repaired existence step of Lemma 4.2. -/

@[expose] public section

open Set
open scoped BigOperators NNReal

namespace HuaPickrell

noncomputable def arsinhChamber {n : ℕ} (x : Chamber n) : Chamber n :=
  ⟨fun i => Real.arsinh (x.val i), Real.arsinh_strictMono.monotone.comp x.property⟩

noncomputable def sinhChamber {n : ℕ} (y : Chamber n) : Chamber n :=
  ⟨fun i => Real.sinh (y.val i), Real.sinh_strictMono.monotone.comp y.property⟩

@[simp] theorem sinhChamber_arsinhChamber {n : ℕ} (x : Chamber n) :
    sinhChamber (arsinhChamber x) = x := by
  apply Subtype.ext
  funext i
  exact Real.sinh_arsinh (x.val i)

@[simp] theorem arsinhChamber_sinhChamber {n : ℕ} (y : Chamber n) :
    arsinhChamber (sinhChamber y) = y := by
  apply Subtype.ext
  funext i
  exact Real.arsinh_sinh (y.val i)

theorem continuous_arsinhChamber (n : ℕ) : Continuous (@arsinhChamber n) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i =>
    Real.continuous_arsinh.comp ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_sinhChamber (n : ℕ) : Continuous (@sinhChamber n) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i =>
    Real.continuous_sinh.comp ((continuous_apply i).comp continuous_subtype_val)

/-- The reciprocal-gap drift with constant noise of variance rate two. -/
noncomputable def reciprocalDrift {n : ℕ} (i : Fin n) (y : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j)

/-- The removable part of the hyperbolic pair interaction, including its value zero. -/
noncomputable def cothCorrection (d : ℝ) : ℝ :=
  Real.cosh (d / 2) / Real.sinh (d / 2) - 2 / d

noncomputable def lampertiRemainder (s : ℂ) (n : ℕ) (i : Fin n) (y : Fin n → ℝ) : ℝ :=
  (1 - 2 * (n : ℝ) - 2 * s.re) * Real.tanh (y i) + 2 * s.im / Real.cosh (y i) +
    ∑ j ∈ Finset.univ.erase i, (cothCorrection (y i - y j) + Real.tanh ((y i + y j) / 2))

private theorem interaction_in_sinh (u v : ℝ) (hne : u ≠ v) :
    2 * Real.cosh u / (Real.sinh u - Real.sinh v) =
      2 / (u - v) + (cothCorrection (u - v) + Real.tanh ((u + v) / 2)) := by
  let m := (u + v) / 2
  let d := (u - v) / 2
  have hu : m + d = u := by dsimp [m, d]; ring
  have hv : m - d = v := by dsimp [m, d]; ring
  have hd : Real.sinh d ≠ 0 := by
    rw [← Real.sinh_zero]
    exact fun h => hne (sub_eq_zero.mp (by
      have hh := Real.sinh_injective h
      dsimp [d] at hh
      linarith))
  have hdelta : Real.sinh u - Real.sinh v = 2 * Real.cosh m * Real.sinh d := by
    calc
      _ = Real.sinh (m + d) - Real.sinh (m - d) := by rw [hu, hv]
      _ = _ := by rw [Real.sinh_add, Real.sinh_sub]; ring
  have hcosh : Real.cosh u = Real.cosh m * Real.cosh d + Real.sinh m * Real.sinh d := by
    rw [← Real.cosh_add, hu]
  unfold cothCorrection
  rw [hdelta, hcosh, Real.tanh_eq_sinh_div_cosh]
  change _ = 2 / (u - v) + (Real.cosh d / Real.sinh d - 2 / (u - v) +
    Real.sinh m / Real.cosh m)
  rw [show ∀ a b c : ℝ, a + (b - a + c) = b + c from fun a b c => by ring]
  field_simp [hd, (Real.cosh_pos m).ne']

private theorem hasDerivAt_arsinh_cosh (x : ℝ) :
    HasDerivAt Real.arsinh (Real.cosh (Real.arsinh x))⁻¹ x := by
  rw [Real.cosh_arsinh]
  exact Real.hasDerivAt_arsinh x

theorem lamperti_diffusion (y : ℝ) :
    deriv Real.arsinh (Real.sinh y) * sigma (Real.sinh y) = Real.sqrt 2 := by
  rw [(hasDerivAt_arsinh_cosh (Real.sinh y)).deriv, Real.arsinh_sinh, sigma,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), a, ← Real.cosh_sq',
    Real.sqrt_sq (Real.cosh_pos y).le]
  field_simp [(Real.cosh_pos y).ne']

private theorem arsinh_second_at_sinh (y : ℝ) :
    deriv (deriv Real.arsinh) (Real.sinh y) = -Real.sinh y / Real.cosh y ^ 3 := by
  have h : deriv Real.arsinh = fun x => (Real.cosh (Real.arsinh x))⁻¹ :=
    funext fun x => (hasDerivAt_arsinh_cosh x).deriv
  rw [h]
  have hc := (Real.hasDerivAt_cosh (Real.arsinh (Real.sinh y))).comp _
    (hasDerivAt_arsinh_cosh (Real.sinh y))
  have hi : deriv (fun x => (Real.cosh (Real.arsinh x))⁻¹) (Real.sinh y) = _ :=
    (hc.inv (Real.cosh_pos _).ne').deriv
  rw [hi]
  simp only [Function.comp_apply, Real.arsinh_sinh]
  field_simp [(Real.cosh_pos y).ne']

private theorem lamperti_oneBody (s : ℂ) (n : ℕ) (u : ℝ) :
    a (Real.sinh u) * deriv (deriv Real.arsinh) (Real.sinh u) +
      deriv Real.arsinh (Real.sinh u) * drift s n (Real.sinh u) =
      (1 - 2 * (n : ℝ) - 2 * s.re) * Real.tanh u + 2 * s.im / Real.cosh u := by
  rw [arsinh_second_at_sinh, (hasDerivAt_arsinh_cosh (Real.sinh u)).deriv,
    Real.arsinh_sinh, Real.tanh_eq_sinh_div_cosh, a, ← Real.cosh_sq', drift]
  field_simp [(Real.cosh_pos u).ne']
  ring

theorem lamperti_particleDrift {n : ℕ} (s : ℂ) (i : Fin n) (y : Chamber n)
    (hy : Strict y) :
    a (Real.sinh (y.val i)) * deriv (deriv Real.arsinh) (Real.sinh (y.val i)) +
      deriv Real.arsinh (Real.sinh (y.val i)) * particleDrift s n i (sinhChamber y) =
      reciprocalDrift i y.val + lampertiRemainder s n i y.val := by
  unfold particleDrift reciprocalDrift lampertiRemainder
  simp only [sinhChamber, mul_add, Finset.mul_sum]
  rw [← add_assoc, lamperti_oneBody]
  have hp : ∀ j ∈ Finset.univ.erase i,
      deriv Real.arsinh (Real.sinh (y.val i)) *
          (2 * a (Real.sinh (y.val i)) / (Real.sinh (y.val i) - Real.sinh (y.val j))) =
        2 / (y.val i - y.val j) +
          (cothCorrection (y.val i - y.val j) + Real.tanh ((y.val i + y.val j) / 2)) := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hne := hy.injective.ne hij
    rw [← interaction_in_sinh _ _ hne]
    rw [(hasDerivAt_arsinh_cosh (Real.sinh (y.val i))).deriv, Real.arsinh_sinh, a, ← Real.cosh_sq']
    have hsub : Real.sinh (y.val i) - Real.sinh (y.val j) ≠ 0 :=
      sub_ne_zero.mpr (Real.sinh_injective.ne hne)
    field_simp [(Real.cosh_pos _).ne', hsub]
  rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib]
  abel

/-- The inverse Lamperti map recovers the original coordinate diffusion. -/
theorem sinh_diffusion (y : ℝ) : deriv Real.sinh y * Real.sqrt 2 = sigma (Real.sinh y) := by
  rw [(Real.hasDerivAt_sinh y).deriv, sigma, a, ← Real.cosh_sq',
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (Real.cosh_pos y).le, mul_comm]

/-- The second-order correction for the inverse Lamperti map. -/
theorem sinh_iteratedDeriv_two : iteratedDeriv 2 Real.sinh = Real.sinh := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv Real.sinh = Real.cosh from funext fun y => (Real.hasDerivAt_sinh y).deriv]
  exact funext fun y => (Real.hasDerivAt_cosh y).deriv

theorem sinh_particleDrift {n : ℕ} (s : ℂ) (i : Fin n) (y : Chamber n)
    (hy : Strict y) :
    Real.cosh (y.val i) * (reciprocalDrift i y.val + lampertiRemainder s n i y.val) +
      Real.sinh (y.val i) = particleDrift s n i (sinhChamber y) := by
  have h := lamperti_particleDrift s i y hy
  rw [arsinh_second_at_sinh, (hasDerivAt_arsinh_cosh (Real.sinh (y.val i))).deriv,
    Real.arsinh_sinh, a, ← Real.cosh_sq'] at h
  field_simp [(Real.cosh_pos (y.val i)).ne'] at h
  linear_combination -h

private noncomputable def cothResidual (x : ℝ) : ℝ :=
  Real.cosh x / Real.sinh x - 1 / x

private theorem cothResidual_neg (x : ℝ) : cothResidual (-x) = -cothResidual x := by
  simp only [cothResidual, Real.cosh_neg, Real.sinh_neg, div_neg]
  ring

private theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 < x) :
    Real.sinh x ≤ x * Real.cosh x := by
  obtain ⟨u, hu, heq⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
    Real.continuous_sinh.continuousOn (fun u _ => Real.hasDerivAt_sinh u)
  rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at heq
  rw [← heq, mul_comm (Real.cosh u)]
  exact mul_le_mul_of_nonneg_left
    (Real.cosh_le_cosh.mpr (by simpa [abs_of_pos hu.1, abs_of_pos hx] using hu.2.le)) hx.le

private theorem cothResidual_nonneg_and_le_tanh {x : ℝ} (hx : 0 < x) :
    0 ≤ cothResidual x ∧ cothResidual x ≤ Real.tanh x := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have hxsc : x ≤ Real.sinh x * Real.cosh x :=
    (Real.self_le_sinh_iff.mpr hx.le).trans
      (le_mul_of_one_le_right hs.le (Real.one_le_cosh x))
  constructor
  · exact sub_nonneg.mpr <| (div_le_div_iff₀ hx hs).mpr (by
      simpa [mul_comm] using sinh_le_mul_cosh hx)
  · have heq : Real.cosh x / Real.sinh x - Real.sinh x / Real.cosh x =
        1 / (Real.sinh x * Real.cosh x) := by
      field_simp [hs.ne', hc.ne']
      nlinarith [Real.cosh_sq_sub_sinh_sq x]
    have hle := one_div_le_one_div_of_le hx hxsc
    unfold cothResidual
    rw [Real.tanh_eq_sinh_div_cosh]
    linarith

private theorem abs_cothResidual_le (x : ℝ) :
    |cothResidual x| ≤ min 1 |x| := by
  suffices ∀ z : ℝ, 0 ≤ z → |cothResidual z| ≤ min 1 |z| by
    rcases le_total 0 x with hx | hx
    · exact this x hx
    · simpa [cothResidual_neg] using this (-x) (neg_nonneg.mpr hx)
  intro z hz
  rcases hz.eq_or_lt with rfl | hpos
  · simp [cothResidual]
  obtain ⟨h0, hle⟩ := cothResidual_nonneg_and_le_tanh hpos
  rw [abs_of_nonneg h0, abs_of_pos hpos]
  refine le_min (hle.trans (Real.tanh_lt_one z).le) (hle.trans ?_)
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos z)]
  exact sinh_le_mul_cosh hpos

private theorem hasDerivAt_cothResidual {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt cothResidual (1 / x ^ 2 - 1 / Real.sinh x ^ 2) x := by
  have hs := Real.sinh_ne_zero.mpr hx
  have hd := ((Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hs).sub
    ((hasDerivAt_id x).inv hx)
  convert hd using 1
  · funext y
    simp [cothResidual, one_div]
  · simp only [id_eq]
    field_simp [hx, hs]
    nlinarith [Real.cosh_sq_sub_sinh_sq x]

private theorem abs_deriv_cothResidual_le {x : ℝ} (hx : x ≠ 0) :
    |deriv cothResidual x| ≤ 1 := by
  have hs := Real.sinh_ne_zero.mpr hx
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hs2 : 0 < Real.sinh x ^ 2 := sq_pos_of_ne_zero hs
  have hlow : |x| ≤ |Real.sinh x| :=
    (Real.self_le_sinh_iff.mpr (abs_nonneg x)).trans_eq (Real.abs_sinh x).symm
  have hhigh : |Real.sinh x| ≤ |x| * Real.cosh x := by
    rw [Real.abs_sinh, ← Real.cosh_abs x]
    exact sinh_le_mul_cosh (abs_pos.mpr hx)
  have hlow2 : x ^ 2 ≤ Real.sinh x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hlow 2
  have hhigh2 : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 * x ^ 2 := by
    simpa only [mul_pow, sq_abs, mul_comm] using
      pow_le_pow_left₀ (abs_nonneg (Real.sinh x)) hhigh 2
  rw [(hasDerivAt_cothResidual hx).deriv,
    abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hx2 hlow2))]
  calc
    _ ≤ Real.cosh x ^ 2 / Real.sinh x ^ 2 - 1 / Real.sinh x ^ 2 := by
      apply sub_le_sub_right
      exact (div_le_div_iff₀ hx2 hs2).mpr (by simpa using hhigh2)
    _ = 1 := by
      rw [← sub_div]
      have h := Real.cosh_sq_sub_sinh_sq x
      rw [show Real.cosh x ^ 2 - 1 = Real.sinh x ^ 2 by linarith, div_self hs2.ne']

private theorem cothResidual_zero : cothResidual 0 = 0 := by
  simp [cothResidual]

private theorem continuous_cothResidual : Continuous cothResidual := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    simp only [Real.dist_eq, sub_zero] at hy
    simpa [Real.dist_eq, cothResidual_zero] using
      ((abs_cothResidual_le y).trans (min_le_right _ _)).trans_lt hy
  · exact (hasDerivAt_cothResidual hx).continuousAt

private theorem abs_cothResidual_sub_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |cothResidual y - cothResidual x| ≤ y - x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_slope cothResidual hlt
    continuous_cothResidual.continuousOn
    (fun u hu => (hasDerivAt_cothResidual (hx.trans_lt hu.1).ne').differentiableAt.differentiableWithinAt)
  have heq := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hdu
  rw [← heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hxy) (abs_deriv_cothResidual_le (hx.trans_lt hu.1).ne')

private theorem lipschitz_cothResidual : LipschitzWith 1 cothResidual := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul]
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm x y, dist_comm (cothResidual x) (cothResidual y)]
    exact this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (cothResidual x), abs_sub_comm x,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  by_cases hx : 0 ≤ x
  · exact abs_cothResidual_sub_le_of_nonneg hx hxy
  by_cases hy : y ≤ 0
  · have h := abs_cothResidual_sub_le_of_nonneg (neg_nonneg.mpr hy) (neg_le_neg hxy)
    simpa only [cothResidual_neg, neg_sub_neg] using h
  · calc
      _ ≤ |cothResidual y| + |cothResidual x| := by
        simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le (cothResidual y) (-cothResidual x))
      _ ≤ |y| + |x| := add_le_add
        ((abs_cothResidual_le y).trans (min_le_right _ _))
        ((abs_cothResidual_le x).trans (min_le_right _ _))
      _ = y - x := by rw [abs_of_pos (lt_of_not_ge hy), abs_of_neg (lt_of_not_ge hx), sub_eq_add_neg]

private theorem cothCorrection_eq_residual (d : ℝ) :
    cothCorrection d = cothResidual (d / 2) := by
  unfold cothCorrection cothResidual
  congr 1
  rw [div_div_eq_mul_div, one_mul]

theorem abs_cothCorrection_le (d : ℝ) : |cothCorrection d| ≤ 1 := by
  rw [cothCorrection_eq_residual]
  exact (abs_cothResidual_le _).trans (min_le_left _ _)

theorem lipschitz_cothCorrection : LipschitzWith 1 cothCorrection := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [cothCorrection_eq_residual, cothCorrection_eq_residual, NNReal.coe_one, one_mul]
  calc
    _ ≤ dist (x / 2) (y / 2) := by simpa using lipschitz_cothResidual.dist_le_mul (x / 2) (y / 2)
    _ ≤ dist x y := by
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (x - y)]

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hx := (Real.cosh_pos x).ne'
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hx
  rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from
    funext Real.tanh_eq_sinh_div_cosh]
  convert hd using 1
  have hid := Real.cosh_sq_sub_sinh_sq x
  rw [← pow_two, ← pow_two, hid]

private theorem lipschitz_tanh : LipschitzWith 1 Real.tanh := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_tanh x).differentiableAt)
  intro x
  change ‖deriv Real.tanh x‖ ≤ (1 : ℝ)
  rw [(hasDerivAt_tanh x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hc : 1 ≤ Real.cosh x ^ 2 := by nlinarith [Real.one_le_cosh x]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa using hc)

private theorem lipschitz_sech : LipschitzWith 1 (fun x : ℝ => (Real.cosh x)⁻¹) := by
  have hd (x : ℝ) := (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  change ‖deriv (fun t => (Real.cosh t)⁻¹) x‖ ≤ (1 : ℝ)
  rw [show deriv (fun t => (Real.cosh t)⁻¹) x = -Real.sinh x / Real.cosh x ^ 2 from
    (hd x).deriv]
  have hpos : 0 < Real.cosh x ^ 2 := sq_pos_of_pos (Real.cosh_pos x)
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos,
    one_mul, Real.abs_sinh]
  have hsc : Real.sinh |x| ≤ Real.cosh x := Real.cosh_abs x ▸ (Real.sinh_lt_cosh |x|).le
  exact hsc.trans (by nlinarith [Real.one_le_cosh x])

private theorem lipschitz_const_mul {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) (c : ℝ) :
    LipschitzWith (‖c‖₊ * C) (fun x => c * f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (abs_nonneg c)

theorem lipschitz_finset_sum {E ι : Type*} [PseudoMetricSpace E] {f : ι → E → ℝ}
    {C : ℝ≥0} (hf : ∀ j, LipschitzWith C (f j)) (J : Finset ι) :
    LipschitzWith (∑ _j ∈ J, C) (fun x => ∑ j ∈ J, f j x) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    simpa [Finset.sum_insert hj] using (hf j).add ih

private theorem lipschitz_half : LipschitzWith 1 (fun r : ℝ => r / 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, NNReal.coe_one, one_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg (x - y)]

theorem exists_lipschitz_lampertiRemainder (s : ℂ) (n : ℕ) (i : Fin n) :
    ∃ C : ℝ≥0, LipschitzWith C (lampertiRemainder s n i) := by
  have hi : LipschitzWith 1 (fun y : Fin n → ℝ => y i) := LipschitzWith.eval i
  have ht : LipschitzWith 1 (fun y : Fin n → ℝ => Real.tanh (y i)) := by
    simpa only [mul_one, Function.comp_def] using lipschitz_tanh.comp hi
  have hs : LipschitzWith 1 (fun y : Fin n → ℝ => (Real.cosh (y i))⁻¹) := by
    simpa only [mul_one, Function.comp_def] using lipschitz_sech.comp hi
  have hp (j : Fin n) : LipschitzWith ((1 + 1) + (1 + 1) : ℝ≥0) (fun y : Fin n → ℝ =>
      cothCorrection (y i - y j) + Real.tanh ((y i + y j) / 2)) := by
    have hj : LipschitzWith 1 (fun y : Fin n → ℝ => y j) := LipschitzWith.eval j
    have hsub := lipschitz_cothCorrection.comp (hi.sub hj)
    have hadd := lipschitz_tanh.comp (lipschitz_half.comp (hi.add hj))
    simpa only [one_mul, Function.comp_apply] using hsub.add hadd
  have h := ((lipschitz_const_mul ht (1 - 2 * (n : ℝ) - 2 * s.re)).add
      (lipschitz_const_mul hs (2 * s.im))).add (lipschitz_finset_sum hp (Finset.univ.erase i))
  unfold lampertiRemainder
  exact ⟨_, by simpa only [div_eq_mul_inv] using h⟩

/-- Relabelling coordinates relabels the regular part of the Lamperti drift. -/
theorem lampertiRemainder_perm (s : ℂ) {n : ℕ} (e : Equiv.Perm (Fin n))
    (i : Fin n) (y : Fin n → ℝ) :
    lampertiRemainder s n i (y ∘ e) = lampertiRemainder s n (e i) y := by
  classical
  simp only [lampertiRemainder, Function.comp_apply]
  congr 1
  apply Finset.sum_equiv e
  · intro j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h he => h (e.injective he), fun h he => h (congrArg e he)⟩
  · intro j hj
    rfl

/-- Permutation symmetry removes the singularity in the regular drift's pair difference. -/
theorem exists_lampertiRemainder_gap_bound (s : ℂ) (n : ℕ) (i : Fin n) :
    ∃ C : ℝ≥0, ∀ (j : Fin n) (y : Fin n → ℝ),
      |lampertiRemainder s n i y - lampertiRemainder s n j y| ≤ C * |y i - y j| := by
  obtain ⟨C, hC⟩ := exists_lipschitz_lampertiRemainder s n i
  refine ⟨C, fun j y => ?_⟩
  let e := Equiv.swap i j
  have he : e i = j := Equiv.swap_apply_left i j
  have hnorm : ‖y - y ∘ e‖ ≤ |y i - y j| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k => by
      change ‖y k - y (e k)‖ ≤ |y i - y j|
      rcases eq_or_ne k i with rfl | hki
      · rw [he, Real.norm_eq_abs]
      rcases eq_or_ne k j with hkj | hkj
      · rw [hkj, show e j = i from Equiv.swap_apply_right i j,
          Real.norm_eq_abs, abs_sub_comm]
      · rw [show e k = k from Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self, norm_zero]
        exact abs_nonneg _
  have h := hC.dist_le_mul y (y ∘ e)
  rw [lampertiRemainder_perm, he, Real.dist_eq, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left hnorm C.coe_nonneg)

theorem exists_bound_lampertiRemainder (s : ℂ) (n : ℕ) (i : Fin n) :
    ∃ C : ℝ, ∀ y, |lampertiRemainder s n i y| ≤ C := by
  refine ⟨|1 - 2 * (n : ℝ) - 2 * s.re| + |2 * s.im| +
    ∑ j ∈ Finset.univ.erase i, (2 : ℝ), fun y => ?_⟩
  unfold lampertiRemainder
  have ht : |Real.tanh (y i)| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have hs : |2 * s.im / Real.cosh (y i)| ≤ |2 * s.im| := by
    rw [abs_div, abs_of_pos (Real.cosh_pos _)]
    exact div_le_self (abs_nonneg _) (Real.one_le_cosh _)
  calc
    _ ≤ |(1 - 2 * (n : ℝ) - 2 * s.re) * Real.tanh (y i)| +
        |2 * s.im / Real.cosh (y i)| +
        ∑ j ∈ Finset.univ.erase i,
          |cothCorrection (y i - y j) + Real.tanh ((y i + y j) / 2)| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ _ := by
      apply add_le_add (add_le_add ?_ hs) (Finset.sum_le_sum ?_)
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) ht
      · intro j _
        exact (abs_add_le _ _).trans ((add_le_add (abs_cothCorrection_le _)
          (Real.abs_tanh_lt_one _).le).trans (by norm_num))

end HuaPickrell
