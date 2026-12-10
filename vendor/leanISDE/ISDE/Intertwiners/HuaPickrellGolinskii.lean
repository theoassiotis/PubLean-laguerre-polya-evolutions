import ISDE.Intertwiners.HuaPickrellCayleySmallSquare

/-! The single-singularity specialization of the upper half of
Golinskii (1978), Theorem 1. The proof uses the two real Jacobi endpoint
estimates (5) and the absolute-value consequence of the parity formulas
(6a) and (6b). It checks the sine cancellation (7) and the scale change
to the upper half of Qiu, arXiv:1410.1167v1, equation (26).

Primary source: https://arar.sci.am/Content/380365/2.pdf#page=6. -/

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators

namespace ISDE

/-- Classical Jacobi polynomials with unit norm for
`(1 - x)^α * (1 + x)^β dx` on the real orthogonality interval. -/
def IsOrthonormalJacobiSequence (α β : ℝ) (P : ℕ → ℝ[X]) : Prop :=
  (∀ j, (P j).degree = (j : WithBot ℕ)) ∧
    ∀ i j, (∫ x in Ioo (-1 : ℝ) 1,
      (P i).eval x * (P j).eval x * ((1 - x) ^ α * (1 + x) ^ β)) =
      if i = j then 1 else 0

private theorem sqrtMul_eq_abs_sin (θ : ℝ) :
    Real.sqrt (1 - Real.cos θ) * Real.sqrt (1 + Real.cos θ) = |Real.sin θ| := by
  have hc₁ : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hc₂ : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  rw [← Real.sqrt_mul hc₁, show (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq_eq_abs]

private theorem cos_image_jacobiInterval :
    Real.cos '' Ioo 0 Real.pi = Ioo (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hθ' : θ ∈ Icc 0 Real.pi := Ioo_subset_Icc_self hθ
    constructor
    · simpa only [Real.cos_pi] using
        Real.strictAntiOn_cos hθ' ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    · simpa only [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hθ' hθ.1
  · intro hx
    exact ⟨Real.arccos x, ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩,
      Real.cos_arccos hx.1.le hx.2.le⟩

private theorem jacobiCosine_jacobian (α β θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    |-(Real.sin θ)| * ((1 - Real.cos θ) ^ α * (1 + Real.cos θ) ^ β) =
      (1 - Real.cos θ) ^ (α + 1 / 2) * (1 + Real.cos θ) ^ (β + 1 / 2) := by
  have hCos : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
    rw [← cos_image_jacobiInterval]
    exact ⟨θ, hθ, rfl⟩
  have hm : 0 < 1 - Real.cos θ := sub_pos.mpr hCos.2
  have hp : 0 < 1 + Real.cos θ := by linarith [hCos.1]
  rw [abs_neg, ← sqrtMul_eq_abs_sin θ, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.rpow_add hm, Real.rpow_add hp]
  ring

/-- The cosine substitution underlying the Jacobi parity formulas.
This retains the exact unnormalized weights and requires no endpoint
regularity of the test. -/
theorem integral_jacobiWeight_eq_cosine (α β : ℝ) (g : ℝ → ℂ) :
    (∫ x in Ioo (-1 : ℝ) 1, ((1 - x) ^ α * (1 + x) ^ β : ℝ) • g x) =
      ∫ θ in Ioo 0 Real.pi,
        ((1 - Real.cos θ) ^ (α + 1 / 2) *
          (1 + Real.cos θ) ^ (β + 1 / 2) : ℝ) • g (Real.cos θ) := by
  have hCos : InjOn Real.cos (Ioo 0 Real.pi) :=
    (Real.strictAntiOn_cos.mono Ioo_subset_Icc_self).injOn
  have hc := integral_image_eq_integral_abs_deriv_smul
    (s := Ioo 0 Real.pi) measurableSet_Ioo (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
    hCos (fun x => ((1 - x) ^ α * (1 + x) ^ β : ℝ) • g x)
  rw [cos_image_jacobiInterval] at hc
  rw [hc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [smul_smul, jacobiCosine_jacobian α β θ hθ]

/-- The same cosine substitution transports the weighted integrability
required by the Jacobi pairing. -/
theorem integrableOn_jacobiWeight_iff_cosine (α β : ℝ) (g : ℝ → ℂ) :
    IntegrableOn (fun x => ((1 - x) ^ α * (1 + x) ^ β : ℝ) • g x) (Ioo (-1 : ℝ) 1) ↔
      IntegrableOn (fun θ => ((1 - Real.cos θ) ^ (α + 1 / 2) *
        (1 + Real.cos θ) ^ (β + 1 / 2) : ℝ) • g (Real.cos θ)) (Ioo 0 Real.pi) := by
  have hCos : InjOn Real.cos (Ioo 0 Real.pi) :=
    (Real.strictAntiOn_cos.mono Ioo_subset_Icc_self).injOn
  have hc := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioo 0 Real.pi) measurableSet_Ioo (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
    hCos (fun x => ((1 - x) ^ α * (1 + x) ^ β : ℝ) • g x)
  rw [cos_image_jacobiInterval] at hc
  rw [hc]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [smul_smul, jacobiCosine_jacobian α β θ hθ]

/-- Golinskii (5), the regularized real Jacobi bound from Szegő
Theorem 7.32.2 and the Jacobi norm asymptotics. -/
def JacobiEndpointBound (α β : ℝ) (P : ℕ → ℝ[X]) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ), 0 < j → ∀ x ∈ Icc (-1 : ℝ) 1,
    |(P j).eval x| ≤ C *
      (Real.sqrt (1 - x) + 1 / (j : ℝ)) ^ (-α - 1 / 2) *
      (Real.sqrt (1 + x) + 1 / (j : ℝ)) ^ (-β - 1 / 2)

/-- The absolute-value bounds given by the even and odd representations
in Golinskii (6a) and (6b). Here `J` and `K` are the two adjacent
orthonormal Jacobi families for the same angular polynomials. -/
def GolinskiiJacobiParityBound (P : ℕ → ℂ[X]) (J K : ℕ → ℝ[X]) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ), 2 ≤ n → ∀ θ ∈ Ioo (-Real.pi) Real.pi,
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    let bound := A * (|(J n).eval (Real.cos θ)| +
      |Real.sin θ| * |(K (n - 1)).eval (Real.cos θ)|)
    ‖(P (2 * n)).eval z‖ ≤ bound ∧ ‖(P (2 * n - 1)).eval z‖ ≤ bound

/-- The triangle-inequality step in the source parity bounds. It
accepts both phase choices and either order of the source coefficients. -/
theorem norm_jacobiParityExpression_le (a b : ℝ) (u v q : ℂ)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ‖q * (u * (a : ℂ) + v * (b : ℂ))‖ ≤ |a| + |b| := by
  rw [norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  rw [one_mul]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (abs_nonneg a))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv (abs_nonneg b))

private theorem sin_le_regularized_jacobiFactors (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |Real.sin θ| ≤
      (Real.sqrt (1 - Real.cos θ) + r) * (Real.sqrt (1 + Real.cos θ) + r) := by
  rw [← sqrtMul_eq_abs_sin θ]
  exact mul_le_mul (le_add_of_nonneg_right hr) (le_add_of_nonneg_right hr)
    (Real.sqrt_nonneg _) (by positivity)

private theorem jacobi_shifted_regularization_le (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) (hn : 2 ≤ n) (θ : ℝ) :
    (Real.sqrt (1 - Real.cos θ) + 1 / ((n - 1 : ℕ) : ℝ)) ^ (-1 : ℝ) *
        (Real.sqrt (1 + Real.cos θ) + 1 / ((n - 1 : ℕ) : ℝ)) ^ (-s - 1) ≤
      (Real.sqrt (1 - Real.cos θ) + 1 / (n : ℝ)) ^ (-1 : ℝ) *
        (Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ)) ^ (-s - 1) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hPrev : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hR : 1 / (n : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hPrev (by exact_mod_cast Nat.sub_le n 1)
  have hL : 0 < Real.sqrt (1 - Real.cos θ) + 1 / (n : ℝ) := by positivity
  have hU : 0 < Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ) := by positivity
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos hL (by gcongr) (by norm_num))
    (Real.rpow_le_rpow_of_nonpos hU (by gcongr) (by linarith))
    (by positivity) (by positivity)

private theorem jacobi_sine_cancellation (s θ : ℝ) (n : ℕ) (hn : 0 < n) :
    |Real.sin θ| *
      ((Real.sqrt (1 - Real.cos θ) + 1 / (n : ℝ)) ^ (-1 : ℝ) *
        (Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ)) ^ (-s - 1)) ≤
        (Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ)) ^ (-s) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  let L := Real.sqrt (1 - Real.cos θ) + 1 / (n : ℝ)
  let R := Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  change |Real.sin θ| * (L ^ (-1 : ℝ) * R ^ (-s - 1)) ≤ R ^ (-s)
  calc
    _ ≤ (L * R) * (L ^ (-1 : ℝ) * R ^ (-s - 1)) :=
      mul_le_mul_of_nonneg_right (sin_le_regularized_jacobiFactors θ (by positivity)) (by positivity)
    _ = (L * L⁻¹) * (R * R ^ (-s - 1)) := by rw [Real.rpow_neg_one]; ring
    _ = R ^ (-s) := by
      rw [mul_inv_cancel₀ hL.ne', one_mul]
      conv_lhs => arg 1; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR]
      congr 1
      ring

/-- The single-singularity form of Golinskii's estimate, before the
degree and chord-length renormalization used by Qiu. -/
theorem golinskiiJacobiParity_bound (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (P : ℕ → ℂ[X]) (J K : ℕ → ℝ[X])
    (hJ : JacobiEndpointBound (-1 / 2) (s - 1 / 2) J)
    (hK : JacobiEndpointBound (1 / 2) (s + 1 / 2) K)
    (hParity : GolinskiiJacobiParityBound P J K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      let z := Complex.exp ((θ : ℂ) * Complex.I)
      let bound := C * (Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ)) ^ (-s)
      ‖(P (2 * n)).eval z‖ ≤ bound ∧ ‖(P (2 * n - 1)).eval z‖ ≤ bound := by
  obtain ⟨C₁, hC₁, hJbd⟩ := hJ
  obtain ⟨C₂, hC₂, hKbd⟩ := hK
  obtain ⟨A, hA, hParity⟩ := hParity
  refine ⟨A * (C₁ + C₂), mul_nonneg hA (add_nonneg hC₁ hC₂), ?_⟩
  intro n hn θ hθ
  have hn₀ : 0 < n := by omega
  have hn₁ : 0 < n - 1 := by omega
  have hx : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  let R := Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ)
  have hBase : |(J n).eval (Real.cos θ)| ≤ C₁ * R ^ (-s) := by
    have h := hJbd n hn₀ (Real.cos θ) hx
    rw [show -(-1 / 2 : ℝ) - 1 / 2 = 0 by ring,
      show -(s - 1 / 2) - 1 / 2 = -s by ring,
      Real.rpow_zero, mul_one] at h
    exact h
  have hShift : |Real.sin θ| * |(K (n - 1)).eval (Real.cos θ)| ≤ C₂ * R ^ (-s) := by
    have h := hKbd (n - 1) hn₁ (Real.cos θ) hx
    rw [show -(1 / 2 : ℝ) - 1 / 2 = -1 by ring,
      show -(s + 1 / 2) - 1 / 2 = -s - 1 by ring, mul_assoc] at h
    calc
      _ ≤ |Real.sin θ| * (C₂ *
          ((Real.sqrt (1 - Real.cos θ) + 1 / (n : ℝ)) ^ (-1 : ℝ) *
            R ^ (-s - 1))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact h.trans (mul_le_mul_of_nonneg_left (jacobi_shifted_regularization_le s hs n hn θ) hC₂)
      _ = C₂ * (|Real.sin θ| *
          ((Real.sqrt (1 - Real.cos θ) + 1 / (n : ℝ)) ^ (-1 : ℝ) *
            R ^ (-s - 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (jacobi_sine_cancellation s θ n hn₀) hC₂
  have hDom : |(J n).eval (Real.cos θ)| + |Real.sin θ| * |(K (n - 1)).eval (Real.cos θ)| ≤
      (C₁ + C₂) * R ^ (-s) := by
    rw [add_mul]
    exact add_le_add hBase hShift
  have hDom' := mul_le_mul_of_nonneg_left hDom hA
  rw [← mul_assoc] at hDom'
  exact ⟨(hParity n hn θ hθ).1.trans hDom', (hParity n hn θ hθ).2.trans hDom'⟩

def qiuAngularChord (θ : ℝ) : ℝ :=
  ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖

theorem norm_exp_i (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem qiuAngularChord_le_two (θ : ℝ) : qiuAngularChord θ ≤ 2 := by
  unfold qiuAngularChord
  exact (norm_add_le _ _).trans_eq (by rw [norm_one, norm_exp_i]; norm_num)

theorem qiuAngularChord_sq (θ : ℝ) :
    qiuAngularChord θ ^ 2 = 2 * (1 + Real.cos θ) := by
  unfold qiuAngularChord
  rw [← Complex.normSq_eq_norm_sq, Complex.exp_ofReal_mul_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem qiuAngularChord_comparison (θ : ℝ) :
    Real.sqrt (1 + Real.cos θ) ≤ qiuAngularChord θ ∧
      qiuAngularChord θ ≤ 2 * Real.sqrt (1 + Real.cos θ) := by
  have hBase : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  have hs := Real.sq_sqrt hBase
  have hD := qiuAngularChord_sq θ
  have hD₀ : 0 ≤ qiuAngularChord θ := norm_nonneg _
  refine ⟨(sq_le_sq₀ (Real.sqrt_nonneg _) hD₀).mp ?_, (sq_le_sq₀ hD₀ (by positivity)).mp ?_⟩
  · linarith
  · nlinarith

private theorem rpow_le_of_two_way_mul {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hab : a ≤ C * b) (hba : b ≤ C * a) (r : ℝ) : a ^ r ≤ C ^ |r| * b ^ r := by
  by_cases hr : 0 ≤ r
  · calc
      a ^ r ≤ (C * b) ^ r := Real.rpow_le_rpow ha.le hab hr
      _ = _ := by rw [Real.mul_rpow hC.le hb.le, abs_of_nonneg hr]
  · have hr' : r < 0 := lt_of_not_ge hr
    have hdiv : b / C ≤ a := (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hba)
    calc
      a ^ r ≤ (b / C) ^ r := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv hr'.le
      _ = _ := by rw [Real.div_rpow hb.le hC.le, abs_of_neg hr', Real.rpow_neg hC.le, div_eq_mul_inv,
        mul_comm]

private theorem golinskii_rpow_renormalization (s θ : ℝ) (n j : ℕ)
    (hn : 2 ≤ n) (hj : j = 2 * n ∨ j = 2 * n - 1) :
    (Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ)) ^ (-s) ≤
      (3 : ℝ) ^ |s| * (qiuAngularChord θ + 1 / ((j + 2 : ℕ) : ℝ)) ^ (-s) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hJ : (0 : ℝ) < (j + 2 : ℕ) := by positivity
  have hLow : (n : ℝ) ≤ (j + 2 : ℕ) := by exact_mod_cast (show n ≤ j + 2 by omega)
  have hHigh : ((j + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show j + 2 ≤ 3 * n by omega)
  let u := Real.sqrt (1 + Real.cos θ)
  let a := u + 1 / (n : ℝ)
  let b := qiuAngularChord θ + 1 / ((j + 2 : ℕ) : ℝ)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hD : 0 ≤ qiuAngularChord θ := norm_nonneg _
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hR₁ : 1 / (n : ℝ) ≤ 3 / ((j + 2 : ℕ) : ℝ) :=
    (div_le_div_iff₀ hN hJ).mpr (by simpa only [one_mul] using hHigh)
  have hR₂ : 1 / ((j + 2 : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hN hLow
  have h := qiuAngularChord_comparison θ
  change u ≤ qiuAngularChord θ ∧ qiuAngularChord θ ≤ 2 * u at h
  have hab : a ≤ 3 * b := by
    dsimp [a, b]
    linarith [h.1, hR₁, hD, show 3 / ((j + 2 : ℕ) : ℝ) = 3 * (1 / ((j + 2 : ℕ) : ℝ)) by ring]
  have hba : b ≤ 3 * a := by
    dsimp [a, b]
    linarith [h.2, hR₂, hu, show 0 ≤ 1 / (n : ℝ) by positivity]
  simpa only [abs_neg] using rpow_le_of_two_way_mul ha hb (by norm_num : (0 : ℝ) < 3) hab hba (-s)

def circlePolynomialCoefficientBound (P : ℂ[X]) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖

private theorem circlePolynomialCoefficientBound_nonneg (P : ℂ[X]) :
    0 ≤ circlePolynomialCoefficientBound P :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem norm_eval_exp_le_coefficientBound (P : ℂ[X]) (θ : ℝ) :
    ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ circlePolynomialCoefficientBound P := by
  rw [P.eval_eq_sum_range]
  apply (norm_sum_le _ _).trans
  simp only [circlePolynomialCoefficientBound, norm_mul, norm_pow, norm_exp_i, one_pow, mul_one]
  exact le_rfl

private theorem golinskii_low_degree_bound (s : ℝ) (P : ℕ → ℂ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, j < 3 → ∀ θ : ℝ,
      ‖(P j).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        C * (qiuAngularChord θ + 1 / ((j + 2 : ℕ) : ℝ)) ^ (-s) := by
  let B := ∑ j ∈ Finset.range 3, circlePolynomialCoefficientBound (P j)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => circlePolynomialCoefficientBound_nonneg (P j))
  refine ⟨B * (4 : ℝ) ^ |s|, mul_nonneg hB (by positivity), fun j hj θ => ?_⟩
  let v := qiuAngularChord θ + 1 / ((j + 2 : ℕ) : ℝ)
  have hJ : (0 : ℝ) < (j + 2 : ℕ) := by positivity
  have hJ₁ : (2 : ℝ) ≤ (j + 2 : ℕ) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
  have hJ₂ : ((j + 2 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show j + 2 ≤ 4 by omega)
  have hv : 0 < v := by
    have : 0 ≤ qiuAngularChord θ := norm_nonneg _
    dsimp [v]
    positivity
  have hLow : 1 ≤ 4 * v := by
    have h := one_div_le_one_div_of_le hJ hJ₂
    have hD : 0 ≤ qiuAngularChord θ := norm_nonneg _
    dsimp [v]
    linarith
  have hHigh : v ≤ 4 * 1 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hJ₁
    dsimp [v]
    linarith [qiuAngularChord_le_two θ]
  have hscale : (1 : ℝ) ≤ (4 : ℝ) ^ |s| * v ^ (-s) := by
    simpa only [Real.one_rpow, abs_neg] using
      rpow_le_of_two_way_mul (by norm_num : (0 : ℝ) < 1) hv (by norm_num : (0 : ℝ) < 4)
        hLow hHigh (-s)
  calc
    _ ≤ circlePolynomialCoefficientBound (P j) := norm_eval_exp_le_coefficientBound (P j) θ
    _ ≤ B := Finset.single_le_sum (fun k _ => circlePolynomialCoefficientBound_nonneg (P k))
      (Finset.mem_range.mpr hj)
    _ ≤ _ := by
      simpa only [mul_one, ← mul_assoc] using mul_le_mul_of_nonneg_left hscale hB

/-- The finite-angle Jacobi bounds (5), together with the source
parity comparison (6), give the named upper estimate from Qiu (26). -/
theorem huaPickrellGolinskiiAngularUpperBound_of_jacobi (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (P : ℕ → ℂ[X]) (J K : ℕ → ℝ[X])
    (hJ : JacobiEndpointBound (-1 / 2) (s - 1 / 2) J)
    (hK : JacobiEndpointBound (1 / 2) (s + 1 / 2) K)
    (hParity : GolinskiiJacobiParityBound P J K) :
    HuaPickrellGolinskiiAngularUpperBound s P := by
  obtain ⟨C, hC, hAll⟩ := golinskiiJacobiParity_bound s hs P J K hJ hK hParity
  obtain ⟨C₀, hC₀, hLow⟩ := golinskii_low_degree_bound s P
  let C₁ := C * (3 : ℝ) ^ |s|
  have hC₁ : 0 ≤ C₁ := mul_nonneg hC (by positivity)
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, fun j θ hθ => ?_⟩
  let d := (qiuAngularChord θ + 1 / ((j + 2 : ℕ) : ℝ)) ^ (-s)
  have hd : 0 ≤ d := by
    have : 0 ≤ qiuAngularChord θ := norm_nonneg _
    dsimp [d]
    positivity
  change _ ≤ (C₀ + C₁) * d
  by_cases hj : j < 3
  · exact (hLow j hj θ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) hd)
  let n := (j + 1) / 2
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hj' : j = 2 * n ∨ j = 2 * n - 1 := by dsimp [n]; omega
  have hParity' : ‖(P j).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      C * (Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ)) ^ (-s) := by
    rcases hj' with hjEven | hjOdd
    · rw [hjEven]
      exact (hAll n hn θ hθ).1
    · rw [hjOdd]
      exact (hAll n hn θ hθ).2
  calc
    _ ≤ C * (Real.sqrt (1 + Real.cos θ) + 1 / (n : ℝ)) ^ (-s) := hParity'
    _ ≤ C₁ * d := by
      simpa only [C₁, d, ← mul_assoc] using
        mul_le_mul_of_nonneg_left (golinskii_rpow_renormalization s θ n j hn hj') hC
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hd

/-- The auxiliary function in Szegő (7.31.2), applied in the proof
of the Jacobi estimate (7.32.5). -/
def szegoSoninEnvelope (y v φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  y x ^ 2 + v x ^ 2 / φ x

/-- Szegő (7.31.3) for the system `y' = v`, `v' = -φ y`. -/
theorem hasDerivAt_szegoSoninEnvelope {y v φ : ℝ → ℝ} {x φ' : ℝ}
    (hy : HasDerivAt y (v x) x) (hv : HasDerivAt v (-φ x * y x) x)
    (hφ : HasDerivAt φ φ' x) (hφ₀ : φ x ≠ 0) :
    HasDerivAt (szegoSoninEnvelope y v φ) (-φ' * (v x / φ x) ^ 2) x := by
  unfold szegoSoninEnvelope
  convert (hy.pow 2).add ((hv.pow 2).div hφ hφ₀) using 1
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

/-- On an interval of positive potential, the Sonin envelope is
nondecreasing when the potential is nonincreasing, and conversely. -/
theorem szegoSoninEnvelope_monotonicity {I : Set ℝ} (hI : Convex ℝ I)
    {y v φ φ' : ℝ → ℝ} (hy : ∀ x ∈ I, HasDerivAt y (v x) x)
    (hv : ∀ x ∈ I, HasDerivAt v (-φ x * y x) x)
    (hφ : ∀ x ∈ I, HasDerivAt φ (φ' x) x) (hφ₀ : ∀ x ∈ I, 0 < φ x) :
    ((∀ x ∈ I, φ' x ≤ 0) → MonotoneOn (szegoSoninEnvelope y v φ) I) ∧
      ((∀ x ∈ I, 0 ≤ φ' x) → AntitoneOn (szegoSoninEnvelope y v φ) I) := by
  have hD (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (szegoSoninEnvelope y v φ) (-φ' x * (v x / φ x) ^ 2) x :=
    hasDerivAt_szegoSoninEnvelope (hy x hx) (hv x hx) (hφ x hx) (hφ₀ x hx).ne'
  have hCont : ContinuousOn (szegoSoninEnvelope y v φ) I :=
    fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have hDiff (x : ℝ) (hx : x ∈ interior I) :
      DifferentiableWithinAt ℝ (szegoSoninEnvelope y v φ) (interior I) x :=
    (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
  constructor
  · intro hNeg
    apply monotoneOn_of_deriv_nonneg hI hCont hDiff
    intro x hx
    rw [(hD x (interior_subset hx)).deriv]
    exact mul_nonneg (neg_nonneg.mpr (hNeg x (interior_subset hx))) (sq_nonneg _)
  · intro hPos
    apply antitoneOn_of_deriv_nonpos hI hCont hDiff
    intro x hx
    rw [(hD x (interior_subset hx)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hPos x (interior_subset hx))) (sq_nonneg _)

/-- Szegő's Jacobi potential in (7.32.8). -/
def szegoJacobiPotential (n : ℕ) (α β θ : ℝ) : ℝ :=
  (1 / 4 - α ^ 2) / (4 * Real.sin (θ / 2) ^ 2) +
    (1 / 4 - β ^ 2) / (4 * Real.cos (θ / 2) ^ 2) +
    ((n : ℝ) + (α + β + 1) / 2) ^ 2

/-- In the two Jacobi families used by Golinskii, `α = ±1/2` and the
first singular term disappears. The derivative then has the sign of
`1/4 - β²` on the whole open half-circle. -/
theorem hasDerivAt_szegoJacobiPotential_of_firstSquare (n : ℕ) {α β θ : ℝ}
    (hα : α ^ 2 = 1 / 4) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (szegoJacobiPotential n α β)
      ((1 / 4 - β ^ 2) * Real.sin (θ / 2) / (4 * Real.cos (θ / 2) ^ 3)) θ := by
  have hCosPos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hCos : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-(Real.sin (θ / 2)) / 2) θ := by
    have hArg : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ :=
      (hasDerivAt_id θ).div_const 2
    convert (Real.hasDerivAt_cos (θ / 2)).comp θ hArg using 1
    · rfl
    · ring
  have h := (((hCos.pow 2).const_mul 4).inv (by positivity : (4 * Real.cos (θ / 2) ^ 2) ≠ 0)).const_mul
    (1 / 4 - β ^ 2)
  have hFunction : szegoJacobiPotential n α β = fun x =>
      (1 / 4 - β ^ 2) * (4 * Real.cos (x / 2) ^ 2)⁻¹ +
        ((n : ℝ) + (α + β + 1) / 2) ^ 2 := by
    funext x
    simp only [szegoJacobiPotential, hα, sub_self, div_eq_mul_inv, zero_mul, zero_add]
  rw [hFunction]
  convert h.add_const (((n : ℝ) + (α + β + 1) / 2) ^ 2) using 1
  simp only [Pi.pow_apply]
  push_cast
  field_simp

/-- The two signs of the Sonin derivative specialized to the single
singularity in Golinskii's Jacobi reduction. -/
theorem szegoJacobiSoninEnvelope_monotonicity (n : ℕ) {α β : ℝ} (hα : α ^ 2 = 1 / 4)
    {I : Set ℝ} (hI : Convex ℝ I) (hIA : I ⊆ Ioo 0 Real.pi)
    {y v : ℝ → ℝ} (hy : ∀ x ∈ I, HasDerivAt y (v x) x)
    (hv : ∀ x ∈ I, HasDerivAt v (-szegoJacobiPotential n α β x * y x) x)
    (hφ₀ : ∀ x ∈ I, 0 < szegoJacobiPotential n α β x) :
    ((1 / 4 - β ^ 2 ≤ 0) → MonotoneOn (szegoSoninEnvelope y v (szegoJacobiPotential n α β)) I) ∧
      ((0 ≤ 1 / 4 - β ^ 2) → AntitoneOn (szegoSoninEnvelope y v (szegoJacobiPotential n α β)) I) := by
  let w (θ : ℝ) := (1 / 4 - β ^ 2) * Real.sin (θ / 2) / (4 * Real.cos (θ / 2) ^ 3)
  have h := szegoSoninEnvelope_monotonicity hI hy hv
    (fun x hx => hasDerivAt_szegoJacobiPotential_of_firstSquare n hα (hIA hx)) hφ₀
  have hPos (x : ℝ) (hx : x ∈ I) :
      0 ≤ Real.sin (x / 2) ∧ 0 < Real.cos (x / 2) := by
    have hx' := hIA hx
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith [hx'.1]) (by linarith [hx'.2, Real.pi_pos])).le,
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx'.1, Real.pi_pos], by linarith [hx'.2]⟩⟩
  constructor
  · intro hs
    apply h.1
    intro x hx
    change w x ≤ 0
    have h0 := hPos x hx
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs h0.1)
      (mul_nonneg (by norm_num) (pow_nonneg h0.2.le _))
  · intro hs
    apply h.2
    intro x hx
    change 0 ≤ w x
    have h0 := hPos x hx
    exact div_nonneg (mul_nonneg hs h0.1) (mul_nonneg (by norm_num) (pow_nonneg h0.2.le _))

end ISDE
