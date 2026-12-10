module

public import InverseWishart.LaguerreDifferential
public import InverseWishart.LaguerreEnergy

/-! A direct energy proof of the fixed-window branch of Lemma 5.3. -/

@[expose] public section

open scoped Polynomial
open Filter Polynomial Set

namespace InverseWishart

open Draft

private noncomputable def laguerreFrequency (ν : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) + (ν + 1) / 2

private noncomputable def laguerreRegularNorm (ν : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Real.Gamma ((n : ℝ) + ν + 1) / ((n.factorial : ℝ) * (n : ℝ)^ν))

private noncomputable def normalArgument (ell : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) * t^2 / (4 * ell)

private noncomputable def normalArgumentDerivative (ell : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) * t / (2 * ell)

private noncomputable def normalAmplitude (ν ell t : ℝ) : ℝ :=
  t^(ν + 1 / 2) * Real.exp (-(t^2) / (8 * ell))

private noncomputable def normalAmplitudeSlope (ν ell t : ℝ) : ℝ :=
  (ν + 1 / 2) / t - t / (4 * ell)

private noncomputable def normalForm (ν ell c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  c * normalAmplitude ν ell t * (regularLaguerrePolynomial ν n).eval (normalArgument ell n t)

private noncomputable def normalFormDerivative (ν ell c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  let p := regularLaguerrePolynomial ν n
  let z := normalArgument ell n t
  c * normalAmplitude ν ell t *
    (normalAmplitudeSlope ν ell t * p.eval z +
      normalArgumentDerivative ell n t * p.derivative.eval z)

private theorem hasDerivAt_normalArgument {ell : ℝ} (hell : 0 < ell) (n : ℕ) (t : ℝ) :
    HasDerivAt (normalArgument ell n) (normalArgumentDerivative ell n t) t := by
  convert ((hasDerivAt_pow 2 t).const_mul (n : ℝ)).div_const (4 * ell) using 1
  · rfl
  · change (n : ℝ) * t / (2 * ell) = (n : ℝ) * ((2 : ℝ) * t^((2 : ℕ) - 1)) / (4 * ell)
    norm_num
    field_simp [hell.ne']
    ring

private theorem hasDerivAt_normalArgumentDerivative (ell : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (normalArgumentDerivative ell n) ((n : ℝ) / (2 * ell)) t := by
  change HasDerivAt (fun y : ℝ => (n : ℝ) * y / (2 * ell)) _ t
  simpa only [id_eq, mul_one] using
    ((hasDerivAt_id t).const_mul (n : ℝ)).div_const (2 * ell)

private theorem hasDerivAt_normalAmplitudeSlope (ν ell : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (normalAmplitudeSlope ν ell)
      (-(ν + 1 / 2) / t^2 - 1 / (4 * ell)) t := by
  have h₁ := (hasDerivAt_inv ht.ne').const_mul (ν + 1 / 2)
  have h₂ := (hasDerivAt_id t).div_const (4 * ell)
  convert h₁.sub h₂ using 1
  · funext y
    change (ν + 1 / 2) / y - y / (4 * ell) = (ν + 1 / 2) * y⁻¹ - y / (4 * ell)
    rw [div_eq_mul_inv (ν + 1 / 2)]
  · simp only [div_eq_mul_inv, mul_neg, neg_mul]

private theorem hasDerivAt_normalAmplitude (ν : ℝ) {ell t : ℝ} (hell : 0 < ell) (ht : 0 < t) :
    HasDerivAt (normalAmplitude ν ell)
      (normalAmplitude ν ell t * normalAmplitudeSlope ν ell t) t := by
  have hp := Real.hasDerivAt_rpow_const (p := ν + 1 / 2) (Or.inl ht.ne')
  have he := ((hasDerivAt_pow 2 t).neg.div_const (8 * ell)).exp
  convert hp.mul he using 1
  · rfl
  · change (t^(ν + 1/2) * Real.exp (-(t^2) / (8*ell))) * ((ν + 1/2)/t - t/(4*ell)) =
      ((ν + 1/2) * t^(ν + 1/2 - 1)) * Real.exp (-(t^2) / (8*ell)) +
        t^(ν + 1/2) * (Real.exp (-(t^2) / (8*ell)) * (-(2 * t^((2 : ℕ)-1)) / (8*ell)))
    rw [Real.rpow_sub_one ht.ne']
    norm_num
    field_simp [ht.ne', hell.ne']
    ring

private theorem hasDerivAt_normalForm (ν : ℝ) {ell : ℝ} (hell : 0 < ell) (c : ℝ)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (normalForm ν ell c n) (normalFormDerivative ν ell c n t) t := by
  let p := regularLaguerrePolynomial ν n
  have hp := (p.hasDerivAt (normalArgument ell n t)).comp t (hasDerivAt_normalArgument hell n t)
  convert ((hasDerivAt_normalAmplitude ν hell ht).const_mul c).mul hp using 1
  · rfl
  · dsimp [p, normalFormDerivative, Function.comp_def]
    ring

private theorem hasDerivAt_normalFormDerivative (ν : ℝ) (hν : -1 < ν)
    {n : ℕ} (hn : 0 < n) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    let ell := laguerreFrequency ν n
    HasDerivAt (normalFormDerivative ν ell c n)
      (-(1 + (1 / 4 - ν^2) / t^2 - t^2 / (16 * ell^2)) * normalForm ν ell c n t) t := by
  let ell := laguerreFrequency ν n
  let p := regularLaguerrePolynomial ν n
  let z := normalArgument ell n t
  let dz := normalArgumentDerivative ell n t
  let a := normalAmplitude ν ell t
  let b := normalAmplitudeSlope ν ell t
  let db := -(ν + 1 / 2) / t^2 - 1 / (4 * ell)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hell : 0 < ell := by
    dsimp [ell, laguerreFrequency]
    linarith
  have hp := (p.hasDerivAt z).comp t (hasDerivAt_normalArgument hell n t)
  have hdp := (p.derivative.hasDerivAt z).comp t (hasDerivAt_normalArgument hell n t)
  have hsum := ((hasDerivAt_normalAmplitudeSlope ν ell ht).mul hp).add
    ((hasDerivAt_normalArgumentDerivative ell n t).mul hdp)
  have hw := ((hasDerivAt_normalAmplitude ν hell ht).const_mul c).mul hsum
  have hdz : dz^2 = ((n : ℝ) / ell) * z := by
    dsimp [dz, z, normalArgumentDerivative, normalArgument]
    field_simp [hell.ne']
    ring
  have hfirst : 2 * b * dz + (n : ℝ) / (2 * ell) =
      ((n : ℝ) / ell) * (ν + 1 - z / (n : ℝ)) := by
    dsimp [z, dz, b, normalArgument, normalArgumentDerivative, normalAmplitudeSlope]
    field_simp [hell.ne', ht.ne', hn'.ne']
    ring
  have hpotential : b^2 + db - (n : ℝ) / ell =
      -(1 + (1 / 4 - ν^2) / t^2 - t^2 / (16 * ell^2)) := by
    dsimp [b, db, normalAmplitudeSlope]
    field_simp [hell.ne', ht.ne']
    dsimp [ell, laguerreFrequency]
    ring
  have hode : z * p.derivative.derivative.eval z +
      (ν + 1 - z / (n : ℝ)) * p.derivative.eval z + p.eval z = 0 :=
    regularLaguerrePolynomial_ode ν hν hn z
  have hf : c * a * ((b^2 + db) * p.eval z +
      (2 * b * dz + (n : ℝ) / (2 * ell)) * p.derivative.eval z +
      dz^2 * p.derivative.derivative.eval z) =
      -(1 + (1 / 4 - ν^2) / t^2 - t^2 / (16 * ell^2)) * (c * a * p.eval z) := by
    rw [← hpotential, hfirst, hdz]
    linear_combination (c * a * ((n : ℝ) / ell)) * hode
  have hx : HasDerivAt (normalFormDerivative ν ell c n)
      (c * a * ((b^2 + db) * p.eval z +
        (2 * b * dz + (n : ℝ) / (2 * ell)) * p.derivative.eval z +
        dz^2 * p.derivative.derivative.eval z)) t := by
    convert hw using 1
    · rfl
    · simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      dsimp only [a, b, db, dz, z]
      ring
  change HasDerivAt (normalFormDerivative ν ell c n)
    (-(1 + (1 / 4 - ν^2) / t^2 - t^2 / (16 * ell^2)) * (c * a * p.eval z)) t
  rwa [← hf]

private noncomputable def laguerreNormalScale (ν : ℝ) (n : ℕ) : ℝ :=
  (normalArgument (laguerreFrequency ν n) n 1)^(ν / 2) * laguerreRegularNorm ν n

private theorem normalForm_initialEnergy_bounded (ν : ℝ) (hν : -1 < ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 0 < n →
      normalForm ν (laguerreFrequency ν n) (laguerreNormalScale ν n) n 1 ^ 2 +
        normalFormDerivative ν (laguerreFrequency ν n) (laguerreNormalScale ν n) n 1 ^ 2 ≤ B := by
  obtain ⟨D, hD, hpoly⟩ := regularLaguerrePolynomial_eval_derivative_bound ν hν
  obtain ⟨C, hC, hratio⟩ := gammaFactorialRatio_bounded ν hν
  let lower := (1 : ℝ) / (4 * (1 + (ν + 1) / 2))
  have hνp : 0 < ν + 1 := by linarith
  have hlower : 0 < lower := by dsimp [lower]; positivity
  let P := D * Real.exp 1
  let A := max 1 (lower^(ν / 2)) * Real.sqrt C * P
  let S := |ν + 1 / 2| + 1
  have hP : 0 < P := mul_pos hD (Real.exp_pos _)
  have hA : 0 < A := mul_pos (mul_pos (zero_lt_one.trans_le (le_max_left ..))
    (Real.sqrt_pos.mpr hC)) hP
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨A^2 + (A * (S + 1))^2, by positivity, fun n hn => ?_⟩
  let ell := laguerreFrequency ν n
  let z := normalArgument ell n 1
  let a := normalAmplitude ν ell 1
  let c := laguerreNormalScale ν n
  let b := normalAmplitudeSlope ν ell 1
  let dz := normalArgumentDerivative ell n 1
  let p := regularLaguerrePolynomial ν n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnell : (n : ℝ) ≤ ell := by dsimp [ell, laguerreFrequency]; linarith
  have hell₁ : 1 ≤ ell := hn₁.trans hnell
  have hell : 0 < ell := zero_lt_one.trans_le hell₁
  have hz_eq : z = (n : ℝ) / (4 * ell) := by simp [z, normalArgument]
  have hz : 0 < z := by rw [hz_eq]; positivity
  have hz₁ : z ≤ 1 := by
    rw [hz_eq, div_le_iff₀ (by positivity)]
    linarith
  have hzlo : lower ≤ z := by
    rw [hz_eq]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + (ν + 1) / 2))
      (by positivity : (0 : ℝ) < 4 * ell)).mpr
    change 1 * (4 * ell) ≤ (n : ℝ) * (4 * (1 + (ν + 1) / 2))
    dsimp [ell, laguerreFrequency]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) (show 0 ≤ ν + 1 by linarith)]
  have hpow : z^(ν/2) ≤ max 1 (lower^(ν/2)) := by
    by_cases hr : 0 ≤ ν / 2
    · exact (Real.rpow_le_rpow hz.le hz₁ hr).trans (by simp)
    · exact (Real.rpow_le_rpow_of_nonpos hlower hzlo (le_of_not_ge hr)).trans (le_max_right ..)
  have hnorm : laguerreRegularNorm ν n ≤ Real.sqrt C := by
    apply Real.sqrt_le_sqrt
    exact (div_le_iff₀ (mul_pos (by exact_mod_cast Nat.factorial_pos n)
      (Real.rpow_pos_of_pos hn' _))).mpr (hratio n hn)
  have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg hz.le _) (Real.sqrt_nonneg _)
  have hc' : c ≤ max 1 (lower^(ν/2)) * Real.sqrt C :=
    mul_le_mul hpow hnorm (Real.sqrt_nonneg _) (zero_le_one.trans (le_max_left ..))
  have ha_eq : a = Real.exp (-(1 : ℝ) / (8 * ell)) := by simp [a, normalAmplitude]
  have ha₀ : 0 ≤ a := by rw [ha_eq]; positivity
  have ha₁ : a ≤ 1 := by
    rw [ha_eq, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hb : |b| ≤ S := by
    have hsmall : (1 : ℝ) / (4 * ell) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc
      _ = |(ν + 1 / 2) - 1 / (4 * ell)| := by simp [b, normalAmplitudeSlope]
      _ ≤ |ν + 1 / 2| + |(1 : ℝ) / (4 * ell)| := abs_sub _ _
      _ ≤ S := add_le_add le_rfl ((abs_of_nonneg (by positivity)).trans_le hsmall)
  have hdz₀ : 0 ≤ dz := by dsimp [dz, normalArgumentDerivative]; positivity
  have hdz₁ : dz ≤ 1 := by
    rw [show dz = (n : ℝ) / (2 * ell) by simp [dz, normalArgumentDerivative]]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hEval : |p.eval z| ≤ P := (hpoly n hn z).1.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((abs_of_pos hz).trans_le hz₁)) hD.le)
  have hDer : |p.derivative.eval z| ≤ P := (hpoly n hn z).2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((abs_of_pos hz).trans_le hz₁)) hD.le)
  have hcA : c * a ≤ max 1 (lower^(ν/2)) * Real.sqrt C :=
    (mul_le_of_le_one_right hc ha₁).trans hc'
  have hv : |c * a * p.eval z| ≤ A := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc ha₀)]
    exact mul_le_mul hcA hEval (abs_nonneg _) (by positivity)
  have hsum : |b * p.eval z + dz * p.derivative.eval z| ≤ P * (S + 1) := calc
    _ ≤ |b * p.eval z| + |dz * p.derivative.eval z| := abs_add_le _ _
    _ ≤ S * P + 1 * P := by
      rw [abs_mul, abs_mul, abs_of_nonneg hdz₀]
      exact add_le_add (mul_le_mul hb hEval (abs_nonneg _) hS.le)
        (mul_le_mul hdz₁ hDer (abs_nonneg _) zero_le_one)
    _ = _ := by ring
  have hw : |c * a * (b * p.eval z + dz * p.derivative.eval z)| ≤ A * (S + 1) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc ha₀)]
    simpa only [A, mul_assoc] using mul_le_mul hcA hsum (abs_nonneg _) (by positivity)
  change (c * a * p.eval z)^2 + (c * a * (b * p.eval z + dz * p.derivative.eval z))^2 ≤ _
  exact add_le_add ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hv 2))
    ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hw 2))

private theorem normalForm_eq_signed (ν : ℝ) (hν : -1 < ν) {n : ℕ} (hn : 0 < n)
    (x : Positive) :
    let ell := laguerreFrequency ν n
    let t := 2 * Real.sqrt (ell * x.val)
    normalForm ν ell (laguerreNormalScale ν n) n t =
      Real.sqrt t * ((-1 : ℝ)^n * laguerreWavefunction ν n x) := by
  let ell := laguerreFrequency ν n
  let t := 2 * Real.sqrt (ell * x.val)
  let z := normalArgument ell n t
  let a₀ := normalArgument ell n 1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hell : 0 < ell := by dsimp [ell, laguerreFrequency]; linarith
  have hroot := Real.sqrt_pos.mpr (mul_pos hell x.property)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₂ : t^2 = 4 * ell * x.val := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hell.le x.property.le)]
    ring
  have hz : 0 < z := by dsimp [z, normalArgument]; positivity
  have hz_eq : z = (n : ℝ) * x.val := by
    dsimp only [z, normalArgument]
    rw [ht₂]
    field_simp [hell.ne']
  have ha_eq : z = a₀ * t^2 := by
    dsimp [z, a₀, normalArgument]
    ring
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀, normalArgument]; positivity
  have hpower : z ^ (ν / 2) = a₀ ^ (ν / 2) * t^ν := by
    rw [ha_eq, Real.mul_rpow ha₀ (sq_nonneg _), ← Real.rpow_natCast_mul ht.le 2,
      show ((2 : ℕ) : ℝ) * (ν / 2) = ν by push_cast; ring]
  have he : -(t^2) / (8 * ell) = -z / (2 * (n : ℝ)) := by
    rw [ht₂, hz_eq]
    field_simp [hell.ne', hn'.ne']
    ring
  have hloc : (⟨z / (n : ℝ), div_pos hz hn'⟩ : Positive) = x := by
    apply Subtype.ext
    change z / (n : ℝ) = x.val
    rw [hz_eq, mul_div_cancel_left₀ _ hn'.ne']
  have hw := signedLaguerreWave_eq_mehlerHeineWave ν hν hn hz
  rw [hloc, laguerreMehlerHeineWave, hpower] at hw
  change normalForm ν ell (laguerreNormalScale ν n) n t = _
  rw [hw, normalForm, normalAmplitude, eval_regularLaguerrePolynomial ν hν,
    show normalArgument ell n t = z from rfl, he, Real.sqrt_eq_rpow, Real.rpow_add ht]
  change (a₀^(ν/2) * laguerreRegularNorm ν n) *
      (t^ν * t^(1/2 : ℝ) * Real.exp (-z / (2 * (n : ℝ)))) * laguerreMehlerHeinePolynomial ν n z = _
  unfold laguerreRegularNorm
  ring

private theorem wavefunction_sq_eq (ν : ℝ) (hν : -1 < ν) (n : ℕ) (x : Positive) :
    laguerreWavefunction ν n x ^ 2 = laguerreWavefunctionSq ν n x.val := by
  rw [laguerreWavefunction, div_pow, mul_pow, Real.sq_sqrt (laguerreWeight_pos ν x).le,
    Real.sq_sqrt (laguerreNormSq_pos hν n).le, laguerreWavefunctionSq, mul_comm]

private theorem normalForm_energyExponent_le (ν w x ell t : ℝ) (hw : 1 ≤ w)
    (hell : 1 ≤ ell) (ht : 1 ≤ t) (hxw : x ≤ w) (ht₂ : t^2 = 4 * ell * x) :
    |1 / 4 - ν^2| * (1 - t⁻¹) + (t^3 - 1) / (48 * ell^2) ≤ |1 / 4 - ν^2| + w^2 := by
  have hell₀ : 0 < ell := zero_lt_one.trans_le hell
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have ht₂' : t^2 ≤ 4 * ell * w := by
    rw [ht₂]
    exact mul_le_mul_of_nonneg_left hxw (by positivity)
  have hellw : 1 ≤ ell * w := one_le_mul_of_one_le_of_one_le hell hw
  have ht' : t ≤ 2 * ell * w := by
    have hs : t^2 ≤ (2 * ell * w)^2 := ht₂'.trans (by nlinarith [sq_nonneg (ell*w-1)])
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hs
  have hcube : t ^ 3 ≤ 48 * ell^2 * w^2 := by
    calc
      t^3 = t * t^2 := by ring
      _ ≤ (2 * ell * w) * (4 * ell * w) := mul_le_mul ht' ht₂' (sq_nonneg _) (by positivity)
      _ ≤ _ := by
        have hprod : 0 ≤ ell^2 * w^2 := by positivity
        nlinarith
  have hfirst : |1 / 4 - ν^2| * (1 - t⁻¹) ≤ |1 / 4 - ν^2| := by
    apply mul_le_of_le_one_right (abs_nonneg _)
    linarith [inv_pos.mpr ht₀]
  have hlast : (t^3 - 1) / (48 * ell^2) ≤ w^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  linarith

/-- The fixed-window estimate of Lemma 5.3 for all ν > −1 and n ≥ 1. -/
theorem laguerreIntermediateWavefunctionBounds : LaguerreIntermediateWavefunctionBounds := by
  intro ν hν w hw
  obtain ⟨B, hB, hinitial⟩ := normalForm_initialEnergy_bounded ν hν
  let A := B * Real.exp (|1 / 4 - ν^2| + w^2)
  refine ⟨A, mul_pos hB (Real.exp_pos _), fun n hn x hx hxw => ?_⟩
  let ell := laguerreFrequency ν n
  let c := laguerreNormalScale ν n
  let t := 2 * Real.sqrt (ell * x)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnell : (n : ℝ) ≤ ell := by dsimp [ell, laguerreFrequency]; linarith
  have hell₁ : 1 ≤ ell := (by exact_mod_cast hn : (1 : ℝ) ≤ n).trans hnell
  have hell : 0 < ell := zero_lt_one.trans_le hell₁
  have hx₀ : 0 < x := (inv_pos.mpr hn').trans_le hx
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have ht₂ : t^2 = 4 * ell * x := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hell.le hx₀.le)]
    ring
  have hnx : 1 ≤ (n : ℝ) * x := by rwa [mul_comm, ← inv_le_iff_one_le_mul₀ hn']
  have hnx' : (n : ℝ) * x ≤ ell * x := mul_le_mul_of_nonneg_right hnell hx₀.le
  have ht₁ : 1 ≤ t := by
    have hs : (1 : ℝ)^2 ≤ t^2 := by rw [ht₂]; nlinarith
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) ht₀.le hs
  have hE := laguerre_energy_bound ν hell (fun s hs => hasDerivAt_normalForm ν hell c n (t := s) hs)
    (fun s hs => hasDerivAt_normalFormDerivative ν hν hn c (t := s) hs) ht₁
  have hExp : Real.exp (|1 / 4 - ν^2| * (1 - t⁻¹) + (t^3 - 1) / (48 * ell^2)) ≤
      Real.exp (|1 / 4 - ν^2| + w^2) :=
    Real.exp_le_exp.mpr (normalForm_energyExponent_le ν w x ell t hw hell₁ ht₁ hxw ht₂)
  have htW : t * laguerreWavefunctionSq ν n x = normalForm ν ell c n t ^ 2 := by
    rw [normalForm_eq_signed ν hν hn ⟨x, hx₀⟩, mul_pow, mul_pow,
      Real.sq_sqrt ht₀.le, wavefunction_sq_eq ν hν]
    have hsign : ((-1 : ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm n, pow_mul]; norm_num
    rw [hsign, one_mul]
  have hW : laguerreWavefunctionSq ν n x ≤ A / t := by
    apply (le_div_iff₀ ht₀).mpr
    rw [mul_comm, htW]
    exact hE.trans (mul_le_mul (hinitial n hn) hExp (Real.exp_nonneg _) hB.le)
  have hsqrt : Real.sqrt ((n : ℝ) * x) ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) ht₀.le
    rw [Real.sq_sqrt (mul_nonneg hn'.le hx₀.le), ht₂]
    linarith
  have hroot : 0 < Real.sqrt ((n : ℝ) * x) := Real.sqrt_pos.mpr (mul_pos hn' hx₀)
  calc
    _ ≤ A / t := hW
    _ ≤ A / Real.sqrt ((n : ℝ) * x) :=
      div_le_div_of_nonneg_left (mul_nonneg hB.le (Real.exp_nonneg _)) hroot hsqrt
    _ = _ := by
      rw [Real.sqrt_mul hn'.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        Real.rpow_neg hx₀.le, Real.rpow_neg hn'.le]
      simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

end InverseWishart
