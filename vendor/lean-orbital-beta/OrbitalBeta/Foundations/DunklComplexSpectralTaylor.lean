module

public import OrbitalBeta.Foundations.SymmetricDunklComplexCharacterization
public import OrbitalBeta.Foundations.DunklComplexEulerBound
public import OrbitalBeta.Foundations.DunklComplexification
public import OrbitalBeta.Foundations.DunklHomogeneousTaylor

/-! Actual homogeneous Dunkl Taylor polynomials for arbitrary COMPLEX spectra
and nonnegative REAL coupling. Perfect pairing constructs the coefficients
before choice; their joint recurrence gives factorial coefficient bounds.
This algebraic stage asserts no entire complex-spectral kernel. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Existence and uniqueness under ALL matching-degree complex test polynomials. -/
theorem existsUnique_dunklComplexSpectralTaylor
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (n : ℕ) :
    ∃! q : MvPolynomial σ ℂ, q.IsHomogeneous n ∧
      ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n → dunklPairing (κ : ℂ) p q = eval a p := by
  let L : Module.Dual ℂ (homogeneousSubmodule σ ℂ n) :=
    (aeval a).toLinearMap.comp (homogeneousSubmodule σ ℂ n).subtype
  obtain ⟨q,hq,hu⟩ := existsUnique_dunklPairing_complex_homogeneous_representer κ hκ n L
  refine ⟨q.val, ⟨q.property, fun p hp => hq ⟨p,hp⟩⟩, ?_⟩
  intro r hr
  have heq := hu ⟨r,hr.1⟩ (fun p => hr.2 p.val p.property)
  exact congrArg (fun s : homogeneousSubmodule σ ℂ n => s.val) heq

/-- The actual coefficient polynomial, chosen only after unique construction. -/
def dunklComplexSpectralTaylor (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (n : ℕ) :
    MvPolynomial σ ℂ := (existsUnique_dunklComplexSpectralTaylor κ hκ a n).choose

theorem dunklComplexSpectralTaylor_isHomogeneous
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (n : ℕ) :
    (dunklComplexSpectralTaylor κ hκ a n).IsHomogeneous n :=
  (existsUnique_dunklComplexSpectralTaylor κ hκ a n).choose_spec.1.1

theorem dunklPairing_dunklComplexSpectralTaylor
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (n : ℕ)
    (p : MvPolynomial σ ℂ) (hp : p.IsHomogeneous n) :
    dunklPairing (κ : ℂ) p (dunklComplexSpectralTaylor κ hκ a n) = eval a p :=
  (existsUnique_dunklComplexSpectralTaylor κ hκ a n).choose_spec.1.2 p hp

@[simp] theorem dunklComplexSpectralTaylor_zero
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) : dunklComplexSpectralTaylor κ hκ a 0 = 1 := by
  have hd := (dunklComplexSpectralTaylor_isHomogeneous κ hκ a 0).totalDegree_le
  have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  have hc : (dunklComplexSpectralTaylor κ hκ a 0).coeff 0 = 1 := by
    simpa only [dunklPairing_one_left, map_one] using
      dunklPairing_dunklComplexSpectralTaylor κ hκ a 0 1 (isHomogeneous_one σ ℂ)
  simpa only [hc, C_1] using heq

/-- Exact joint coefficient recurrence for arbitrary complex spectral coordinates. -/
theorem dunklPolynomial_dunklComplexSpectralTaylor
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (n : ℕ) (i : σ) :
    dunklPolynomial (κ : ℂ) i (dunklComplexSpectralTaylor κ hκ a (n+1)) =
      a i • dunklComplexSpectralTaylor κ hκ a n := by
  let q := dunklComplexSpectralTaylor κ hκ a (n+1)
  let r := dunklComplexSpectralTaylor κ hκ a n
  have hq := dunklComplexSpectralTaylor_isHomogeneous κ hκ a (n+1)
  have hr := dunklComplexSpectralTaylor_isHomogeneous κ hκ a n
  have hd : (dunklPolynomial (κ : ℂ) i q).IsHomogeneous n :=
    dunklPolynomial_isHomogeneous (κ : ℂ) i n q hq
  have hs : (a i • r).IsHomogeneous n := by
    simpa only [MvPolynomial.smul_eq_C_mul] using hr.C_mul (a i)
  have hz : (⟨dunklPolynomial (κ : ℂ) i q-a i • r, hd.sub hs⟩ :
      homogeneousSubmodule σ ℂ n) = 0 := by
    apply (dunklPairingOnHomogeneous_complex_nondegenerate (σ := σ) κ hκ n).2
    intro p
    change dunklPairing (κ : ℂ) p.val (dunklPolynomial (κ : ℂ) i q-a i • r) = 0
    have hxp : (X i*p.val).IsHomogeneous (n+1) := by
      have h := (isHomogeneous_X ℂ i).mul p.property
      rw [Nat.add_comm 1 n] at h
      exact h
    rw [dunklPairing_sub_right, ← dunklPairing_X_mul_left, dunklPairing_smul_right,
      dunklPairing_dunklComplexSpectralTaylor κ hκ a (n+1) _ hxp,
      dunklPairing_dunklComplexSpectralTaylor κ hκ a n _ p.property,
      map_mul, eval_X, sub_self]
  exact sub_eq_zero.mp (congrArg (fun p : homogeneousSubmodule σ ℂ n => p.val) hz)

/-- The actual homogeneous Euler recurrence for the complex-spectrum coefficients. -/
theorem dunklComplexSpectralTaylor_euler
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (n : ℕ) :
    dunklEulerSum (κ : ℂ) (dunklComplexSpectralTaylor κ hκ a (n+1)) =
      (∑ i : σ, C (a i)*X i)*dunklComplexSpectralTaylor κ hκ a n := by
  unfold dunklEulerSum
  simp_rw [dunklPolynomial_dunklComplexSpectralTaylor, MvPolynomial.smul_eq_C_mul,
    ← mul_assoc, mul_comm (X _) (C _), ← Finset.sum_mul]

/-- Spectral l1 size for arbitrary complex coordinates. -/
def complexSpectralSize (a : σ → ℂ) : ℝ := ∑ i : σ, ‖a i‖

omit [DecidableEq σ] in
theorem complexSpectralSize_nonneg (a : σ → ℂ) : 0 ≤ complexSpectralSize a :=
  Finset.sum_nonneg fun i _ => norm_nonneg (a i)

omit [Fintype σ] in
theorem norm_coeff_X_mul_le (q : MvPolynomial σ ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hq : ∀ d, ‖q.coeff d‖ ≤ B) (i : σ) (d : σ →₀ ℕ) :
    ‖(X i*q).coeff d‖ ≤ B := by
  rw [coeff_X_mul']
  split_ifs
  · exact hq _
  · simpa only [norm_zero] using hB

theorem norm_coeff_complexSpectralLinear_mul_le (a : σ → ℂ) (q : MvPolynomial σ ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hq : ∀ d, ‖q.coeff d‖ ≤ B) (d : σ →₀ ℕ) :
    ‖(((∑ i : σ, C (a i)*X i)*q).coeff d)‖ ≤ complexSpectralSize a*B := by
  rw [Finset.sum_mul, coeff_sum]
  calc
    ‖∑ i : σ, ((C (a i)*X i)*q).coeff d‖ ≤
      ∑ i : σ, ‖((C (a i)*X i)*q).coeff d‖ := norm_sum_le _ _
    _ ≤ ∑ i : σ, ‖a i‖*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc, coeff_C_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_coeff_X_mul_le q B hB hq i d) (norm_nonneg _)
    _ = complexSpectralSize a*B := by rw [← Finset.sum_mul]; rfl

/-- The actual Euler recurrence gives the factorial coefficient majorant. -/
theorem norm_coeff_le_factorial_of_complex_dunklEuler_recurrence
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (q : ℕ → MvPolynomial σ ℂ)
    (hzero : q 0 = 1) (hhom : ∀ n, (q n).IsHomogeneous n)
    (hrec : ∀ n, dunklEulerSum (κ : ℂ) (q (n+1)) = (∑ i : σ, C (a i)*X i)*q n)
    (n : ℕ) : ∀ d, ‖(q n).coeff d‖ ≤ complexSpectralSize a^n/(n.factorial : ℝ) := by
  induction n with
  | zero =>
    intro d
    rw [hzero]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    intro d
    have hB : 0 ≤ complexSpectralSize a^n/(n.factorial : ℝ) :=
      div_nonneg (pow_nonneg (complexSpectralSize_nonneg a) _) (by positivity)
    have hb := norm_coeff_le_div_of_dunklEulerSum_eq κ hκ (n+1) (Nat.succ_pos n)
      (q (n+1)) ((∑ i : σ, C (a i)*X i)*q n) (hhom (n+1)) (hrec n)
      (complexSpectralSize a*(complexSpectralSize a^n/(n.factorial : ℝ)))
      (norm_coeff_complexSpectralLinear_mul_le a (q n) _ hB ih) d
    calc
      ‖(q (n+1)).coeff d‖ ≤
        (complexSpectralSize a*(complexSpectralSize a^n/(n.factorial : ℝ)))/((n+1 : ℕ) : ℝ) := hb
      _ = complexSpectralSize a^(n+1)/((n+1).factorial : ℝ) := by
        simp only [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_eq_mul_inv, mul_inv_rev]
        ring

/-- Coupling-independent factorial bounds on the ACTUAL constructed coefficients. -/
theorem norm_coeff_dunklComplexSpectralTaylor_le
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℂ) (n : ℕ) (d : σ →₀ ℕ) :
    ‖(dunklComplexSpectralTaylor κ hκ a n).coeff d‖ ≤
      complexSpectralSize a^n/(n.factorial : ℝ) :=
  norm_coeff_le_factorial_of_complex_dunklEuler_recurrence κ hκ a
    (dunklComplexSpectralTaylor κ hκ a) (dunklComplexSpectralTaylor_zero κ hκ a)
    (dunklComplexSpectralTaylor_isHomogeneous κ hκ a)
    (dunklComplexSpectralTaylor_euler κ hκ a) n d

/-- On real spectra the new actual coefficients agree with complexification
of the previously constructed real homogeneous Taylor coefficients. -/
theorem dunklComplexSpectralTaylor_of_real
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) : ∀ n,
    dunklComplexSpectralTaylor κ hκ (fun i => (a i : ℂ)) n =
      complexifyPolynomial (dunklHomogeneousTaylor κ hκ a n) := by
  intro n
  induction n with
  | zero => simp [complexifyPolynomial]
  | succ n ih =>
    apply dunklPolynomial_complex_eq_of_derivatives_eq κ hκ
    · intro i
      rw [dunklPolynomial_dunklComplexSpectralTaylor,
        ← complexifyPolynomial_dunklPolynomial, dunklPolynomial_dunklHomogeneousTaylor, ih]
      simp [complexifyPolynomial, MvPolynomial.smul_eq_C_mul]
    · have hdeg : (0 : σ →₀ ℕ).degree ≠ n+1 := by simp
      have hl := (dunklComplexSpectralTaylor_isHomogeneous κ hκ
        (fun i => (a i : ℂ)) (n+1)).coeff_eq_zero hdeg
      have hr : (complexifyPolynomial (dunklHomogeneousTaylor κ hκ a (n+1))).IsHomogeneous (n+1) :=
        (dunklHomogeneousTaylor_isHomogeneous κ hκ a (n+1)).map Complex.ofRealHom
      exact hl.trans (hr.coeff_eq_zero hdeg).symm

end OrbitalBeta.Foundations
