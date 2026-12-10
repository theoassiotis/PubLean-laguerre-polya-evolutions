module

public import OrbitalBeta.Foundations.DunklTaylorCovariance
public import OrbitalBeta.Foundations.DunklTaylorPolynomialAction
public import OrbitalBeta.Foundations.SymmetricDunklTaylorSum
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! The actual permutation-averaged homogeneous Dunkl Taylor coefficients,
their symmetric-test pairing characterization and uniqueness. These are
formal polynomial results, not analytic Bessel uniqueness or an orbital
transform identification. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma card_perm_ne_zero_real : (Fintype.card (Equiv.Perm σ) : ℝ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

/-- The normalized actual permutation average on real polynomials. -/
def symmetricPolynomialAverage (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  (Fintype.card (Equiv.Perm σ) : ℝ)⁻¹ • ∑ e : Equiv.Perm σ, rename e p

theorem symmetricPolynomialAverage_isSymmetric (p : MvPolynomial σ ℝ) :
    (symmetricPolynomialAverage p).IsSymmetric := by
  intro r
  simp only [symmetricPolynomialAverage, map_smul, map_sum, rename_rename]
  congr 1
  simpa only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul] using
    Equiv.sum_comp (Equiv.mulLeft r) (fun e : Equiv.Perm σ => rename e p)

theorem symmetricPolynomialAverage_isHomogeneous (p : MvPolynomial σ ℝ)
    (n : ℕ) (hp : p.IsHomogeneous n) :
    (symmetricPolynomialAverage p).IsHomogeneous n := by
  have hs : (∑ e : Equiv.Perm σ, rename e p).IsHomogeneous n := by
    apply IsHomogeneous.sum
    intro e _
    exact hp.rename_isHomogeneous
  simpa only [symmetricPolynomialAverage, MvPolynomial.smul_eq_C_mul] using
    hs.C_mul (Fintype.card (Equiv.Perm σ) : ℝ)⁻¹

/-- Averaging a test polynomial does not change its pairing against a
symmetric right argument. -/
theorem dunklPairing_symmetricPolynomialAverage_left (κ : ℝ)
    (p f : MvPolynomial σ ℝ) (hf : f.IsSymmetric) :
    dunklPairing κ (symmetricPolynomialAverage p) f = dunklPairing κ p f := by
  have he (e : Equiv.Perm σ) : dunklPairing κ (rename e p) f = dunklPairing κ p f := by
    simpa only [hf e] using dunklPairing_rename κ e p f
  rw [symmetricPolynomialAverage, dunklPairing_smul_left, dunklPairing_sum_left]
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ card_perm_ne_zero_real, one_mul]

omit [Fintype σ] [DecidableEq σ] in
theorem eval_comp_perm_eq_of_isSymmetric (a : σ → ℝ) (p : MvPolynomial σ ℝ)
    (hp : p.IsSymmetric) (e : Equiv.Perm σ) : eval (a ∘ e) p = eval a p := by
  rw [← eval_rename e a p, hp e]

/-- The actual homogeneous spectral permutation average. -/
def symmetricDunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ)
    (n : ℕ) : MvPolynomial σ ℝ :=
  (Fintype.card (Equiv.Perm σ) : ℝ)⁻¹ •
    ∑ e : Equiv.Perm σ, dunklHomogeneousTaylor κ hκ (a ∘ e) n

theorem symmetricDunklHomogeneousTaylor_eq_average (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) :
    symmetricDunklHomogeneousTaylor κ hκ a n =
      symmetricPolynomialAverage (dunklHomogeneousTaylor κ hκ a n) := by
  unfold symmetricDunklHomogeneousTaylor symmetricPolynomialAverage
  congr 1
  simp_rw [dunklHomogeneousTaylor_rename]
  let E : Equiv.Perm (Equiv.Perm σ) :=
    ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩
  exact (Equiv.sum_comp E (fun e => dunklHomogeneousTaylor κ hκ (a ∘ e) n)).symm

theorem symmetricDunklHomogeneousTaylor_isHomogeneous (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) : (symmetricDunklHomogeneousTaylor κ hκ a n).IsHomogeneous n := by
  rw [symmetricDunklHomogeneousTaylor_eq_average]
  exact symmetricPolynomialAverage_isHomogeneous _ n (dunklHomogeneousTaylor_isHomogeneous κ hκ a n)

theorem symmetricDunklHomogeneousTaylor_isSymmetric (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) : (symmetricDunklHomogeneousTaylor κ hκ a n).IsSymmetric := by
  rw [symmetricDunklHomogeneousTaylor_eq_average]
  exact symmetricPolynomialAverage_isSymmetric _

@[simp] theorem symmetricDunklHomogeneousTaylor_zero (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) : symmetricDunklHomogeneousTaylor κ hκ a 0 = 1 := by
  unfold symmetricDunklHomogeneousTaylor
  simp only [dunklHomogeneousTaylor_zero, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ card_perm_ne_zero_real, one_smul]

/-- The actual averaged coefficient represents evaluation on every
matching-degree symmetric test polynomial. -/
theorem dunklPairing_symmetricDunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (p : MvPolynomial σ ℝ)
    (hp : p.IsHomogeneous n) (hps : p.IsSymmetric) :
    dunklPairing κ p (symmetricDunklHomogeneousTaylor κ hκ a n) = eval a p := by
  rw [symmetricDunklHomogeneousTaylor, dunklPairing_smul_right, dunklPairing_sum_right]
  have he (e : Equiv.Perm σ) :
      dunklPairing κ p (dunklHomogeneousTaylor κ hκ (a ∘ e) n) = eval a p := by
    rw [dunklPairing_dunklHomogeneousTaylor κ hκ (a ∘ e) n p hp]
    exact eval_comp_perm_eq_of_isSymmetric a p hps e
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ card_perm_ne_zero_real, one_mul]

/-- Formal coefficient uniqueness from the SAME symmetric-test pairing
conditions: averaging arbitrary homogeneous tests and homogeneous pairing
nondegeneracy leave no additional uniqueness premise. -/
theorem symmetricDunklHomogeneousTaylor_unique (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (f : MvPolynomial σ ℝ)
    (hf : f.IsHomogeneous n) (hfs : f.IsSymmetric)
    (hpair : ∀ p : MvPolynomial σ ℝ, p.IsHomogeneous n → p.IsSymmetric →
      dunklPairing κ p f = eval a p) :
    f = symmetricDunklHomogeneousTaylor κ hκ a n := by
  let b := symmetricDunklHomogeneousTaylor κ hκ a n
  have hb : b.IsHomogeneous n := symmetricDunklHomogeneousTaylor_isHomogeneous κ hκ a n
  have hbs : b.IsSymmetric := symmetricDunklHomogeneousTaylor_isSymmetric κ hκ a n
  have hz : (⟨f-b, hf.sub hb⟩ : homogeneousSubmodule σ ℝ n) = 0 := by
    apply (dunklPairingOnHomogeneous_nondegenerate (σ := σ) κ hκ n).2
    intro p
    change dunklPairing κ p.val (f-b) = 0
    rw [← dunklPairing_symmetricPolynomialAverage_left κ p.val (f-b) (hfs.sub hbs),
      dunklPairing_sub_right]
    have hph := symmetricPolynomialAverage_isHomogeneous p.val n p.property
    have hps := symmetricPolynomialAverage_isSymmetric p.val
    rw [hpair _ hph hps, dunklPairing_symmetricDunklHomogeneousTaylor κ hκ a n _ hph hps, sub_self]
  exact sub_eq_zero.mp (congrArg (fun q : homogeneousSubmodule σ ℝ n => q.val) hz)

theorem existsUnique_symmetricDunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) :
    ∃! f : MvPolynomial σ ℝ, f.IsHomogeneous n ∧ f.IsSymmetric ∧
      ∀ p : MvPolynomial σ ℝ, p.IsHomogeneous n → p.IsSymmetric →
        dunklPairing κ p f = eval a p := by
  refine ⟨symmetricDunklHomogeneousTaylor κ hκ a n,
    ⟨symmetricDunklHomogeneousTaylor_isHomogeneous κ hκ a n,
      symmetricDunklHomogeneousTaylor_isSymmetric κ hκ a n,
      dunklPairing_symmetricDunklHomogeneousTaylor κ hκ a n⟩, ?_⟩
  intro f hf
  exact symmetricDunklHomogeneousTaylor_unique κ hκ a n f hf.1 hf.2.1 hf.2.2

/-- Every matching homogeneous symmetric polynomial in the actual Dunkl
operators has the prescribed spectral recurrence on the averaged terms. -/
theorem dunklAction_symmetricDunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (p : MvPolynomial σ ℝ) (r n : ℕ)
    (hp : p.IsHomogeneous r) (hps : p.IsSymmetric) (hrn : r ≤ n) :
    dunklAction κ p (symmetricDunklHomogeneousTaylor κ hκ a n) =
      eval a p • symmetricDunklHomogeneousTaylor κ hκ a (n-r) := by
  unfold symmetricDunklHomogeneousTaylor
  rw [map_smul, map_sum]
  have he (e : Equiv.Perm σ) :
      dunklAction κ p (dunklHomogeneousTaylor κ hκ (a ∘ e) n) =
        eval a p • dunklHomogeneousTaylor κ hκ (a ∘ e) (n-r) := by
    rw [dunklAction_dunklHomogeneousTaylor κ hκ (a ∘ e) p r n hp hrn,
      eval_comp_perm_eq_of_isSymmetric a p hps e]
  simp_rw [he]
  rw [← Finset.smul_sum, smul_comm]

theorem dunklAction_symmetricDunklHomogeneousTaylor_eq_zero (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (p : MvPolynomial σ ℝ) (r n : ℕ)
    (hp : p.IsHomogeneous r) (hnr : n < r) :
    dunklAction κ p (symmetricDunklHomogeneousTaylor κ hκ a n) = 0 :=
  (dunklAction_homogeneous κ r n p _ hp
    (symmetricDunklHomogeneousTaylor_isHomogeneous κ hκ a n)).2 hnr

/-- Evaluation of the actual real polynomial average is the same
normalized average of the actual complex homogeneous Taylor terms. -/
theorem aeval_symmetricDunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (z : σ → ℂ) :
    aeval z (symmetricDunklHomogeneousTaylor κ hκ a n) =
      (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ *
        ∑ e : Equiv.Perm σ, dunklHomogeneousTaylorEval κ hκ (a ∘ e) n z := by
  rw [symmetricDunklHomogeneousTaylor, MvPolynomial.smul_eq_C_mul,
    map_mul, aeval_C, map_sum]
  simp only [map_inv₀, map_natCast]
  rfl

/-- The actual symmetric entire candidate is the convergent sum of
these characterized homogeneous coefficients. Finite averaging commutes
with the series by the supplied actual Taylor summability. -/
theorem hasSum_aeval_symmetricDunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) :
    HasSum (fun n => aeval z (symmetricDunklHomogeneousTaylor κ hκ a n))
      (symmetricDunklTaylorSum κ hκ a z) := by
  have h := (hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm σ)))
    (fun (e : Equiv.Perm σ) _ =>
      (summable_dunklHomogeneousTaylorEval κ hκ (a ∘ e) z).hasSum)).mul_left
      (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹
  change HasSum (fun n => (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹ *
      ∑ e : Equiv.Perm σ, dunklHomogeneousTaylorEval κ hκ (a ∘ e) n z)
    (symmetricDunklTaylorSum κ hκ a z) at h
  convert h using 1
  funext n
  exact aeval_symmetricDunklHomogeneousTaylor κ hκ a n z

theorem tsum_aeval_symmetricDunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) :
    (∑' n, aeval z (symmetricDunklHomogeneousTaylor κ hκ a n)) =
      symmetricDunklTaylorSum κ hκ a z :=
  (hasSum_aeval_symmetricDunklHomogeneousTaylor κ hκ a z).tsum_eq

end OrbitalBeta.Foundations
