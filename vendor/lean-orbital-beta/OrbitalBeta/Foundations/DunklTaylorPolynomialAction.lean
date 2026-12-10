module

public import OrbitalBeta.Foundations.DunklHomogeneousTaylor
public import OrbitalBeta.Foundations.DunklPairingSymmetry

/-! Exact polynomial-action spectral equations for the actual homogeneous Dunkl
Taylor terms. These are finite polynomial identities, without an analytic
Bessel or orbital-transform assumption. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace OrbitalBeta.Foundations
variable {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]

/-- Polynomial action in the right argument is adjoint to polynomial
multiplication in the left argument, for the actual constructed action. -/
theorem dunklPairing_dunklAction_right (κ : R) (p q r : MvPolynomial σ R) :
    dunklPairing κ p (dunklAction κ q r) = dunklPairing κ (p*q) r := by
  unfold dunklPairing
  rw [dunklAction_mul_apply]

/-- An arbitrary homogeneous polynomial in the actual Dunkl operators acts
on the nth actual Taylor term by evaluation of its spectral parameter. -/
theorem dunklAction_dunklHomogeneousTaylor (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (p : MvPolynomial σ ℝ) (r n : ℕ)
    (hp : p.IsHomogeneous r) (hrn : r ≤ n) :
    dunklAction κ p (dunklHomogeneousTaylor κ hκ a n) =
      eval a p • dunklHomogeneousTaylor κ hκ a (n-r) := by
  have ha := (dunklAction_homogeneous κ r n p (dunklHomogeneousTaylor κ hκ a n)
    hp (dunklHomogeneousTaylor_isHomogeneous κ hκ a n)).1
  have hb : (eval a p • dunklHomogeneousTaylor κ hκ a (n-r)).IsHomogeneous (n-r) := by
    simpa only [MvPolynomial.smul_eq_C_mul] using
      (dunklHomogeneousTaylor_isHomogeneous κ hκ a (n-r)).C_mul (eval a p)
  let x : homogeneousSubmodule σ ℝ (n-r) :=
    ⟨dunklAction κ p (dunklHomogeneousTaylor κ hκ a n)-
      eval a p • dunklHomogeneousTaylor κ hκ a (n-r), ha.sub hb⟩
  have hz : x = 0 := by
    apply (dunklPairingOnHomogeneous_nondegenerate (σ := σ) κ hκ (n-r)).2
    intro q
    change dunklPairing κ q.val (dunklAction κ p (dunklHomogeneousTaylor κ hκ a n)-
      eval a p • dunklHomogeneousTaylor κ hκ a (n-r)) = 0
    rw [dunklPairing_sub_right, dunklPairing_dunklAction_right, dunklPairing_smul_right]
    have hqp : (q.val*p).IsHomogeneous n := by
      simpa only [Nat.sub_add_cancel hrn] using q.property.mul hp
    rw [dunklPairing_dunklHomogeneousTaylor κ hκ a n (q.val*p) hqp,
      dunklPairing_dunklHomogeneousTaylor κ hκ a (n-r) q.val q.property, map_mul]
    ring
  exact sub_eq_zero.mp (congrArg (fun q : homogeneousSubmodule σ ℝ (n-r) => q.val) hz)

/-- Higher operator degree kills the actual homogeneous Taylor term. -/
theorem dunklAction_dunklHomogeneousTaylor_eq_zero (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (p : MvPolynomial σ ℝ) (r n : ℕ)
    (hp : p.IsHomogeneous r) (hnr : n < r) :
    dunklAction κ p (dunklHomogeneousTaylor κ hκ a n) = 0 :=
  (dunklAction_homogeneous κ r n p (dunklHomogeneousTaylor κ hκ a n)
    hp (dunklHomogeneousTaylor_isHomogeneous κ hκ a n)).2 hnr

/-- One formula covers both operator/input degree orders. -/
theorem dunklAction_dunklHomogeneousTaylor_ite (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (p : MvPolynomial σ ℝ) (r n : ℕ) (hp : p.IsHomogeneous r) :
    dunklAction κ p (dunklHomogeneousTaylor κ hκ a n) =
      if r ≤ n then eval a p • dunklHomogeneousTaylor κ hκ a (n-r) else 0 := by
  by_cases hrn : r ≤ n
  · simp only [hrn, ite_true]
    exact dunklAction_dunklHomogeneousTaylor κ hκ a p r n hp hrn
  · simp only [hrn, ite_false]
    exact dunklAction_dunklHomogeneousTaylor_eq_zero κ hκ a p r n hp (by omega)

end OrbitalBeta.Foundations
