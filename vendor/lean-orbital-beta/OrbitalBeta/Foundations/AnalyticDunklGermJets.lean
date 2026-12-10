module

public import OrbitalBeta.Foundations.AnalyticDunklGermAlgebra
public import OrbitalBeta.Foundations.AnalyticGermEvaluation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Polynomial Dunkl actions on actual analytic germs recover their exact
homogeneous jets and, at the origin, the actual contravariant pairing. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem analyticGermCoefficients_action_monomial (κ : ℝ) (d : σ →₀ ℕ) (c : ℂ)
    (g : analyticGermSubmodule (σ := σ)) (n : ℕ) :
    analyticGermCoefficients (analyticDunklGermAction κ (monomial d c) g) n =
      dunklAction (κ : ℂ) (monomial d c) (analyticGermCoefficients g (n+d.degree)) := by
  suffices H : ∀ m : ℕ, ∀ d : σ →₀ ℕ, d.degree = m → ∀ c n g,
      analyticGermCoefficients (analyticDunklGermAction κ (monomial d c) g) n =
        dunklAction (κ : ℂ) (monomial d c) (analyticGermCoefficients g (n+m)) from
    H d.degree d rfl c n g
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hd c n g
    by_cases hd0 : d = 0
    · subst d
      have hm : m = 0 := by simpa using hd.symm
      subst m
      simp only [map_zero, monomial_zero', analyticDunklGermAction_C_apply,
        analyticGermCoefficients_smul, Pi.smul_apply, Nat.add_zero,
        dunklAction_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply]
    · have hex : ∃ i, d i ≠ 0 := by
        by_contra h
        apply hd0
        ext i
        simpa using not_exists.mp h i
      obtain ⟨i,hi⟩ := hex
      let e := d-Finsupp.single i 1
      have he : Finsupp.single i 1+e = d := by
        simpa only [e, add_comm] using Finsupp.sub_add_single_one_cancel hi
      have hdeg : e.degree+1 = m := by
        have ht := congrArg (fun x : σ →₀ ℕ => x.degree) he
        simpa only [map_add, Finsupp.degree_single, hd, Nat.add_comm] using ht
      have ha : analyticDunklGermAction κ (monomial d c) g =
          analyticDunklGerm κ i (analyticDunklGermAction κ (monomial e c) g) := by
        rw [← he, monomial_single_add, pow_one, analyticDunklGermAction_mul_apply,
          analyticDunklGermAction_X_apply]
      have hb : dunklAction (κ : ℂ) (monomial d c)
          (analyticGermCoefficients g (n+m)) =
          dunklPolynomial (κ : ℂ) i (dunklAction (κ : ℂ) (monomial e c)
            (analyticGermCoefficients g (n+m))) := by
        rw [← he, monomial_single_add, pow_one, dunklAction_mul_apply, dunklAction_X]
      rw [ha, analyticGermCoefficients_analyticDunklGerm,
        ih e.degree (by omega) e rfl c (n+1) g, hb]
      have hidx : n+1+e.degree = n+m := by omega
      rw [hidx]

theorem analyticGermCoefficients_action_homogeneous (κ : ℝ) (r : ℕ)
    (p : MvPolynomial σ ℂ) (hp : p.IsHomogeneous r)
    (g : analyticGermSubmodule (σ := σ)) (n : ℕ) :
    analyticGermCoefficients (analyticDunklGermAction κ p g) n =
      dunklAction (κ : ℂ) p (analyticGermCoefficients g (n+r)) := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply]
    exact congrArg (fun q : ℕ → MvPolynomial σ ℂ => q n)
      (map_zero (analyticGermCoefficientsLinear (σ := σ)))
  | add p q hp hq ihp ihq =>
    simp only [map_add, LinearMap.add_apply, analyticGermCoefficients_add, Pi.add_apply,
      ihp, ihq]
  | monomial d c hd =>
    have hd' : d.degree = r := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd
    simpa only [hd'] using analyticGermCoefficients_action_monomial κ d c g n

theorem analyticGermValue_action_homogeneous (κ : ℝ) (r : ℕ)
    (p : MvPolynomial σ ℂ) (hp : p.IsHomogeneous r)
    (g : analyticGermSubmodule (σ := σ)) :
    analyticGermValue (analyticDunklGermAction κ p g) =
      dunklPairing (κ : ℂ) p (analyticGermCoefficients g r) := by
  rw [analyticGermValue_eq_coeff_zero, analyticGermCoefficients_action_homogeneous κ r p hp]
  simp only [Nat.zero_add, dunklPairing]

end OrbitalBeta.Foundations
