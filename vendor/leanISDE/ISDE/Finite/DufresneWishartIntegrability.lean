import ISDE.Finite.DufresneReciprocalGenerator
import InterlacingDiffusions.Analysis.OrderedChamberIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Integral.Pi

/-! Gamma tails control the Wishart density and its inverse-gap factors.
The squared Vandermonde cancels the apparent singularities at collision
hyperplanes in the reciprocal eigenvalue generator. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators ContDiff

namespace ISDE.Finite

open CauchyMoments LaguerreGeneral.Internal

variable {N : ℕ}

theorem positiveOrthantVolume_eq_pi (N : ℕ) :
    (volume : Measure (Fin N → ℝ)).restrict {p | ∀ i, 0 < p i} =
      Measure.pi (fun _ : Fin N => volume.restrict (Ioi (0 : ℝ))) := by
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  congr 1
  ext p
  simp

/-- Multiplication by a multivariate polynomial preserves integrability
of the unnormalized product Gamma density. -/
theorem integrableOn_gammaWeight_mul_eval (η : ℝ) (hη : -1 < η)
    (q : MvPolynomial (Fin N) ℝ) :
    IntegrableOn (fun p : Fin N → ℝ =>
      (∏ i, (p i) ^ η * Real.exp (-(p i))) * MvPolynomial.eval p q)
      {p | ∀ i, 0 < p i} := by
  classical
  rw [IntegrableOn, positiveOrthantVolume_eq_pi]
  induction q using MvPolynomial.induction_on' with
  | monomial s c =>
    have h1 (i : Fin N) : IntegrableOn
        (fun x : ℝ => (x ^ η * Real.exp (-x)) * x ^ s i) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_rpow
        (p := 1) (s := η + (s i : ℝ)) (hη.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))) one_pos
      apply h.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      simp only [Real.rpow_one, Real.rpow_add hx', Real.rpow_natCast]
      ring
    have h := (Integrable.fintype_prod
      (μ := fun _ : Fin N => volume.restrict (Ioi (0 : ℝ))) h1).const_mul c
    apply h.congr
    filter_upwards with p
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Finset.prod_mul_distrib]
    ring
  | add q r hq hr =>
    apply (hq.add hr).congr
    filter_upwards with p
    simp [MvPolynomial.eval_add, mul_add]

private noncomputable def wishartVandermondePolynomial (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

private theorem eval_wishartVandermondePolynomial (p : Fin N → ℝ) :
    MvPolynomial.eval p (wishartVandermondePolynomial N) = eigenvalueVandermonde p := by
  simp only [wishartVandermondePolynomial, map_prod, map_sub, MvPolynomial.eval_X, eigenvalueVandermonde]

theorem integrableOn_dufresneWishartWeight (η : ℝ) (hη : -1 < η) :
    IntegrableOn (dufresneWishartWeight (N := N) η) {p | ∀ i, 0 < p i} := by
  apply (integrableOn_gammaWeight_mul_eval η hη (wishartVandermondePolynomial N ^ 2)).congr
  filter_upwards with p
  simp only [dufresneWishartWeight, MvPolynomial.eval_pow, eval_wishartVandermondePolynomial]

private theorem exists_polynomial_vandermonde_div_gap (i j : Fin N) (hij : i ≠ j) :
    ∃ q : MvPolynomial (Fin N) ℝ,
      ∀ p : Fin N → ℝ, (p i - p j) * MvPolynomial.eval p q = eigenvalueVandermonde p := by
  have hLt (a b : Fin N) (hab : a < b) :
      ∃ q : MvPolynomial (Fin N) ℝ,
        ∀ p : Fin N → ℝ, (p b - p a) * MvPolynomial.eval p q = eigenvalueVandermonde p := by
    classical
    refine ⟨(∏ c ∈ Finset.univ.erase a, ∏ d ∈ Finset.Ioi c,
        (MvPolynomial.X d - MvPolynomial.X c)) *
        (∏ d ∈ (Finset.Ioi a).erase b, (MvPolynomial.X d - MvPolynomial.X a)), ?_⟩
    intro p
    simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_X, eigenvalueVandermonde]
    rw [mul_left_comm, Finset.mul_prod_erase (Finset.Ioi a) (fun d => p d - p a) (Finset.mem_Ioi.mpr hab)]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ a)
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨q,hq⟩ := hLt i j h
    refine ⟨-q, fun p => ?_⟩
    rw [map_neg, ← hq p]
    ring
  · exact hLt j i h

theorem ae_injective_positiveOrthantVolume (N : ℕ) :
    ∀ᵐ p : Fin N → ℝ ∂volume.restrict {p | ∀ i, 0 < p i}, Function.Injective p := by
  rw [positiveOrthantVolume_eq_pi]
  exact InterlacingDiffusions.ae_injective_tuple (volume.restrict (Ioi 0)) N

theorem integrableOn_dufresneWishartWeight_div_gap (η : ℝ) (hη : -1 < η) {i j : Fin N}
    (hij : i ≠ j) :
    IntegrableOn (fun p : Fin N → ℝ => dufresneWishartWeight η p / (p i - p j))
      {p | ∀ i, 0 < p i} := by
  obtain ⟨q,hq⟩ := exists_polynomial_vandermonde_div_gap i j hij
  apply (integrableOn_gammaWeight_mul_eval η hη (q * wishartVandermondePolynomial N)).congr
  filter_upwards [ae_injective_positiveOrthantVolume N] with p hp
  have hd : p i - p j ≠ 0 := sub_ne_zero.mpr fun he => hij (hp he)
  rw [map_mul, eval_wishartVandermondePolynomial, dufresneWishartWeight,
    pow_two, ← hq p]
  field_simp

theorem measurable_reciprocalRow (N : ℕ) : Measurable (@reciprocalRow N) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).inv

theorem isOpen_positiveOrthant (N : ℕ) : IsOpen {p : Fin N → ℝ | ∀ i, 0 < p i} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem integrableOn_vectorPartial_dufresneWishartFlux {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (hK : HasCompactSupport u) (η : ℝ) (hη : -1 < η)
    (i : Fin N) :
    IntegrableOn (vectorPartial (dufresneWishartFlux η u i) i)
      {p : Fin N → ℝ | ∀ j, 0 < p j} := by
  let S : Set (Fin N → ℝ) := {p | ∀ j, 0 < p j}
  let v := volume.restrict S
  let W := dufresneWishartWeight (N := N) η
  let G (x : Fin N → ℝ) :=
    (x i)^2 / 2 * vectorSecondPartial u i i x +
      (1 / 2 - (η / 2) * x i) * vectorPartial u i x
  let H (p : Fin N → ℝ) := ∑ j ∈ univ.erase i, W p / (p i - p j)
  have hK1 : HasCompactSupport (vectorPartial u i) := hK.fderiv_apply ℝ (Pi.single i 1)
  have hK2 : HasCompactSupport (vectorSecondPartial u i i) := by
    have h : ∀ x, vectorSecondPartial u i i x = vectorPartial (vectorPartial u i) i x :=
      vectorSecondPartial_eq_iterated N u hu i i
    rw [show vectorSecondPartial u i i = vectorPartial (vectorPartial u i) i from funext h]
    exact hK1.fderiv_apply ℝ (Pi.single i 1)
  have hc1 := vectorPartial_continuous u hu i
  have hc2 := vectorSecondPartial_continuous u hu i i
  have hGc : Continuous G := by
    unfold G
    fun_prop
  have hGK : HasCompactSupport G := hK2.mul_left.add hK1.mul_left
  obtain ⟨M, hM⟩ := hGK.exists_bound_of_continuous hGc
  obtain ⟨L, hL⟩ := hK1.exists_bound_of_continuous hc1
  have hR := measurable_reciprocalRow N
  have hW : Integrable W v := integrableOn_dufresneWishartWeight η hη
  have hWG : Integrable (fun p => W p * G (reciprocalRow p)) v :=
    hW.mul_bdd (hGc.measurable.comp hR).aestronglyMeasurable
      (Eventually.of_forall fun p => hM (reciprocalRow p))
  have hH : Integrable H v :=
    integrable_finsetSum _ fun j hj =>
      integrableOn_dufresneWishartWeight_div_gap η hη (mem_erase.mp hj).1.symm
  have hHU : Integrable (fun p => H p * vectorPartial u i (reciprocalRow p)) v :=
    hH.mul_bdd (hc1.measurable.comp hR).aestronglyMeasurable
      (Eventually.of_forall fun p => hL (reciprocalRow p))
  apply (hWG.sub hHU).congr
  filter_upwards [ae_restrict_mem (isOpen_positiveOrthant N).measurableSet,
    ae_injective_positiveOrthantVolume N] with p hp hDistinct
  exact (vectorPartial_dufresneWishartFlux hu η p hp hDistinct i).symm

end ISDE.Finite
