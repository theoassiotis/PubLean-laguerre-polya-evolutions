import ISDE.Finite.MatrixDufresneReduction
import ISDE.Finite.AlternatingTransitionTests
import OV.ReciprocalProducts

/-! Reciprocal eigenvalues in Rider–Valkó, arXiv:1409.1954v1,
Proposition 13. The coordinate reversal preserves descending order
and has absolute Jacobian given by the checked reciprocal row map. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace ISDE

open ISDE.Finite CauchyMoments OV.Orbital

private theorem isOpen_positiveRowOrthant (N : ℕ) :
    IsOpen {x : Fin N → ℝ | ∀ i, 0 < x i} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem reciprocalReverse_image_strictPositive (N : ℕ) :
    reciprocalReverse '' strictPositiveFiniteChamber N = strictPositiveFiniteChamber N := by
  have h (x : Fin N → ℝ) (hx : x ∈ strictPositiveFiniteChamber N) :
      reciprocalReverse x ∈ strictPositiveFiniteChamber N :=
    ⟨reciprocalReverse_strictAnti x hx.1 hx.2, reciprocalReverse_pos x hx.2⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact h y hy
  · intro hx
    exact ⟨reciprocalReverse x, h x hx, reciprocalReverse_involutive x⟩

theorem measurable_reciprocalReverse (N : ℕ) : Measurable (@reciprocalReverse N) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i.rev).inv

private theorem vandermonde_sq_reciprocalReverse {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, 0 < p i) :
    eigenvalueVandermonde (reciprocalReverse p) ^ 2 =
      eigenvalueVandermonde p ^ 2 / (∏ i, (p i) ^ (N - 1)) ^ 2 := by
  have h := congrArg (fun x : ℝ => x ^ 2) (abs_det_vandermonde_reciprocalReverse p hp)
  simpa only [div_pow, sq_abs, Matrix.det_vandermonde, eigenvalueVandermonde] using h

private theorem reciprocal_density_one_factor (η : ℝ) {N : ℕ} (hN : 0 < N)
    {p : ℝ} (hp : 0 < p) :
    ((p ^ 2)⁻¹ * ((p⁻¹) ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / (p⁻¹)))) /
      (p ^ (N - 1)) ^ 2 = p ^ η * Real.exp (-p) := by
  have hN' : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    exact_mod_cast (Nat.cast_sub (R := ℝ) (Nat.one_le_iff_ne_zero.mpr hN.ne'))
  have hpow : (p ^ (N - 1)) ^ 2 = p ^ (2 * ((N : ℝ) - 1)) := by
    rw [← Real.rpow_natCast p (N-1), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le,
      hN']
    congr 1
    push_cast
    ring
  have hpow2 : (p ^ 2)⁻¹ = p ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg hp.le, Real.rpow_two]
  have he : -1 / p⁻¹ = -p := by rw [neg_div, one_div, inv_inv]
  rw [hpow, hpow2, ← Real.rpow_neg_eq_inv_rpow, he]
  calc
    _ = ((p ^ (-2 : ℝ) * p ^ (-(-η - 2 * (N : ℝ)))) /
        p ^ (2 * ((N : ℝ) - 1))) * Real.exp (-p) := by ring
    _ = _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_sub hp]
      congr 2
      ring

private theorem reciprocal_density_weight {N : ℕ} (hN : 0 < N) (η : ℝ)
    (p : Fin N → ℝ) (hp : ∀ i, 0 < p i) :
    (∏ i, ((p i) ^ 2)⁻¹) *
      ((eigenvalueVandermonde (reciprocalReverse p) ^ 2) *
        ∏ i, (reciprocalReverse p i) ^ (-η - 2 * (N : ℝ)) *
          Real.exp (-1 / reciprocalReverse p i)) =
    (∏ i, (p i) ^ η * Real.exp (-(p i))) * eigenvalueVandermonde p ^ 2 := by
  rw [vandermonde_sq_reciprocalReverse p hp,
    reciprocalReverse_prod p (fun x => x ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / x))]
  have hden : (∏ i, p i ^ (N - 1)) ^ 2 = ∏ i, (p i ^ (N - 1)) ^ 2 :=
    (Finset.prod_pow Finset.univ 2 (fun i => p i ^ (N - 1))).symm
  rw [hden]
  calc
    _ = (∏ i, (((p i) ^ 2)⁻¹ *
        (((p i)⁻¹) ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / ((p i)⁻¹)))) /
        ((p i) ^ (N-1)) ^ 2) * eigenvalueVandermonde p ^ 2 := by
      have hb : (∏ i, ((p i) ^ 2)⁻¹ *
          (((p i)⁻¹) ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / ((p i)⁻¹)))) =
          (∏ i, ((p i) ^ 2)⁻¹) *
            (∏ i, ((p i)⁻¹) ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / ((p i)⁻¹))) :=
        Finset.prod_mul_distrib
      rw [Finset.prod_div_distrib, hb]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact reciprocal_density_one_factor η hN (hp i)

private theorem sourceInverseLaguerreRaw_eq_strictPositive (η : ℝ) (N : ℕ) :
    sourceInverseLaguerreRaw η N =
      ((volume : Measure (Fin N → ℝ)).restrict (strictPositiveFiniteChamber N)).withDensity
        (fun x => ENNReal.ofReal ((eigenvalueVandermonde x ^ 2) *
          ∏ i, (x i) ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / x i))) := by
  let A : Set (Fin N → ℝ) := {x | ∀ i, 0 < x i}
  let S : Set (Fin N → ℝ) := {x | StrictAnti x}
  have hA : MeasurableSet A := (isOpen_positiveRowOrthant N).measurableSet
  rw [sourceInverseLaguerreRaw, show strictPositiveFiniteChamber N = A ∩ S from by
    ext x
    change StrictAnti x ∧ (∀ i, 0 < x i) ↔ (∀ i, 0 < x i) ∧ StrictAnti x
    exact and_comm]
  rw [← Measure.restrict_restrict hA, ← withDensity_indicator hA]
  apply withDensity_congr_ae
  apply Eventually.of_forall
  intro x
  change ENNReal.ofReal (eigenvalueVandermonde x ^ 2) * sourceInverseLaguerreBody η x =
    A.indicator _ x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    have hx' : ∀ i, 0 < x i := hx
    simp only [sourceInverseLaguerreBody, ite_eq_left hx', ENNReal.ofReal_mul (sq_nonneg _)]
  · rw [Set.indicator_of_notMem hx]
    have hx' : ¬ ∀ i, 0 < x i := hx
    simp only [sourceInverseLaguerreBody, ite_eq_right hx', mul_zero]

theorem measurable_wishartWeight (η : ℝ) (N : ℕ) :
    Measurable (fun p : Fin N → ℝ =>
      (∏ i, (p i) ^ η * Real.exp (-(p i))) * eigenvalueVandermonde p ^ 2) := by
  refine (Finset.measurable_prod _ fun i _ => ?_).mul ?_
  · exact ((measurable_pi_apply i).pow_const η).mul ((measurable_pi_apply i).neg.exp)
  · unfold eigenvalueVandermonde
    fun_prop

/-- The physical inverse-Laguerre row is the reciprocal pushforward of
the Wishart density in Rider–Valkó Proposition 13. -/
theorem sourceInverseLaguerreRaw_eq_map_wishartWeight {N : ℕ} (hN : 0 < N) (η : ℝ) :
    sourceInverseLaguerreRaw η N =
      (((volume : Measure (Fin N → ℝ)).restrict (strictPositiveFiniteChamber N)).withDensity
        (fun p => ENNReal.ofReal ((∏ i, (p i) ^ η * Real.exp (-(p i))) *
          eigenvalueVandermonde p ^ 2))).map reciprocalReverse := by
  apply Measure.ext_of_lintegral
  intro f hf
  let S := strictPositiveFiniteChamber N
  let ρ (x : Fin N → ℝ) := ENNReal.ofReal ((eigenvalueVandermonde x ^ 2) *
        ∏ i, (x i) ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / x i))
  let w (p : Fin N → ℝ) := ENNReal.ofReal ((∏ i, (p i) ^ η * Real.exp (-(p i))) *
          eigenvalueVandermonde p ^ 2)
  have hρ : Measurable ρ := by
    apply ENNReal.measurable_ofReal.comp
    have hd : Measurable (fun x : Fin N → ℝ => eigenvalueVandermonde x ^ 2) := by
      unfold eigenvalueVandermonde
      fun_prop
    refine hd.mul (Finset.measurable_prod _ fun i _ => ?_)
    exact ((measurable_pi_apply i).pow_const _).mul
      ((measurable_const.div (measurable_pi_apply i)).exp)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_wishartWeight η N)
  have hr := measurable_reciprocalReverse N
  rw [sourceInverseLaguerreRaw_eq_strictPositive η N]
  change (∫⁻ x, f x ∂(volume.restrict S).withDensity ρ) =
    ∫⁻ x, f x ∂((volume.restrict S).withDensity w).map reciprocalReverse
  rw [lintegral_map hf hr, lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  change (∫⁻ x, (ρ * f) x ∂volume.restrict S) =
    ∫⁻ x, (f ∘ reciprocalReverse) x ∂(volume.restrict S).withDensity w
  rw [lintegral_withDensity_eq_lintegral_mul _ hw (hf.comp hr)]
  have hJ := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin N → ℝ))) (isOpen_strictPositiveFiniteChamber N).measurableSet
    (fun p hp => (hasFDerivAt_reciprocalReverse p (fun i => (hp.2 i).ne')).hasFDerivWithinAt)
    (reciprocalReverse_injective N).injOn (fun x => ρ x * f x)
  rw [reciprocalReverse_image_strictPositive N] at hJ
  calc
    _ = _ := hJ
    _ = _ := by
      apply setLIntegral_congr_fun (isOpen_strictPositiveFiniteChamber N).measurableSet
      intro p hp
      change ENNReal.ofReal |(reciprocalReverseDerivative p).det| *
          (ρ (reciprocalReverse p) * f (reciprocalReverse p)) = w p * f (reciprocalReverse p)
      rw [abs_det_reciprocalReverseDerivative, ← mul_assoc]
      have hj : 0 ≤ ∏ i, ((p i) ^ 2)⁻¹ :=
        Finset.prod_nonneg fun i _ => inv_nonneg.mpr (sq_nonneg _)
      change ENNReal.ofReal (∏ i, ((p i) ^ 2)⁻¹) * ρ (reciprocalReverse p) *
          f (reciprocalReverse p) = w p * f (reciprocalReverse p)
      dsimp only [ρ, w]
      rw [← ENNReal.ofReal_mul hj, reciprocal_density_weight hN η p hp.2]

end ISDE
