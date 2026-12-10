module

public import HuaPickrell.VandermondeLink
import Mathlib.Tactic

/-! The scalar and Vandermonde Doob transforms in the proof of Theorem 5.1.
The scalar transition-density identity and the raw relation (13) are explicit inputs. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace HuaPickrell

variable {n : ℕ}

/-- The scalar transition-density identity following the generator calculation in §5. -/
@[expose] def ScalarDoobDensity (s : ℂ) (n : ℕ) (primal dual : TransitionDensity) : Prop :=
  ∀ t : Time, 0 < t → ∀ x y : ℝ,
    primal t x y = Real.exp (-dualEigenvalue s n * (t : ℝ)) *
      (dualEigenfunction s n y / dualEigenfunction s n x) * dual t x y

theorem karlinMcGregor_of_scalarDoob {s : ℂ} {primal dual : TransitionDensity}
    (h : ScalarDoobDensity s n primal dual) {t : Time} (ht : 0 < t) (x y : Chamber n) :
    karlinMcGregor primal t x y =
      Real.exp (-(n : ℝ) * dualEigenvalue s n * (t : ℝ)) *
        (dualParticleWeight s y / dualParticleWeight s x) * karlinMcGregor dual t x y := by
  let e := Real.exp (-dualEigenvalue s n * (t : ℝ))
  let r (i : Fin n) := e / dualEigenfunction s n (x.val i)
  let c (j : Fin n) := dualEigenfunction s n (y.val j)
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => dual t (x.val i) (y.val j)
  have heq : (fun i j : Fin n => primal t (x.val i) (y.val j)) =
      Matrix.of (fun i j => c j * (Matrix.of fun i j => r i * A i j) i j) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, h t ht]
    dsimp [A, r, c, e]
    ring
  unfold karlinMcGregor
  rw [heq, Matrix.det_mul_row, Matrix.det_mul_column]
  simp only [r, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold dualParticleWeight
  have hExp : e ^ n = Real.exp (-(n : ℝ) * dualEigenvalue s n * (t : ℝ)) := by
    unfold e
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hExp]
  dsimp [A, c]
  ring

theorem vandermonde_eq_zero_of_not_strict (x : Chamber n) (hx : ¬ Strict x) :
    vandermonde x.val = 0 := by
  by_contra hv
  exact hx (strict_of_vandermonde_ne_zero x hv)

theorem karlinMcGregor_eq_zero_of_not_strict_source
    (p : TransitionDensity) (t : Time) {x y : Chamber n} (hx : ¬ Strict x) :
    karlinMcGregor p t x y = 0 := by
  have hn : ¬ Function.Injective x.val := fun hi => hx (x.property.strictMono_of_injective hi)
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hn
  exact Matrix.det_zero_of_row_eq hne (funext fun k => congrArg (fun a => p t a (y.val k)) hij)

theorem karlinMcGregor_eq_zero_of_not_strict_target
    (p : TransitionDensity) (t : Time) {x y : Chamber n} (hy : ¬ Strict y) :
    karlinMcGregor p t x y = 0 := by
  have hn : ¬ Function.Injective y.val := fun hi => hy (y.property.strictMono_of_injective hi)
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hn
  exact Matrix.det_zero_of_column_eq hne (fun k => congrArg (p t (x.val k)) hij)

private theorem dualSpeedProduct_eq_inv (s : ℂ) (y : Chamber n) :
    (∏ i : Fin n, dualSpeed s (n + 1) (y.val i)) = (dualParticleWeight s y)⁻¹ := by
  rw [← one_div, eq_div_iff (dualParticleWeight_pos s y).ne', mul_comm]
  exact dualParticleWeight_mul_dualSpeed s y

private noncomputable def densityFactor (s : ℂ) (t : Time)
    (x : Chamber (n + 1)) (z : Chamber n) : ℝ :=
  Real.exp (-eigenvalue s (n + 1) * (t : ℝ)) *
    ((n.factorial : ℝ) * dualVandermondeWeight s z / vandermonde x.val)

private theorem densityFactor_nonneg (s : ℂ) (t : Time)
    (x : Chamber (n + 1)) (z : Chamber n) (hx : Strict x) :
    0 ≤ densityFactor s t x z := by
  have hx' := vandermonde_pos_of_strictMono hx
  have hz : 0 ≤ vandermonde z.val := by
    unfold vandermonde
    exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ hi =>
      sub_nonneg.mpr (z.property (Finset.mem_filter.mp hi).2.le)
  have hw := dualParticleWeight_pos s z
  unfold densityFactor dualVandermondeWeight
  positivity

private theorem upper_density_factor (s : ℂ) (p : TransitionDensity) (t : Time)
    (x y : Chamber (n + 1)) (z : Chamber n) :
    hpDensity s p t x y * spectralLinkDensity y z =
      densityFactor s t x z * (karlinMcGregor p t x y * weightedLinkDensity s y z) := by
  classical
  by_cases hy : Strict y
  · by_cases hz : Interlaces y z
    · have hΔ := (vandermonde_pos_of_strictMono hy).ne'
      have hw := (dualParticleWeight_pos s z).ne'
      rw [hpDensity, spectralLinkDensity, ite_eq_left hz, weightedLinkDensity, ite_eq_left hz,
        dualSpeedProduct_eq_inv, densityFactor, dualVandermondeWeight]
      field_simp [hΔ, hw]
    · simp [spectralLinkDensity, weightedLinkDensity, hz]
  · simp [hpDensity, vandermonde_eq_zero_of_not_strict y hy,
      karlinMcGregor_eq_zero_of_not_strict_target p t hy]

private theorem lower_density_factor {s : ℂ} {primal dual : TransitionDensity}
    (h : ScalarDoobDensity s n primal dual) {t : Time} (ht : 0 < t)
    (x : Chamber (n + 1)) (y z : Chamber n) :
    spectralLinkDensity x y * hpDensity s primal t y z =
      densityFactor s t x z * (weightedLinkDensity s x y * karlinMcGregor dual t y z) := by
  classical
  by_cases hy : Strict y
  · by_cases hi : Interlaces x y
    · have hΔ := (vandermonde_pos_of_strictMono hy).ne'
      have hw := (dualParticleWeight_pos s y).ne'
      have hExp : Real.exp (-eigenvalue s (n + 1) * (t : ℝ)) =
          Real.exp (-eigenvalue s n * (t : ℝ)) *
          Real.exp (-(n : ℝ) * dualEigenvalue s n * (t : ℝ)) := by
        rw [← Real.exp_add, eigenvalue_succ]
        congr 1
        ring
      rw [hpDensity, karlinMcGregor_of_scalarDoob h ht, spectralLinkDensity, ite_eq_left hi,
        weightedLinkDensity, ite_eq_left hi, dualSpeedProduct_eq_inv, densityFactor,
        dualVandermondeWeight, hExp]
      field_simp [hΔ, hw]
    · simp [spectralLinkDensity, weightedLinkDensity, hi]
  · simp [hpDensity, vandermonde_eq_zero_of_not_strict y hy,
      karlinMcGregor_eq_zero_of_not_strict_source dual t hy]

/-- On the strict upper chamber, relation (13) gives the transformed density
identity by the two Doob transforms. The lower target may lie on the boundary. -/
theorem hp_intertwining_density_of_weighted {s : ℂ}
    {upper primal dual : TransitionDensity}
    (hRaw : WeightedIntertwining (n := n) s upper dual)
    (hDoob : ScalarDoobDensity s n primal dual)
    {t : Time} (ht : 0 < t) (x : Chamber (n + 1)) (hx : Strict x) (z : Chamber n) :
    (∫⁻ y, ENNReal.ofReal (hpDensity s upper t x y * spectralLinkDensity y z)
        ∂chamberVolume (n + 1)) =
      (∫⁻ y, ENNReal.ofReal (spectralLinkDensity x y * hpDensity s primal t y z)
        ∂chamberVolume n) := by
  by_cases hz : Strict z
  · simp_rw [upper_density_factor, lower_density_factor hDoob ht,
      ENNReal.ofReal_mul (densityFactor_nonneg s t x z hx)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hRaw t ht x hx z hz]
  · have hs (y : Chamber (n + 1)) : spectralLinkDensity y z = 0 := by
      classical
      by_cases hi : Interlaces y z
      · simp [spectralLinkDensity, hi, vandermonde_eq_zero_of_not_strict z hz]
      · simp [spectralLinkDensity, hi]
    simp [hs, hpDensity, vandermonde_eq_zero_of_not_strict z hz]

end HuaPickrell
