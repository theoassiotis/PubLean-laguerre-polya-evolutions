module

public import InverseWishart.PositiveProduct
public import InverseWishart.ReciprocalDensity

/-! Equation (4.1) as a checked consequence of the ordinary Laguerre correlation identity. -/

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory Set

namespace InverseWishart

open Draft

/-- Equality of the finite factorial integral and its determinantal integral for a fixed test. -/
def FiniteCorrelationIdentity {r N : ℕ} (μ : Measure (Fin N → ℝ))
    (K : Positive → Positive → ℝ) (φ : (Fin r → Positive) → ℝ) : Prop :=
  Integrable (finiteFactorialTest φ) μ ∧
  Integrable (correlationTest K φ) (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
  (∫ x, finiteFactorialTest φ x ∂μ) =
    ∫ x, correlationTest K φ x ∂(Measure.pi fun _ : Fin r => positiveLebesgue)

/-- The ordinary Laguerre projection-kernel identity, without reciprocal transport. -/
def FiniteLaguerreCorrelation : Prop :=
  ∀ (ν : ℝ), -1 < ν → ∀ (N : ℕ), 0 < N →
    ∀ (r : ℕ) (φ : (Fin (r + 1) → Positive) → ℝ),
      Continuous φ → HasCompactSupport φ →
      Integrable (finiteFactorialTest φ) (laguerreEigenvalueLaw ν N) ∧
      Integrable (correlationTest (laguerreKernel ν N) φ)
        (Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) ∧
      (∫ x, finiteFactorialTest φ x ∂laguerreEigenvalueLaw ν N) =
        ∫ x, correlationTest (laguerreKernel ν N) φ x
          ∂(Measure.pi fun _ : Fin (r + 1) => positiveLebesgue)

private theorem measurableSet_positiveLabels {r N : ℕ} (labels : Fin r ↪ Fin N) :
    MeasurableSet {x : Fin N → ℝ | ∀ i, 0 < x (labels i)} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply (labels i))

theorem measurable_finiteFactorialTest {r N : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : Measurable φ) : Measurable (@finiteFactorialTest r N φ) := by
  unfold finiteFactorialTest
  refine Finset.measurable_sum _ fun labels _ => ?_
  let s := {x : Fin N → ℝ | ∀ i, 0 < x (labels i)}
  have hh : Measurable (fun x : s => φ (fun i => ⟨x.val (labels i), x.property i⟩)) := by
    apply hφ.comp
    exact measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply (labels i)).comp measurable_subtype_coe).subtype_mk
  exact hh.dite measurable_const (measurableSet_positiveLabels labels)

private theorem factorialTest_reciprocal {r N : ℕ} {c : ℝ} (hc : 0 < c)
    (φ : (Fin r → Positive) → ℝ) (x : Fin N → ℝ) :
    finiteFactorialTest φ (reciprocalReverse c x) =
      finiteFactorialTest (φ ∘ reciprocalPositivePi r hc) x := by
  unfold finiteFactorialTest
  let e : (Fin r ↪ Fin N) ≃ (Fin r ↪ Fin N) :=
    Equiv.embeddingCongr (Equiv.refl _) Fin.revPerm
  rw [← e.sum_comp (fun labels => if h : ∀ j, 0 < x (labels j) then
    (φ ∘ reciprocalPositivePi r hc) (fun j => ⟨x (labels j), h j⟩) else 0)]
  apply Finset.sum_congr rfl
  intro labels _
  have he : ∀ j, e labels j = (labels j).rev := fun _ => rfl
  have hp : (∀ j, 0 < reciprocalReverse c x (labels j)) ↔ ∀ j, 0 < x (e labels j) := by
    constructor
    · intro hh j
      exact ((div_pos_iff.mp (hh j)).resolve_right (fun h => hc.not_gt h.1)).2
    · intro hh j
      exact div_pos hc (hh j)
  by_cases hx : ∀ j, 0 < x (e labels j)
  · rw [dite_eq_left (hp.mpr hx), dite_eq_left hx]
    rfl
  · rw [dite_eq_right (fun h => hx (hp.mp h)), dite_eq_right hx]

theorem det_reciprocalKernel {n : ℕ} (c : ℝ) (x : Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of (fun i j => (c / (x i * x j)) * L i j)).det =
      (c ^ n * ∏ i, (x i ^ 2)⁻¹) * L.det := by
  have hfactor :
      Matrix.of (fun i j => (c / (x i * x j)) * L i j) =
        Matrix.diagonal (fun i => c / x i) * L * Matrix.diagonal (fun i => (x i)⁻¹) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [hfactor, Matrix.det_mul, Matrix.det_diagonal]
  calc
    _ = ((∏ i, c / x i) * ∏ i, (x i)⁻¹) * L.det := by ring
    _ = (∏ i, c * (x i ^ 2)⁻¹) * L.det := by
      rw [← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [pow_two]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by simp [Finset.prod_mul_distrib]

theorem scaledKernel_eq_reciprocal (ν : ℝ) {N : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 0 < c) (hce : c = 2 / (N : ℝ)) (x y : Positive) :
    scaledInverseLaguerreKernel ν N x y =
      (c / (x.val * y.val)) *
        laguerreKernel ν N (reciprocalPositive hc x) (reciprocalPositive hc y) := by
  simp only [scaledInverseLaguerreKernel, dite_eq_left hN]
  congr 1
  · rw [hce, div_div, mul_assoc]
  · congr 1 <;> apply Subtype.ext <;> change 2 / ((N : ℝ) * _) = c / _ <;> rw [hce, div_div]

private theorem correlationTest_reciprocal {n : ℕ} (ν : ℝ) {N : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 0 < c) (hce : c = 2 / (N : ℝ)) (φ : (Fin n → Positive) → ℝ)
    (x : Fin n → Positive) :
    correlationTest (scaledInverseLaguerreKernel ν N) φ x =
      (c ^ n * ∏ i, ((x i).val ^ 2)⁻¹) *
        correlationTest (laguerreKernel ν N) (φ ∘ reciprocalPositivePi n hc)
          (reciprocalPositivePi n hc x) := by
  unfold correlationTest
  simp only [scaledKernel_eq_reciprocal ν hN hc hce]
  let L := Matrix.of fun i j : Fin n =>
    laguerreKernel ν N (reciprocalPositive hc (x i)) (reciprocalPositive hc (x j))
  change φ x * (Matrix.of (fun i j => (c / ((x i).val * (x j).val)) * L i j)).det =
    (c ^ n * ∏ i, ((x i).val ^ 2)⁻¹) * ((φ ∘ reciprocalPositivePi n hc)
      (reciprocalPositivePi n hc x) * L.det)
  rw [det_reciprocalKernel c (fun i => (x i).val) L]
  have hInv : reciprocalPositivePi n hc (reciprocalPositivePi n hc x) = x :=
    (reciprocalPositivePi n hc).left_inv x
  rw [Function.comp_apply, hInv]
  ring

/-- Reciprocal transport preserves the identity for any measurable test for which it holds. -/
theorem finiteCorrelationIdentity_reciprocal (ν : ℝ) {N r : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 0 < c) (hce : c = 2 / (N : ℝ)) (φ : (Fin r → Positive) → ℝ)
    (hφ : Measurable φ)
    (hL : FiniteCorrelationIdentity (laguerreEigenvalueLaw ν N) (laguerreKernel ν N)
      (φ ∘ reciprocalPositivePi r hc)) :
    FiniteCorrelationIdentity (scaledFiniteEigenvalueLaw ν N)
      (scaledInverseLaguerreKernel ν N) φ := by
  let T := reciprocalPositivePi r hc
  obtain ⟨ha, hb, he⟩ := hL
  obtain ⟨hCint, hC⟩ := reciprocalPositivePi_changeVariables hc
    (correlationTest (laguerreKernel ν N) (φ ∘ T))
  have hr := correlationTest_reciprocal ν hN hc hce φ
  rw [← funext hr] at hCint hC
  have hmeas := measurable_finiteFactorialTest (N := N) hφ
  have hmap := measurable_reciprocalReverse N c
  have htest := factorialTest_reciprocal hc φ (N := N)
  unfold FiniteCorrelationIdentity
  rw [scaledFiniteEigenvalueLaw_eq_map ν hN, ← hce]
  refine ⟨?_, hCint.mp hb, ?_⟩
  · apply (integrable_map_measure hmeas.aestronglyMeasurable hmap.aemeasurable).mpr
    exact ha.congr (Filter.Eventually.of_forall fun x => (htest x).symm)
  · rw [integral_map hmap.aemeasurable hmeas.aestronglyMeasurable]
    simpa only [htest] using he.trans hC

/-- The reciprocal and scaling part of equation (4.1). -/
theorem finiteInverseLaguerreCorrelation_of_laguerre (hL : FiniteLaguerreCorrelation) :
    FiniteInverseLaguerreCorrelation := by
  intro ν hν N hN r φ hφ hs
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < 2 / (N : ℝ) := div_pos (by norm_num) hn
  let T := reciprocalPositivePi (r + 1) hc
  exact finiteCorrelationIdentity_reciprocal ν hN hc rfl φ hφ.measurable
    (hL ν hν N hN r (φ ∘ T) (hφ.comp T.continuous) (hs.comp_homeomorph T))

end InverseWishart
