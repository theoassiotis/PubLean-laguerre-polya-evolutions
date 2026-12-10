module

public import HuaPickrell.Definitions
public import InterlacingDiffusions.Analysis.OrderedChamberIntegral
public import InterlacingDiffusions.Analysis.IidVandermonde
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Alternating test extensions and the determinant integral identity used in
killed Karlin–McGregor. No positivity or stochastic identification of a scalar
transition density is asserted here. Coordinate changes reuse the pinned
InterlacingDiffusions ordered-chamber library. -/

@[expose] public section
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace HuaPickrell.KilledDeterminant

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def permSign (σ : Equiv.Perm (Fin n)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

lemma permSign_mul (σ τ : Equiv.Perm (Fin n)) : permSign (σ * τ) = permSign σ * permSign τ := by
  simp [permSign, Equiv.Perm.sign_mul]

lemma permSign_sq (σ : Equiv.Perm (Fin n)) : permSign σ * permSign σ = 1 := by
  unfold permSign
  norm_cast
  simp

@[simp] lemma permSign_one : permSign (1 : Equiv.Perm (Fin n)) = 1 := by simp [permSign]
@[simp] lemma permSign_inv (σ : Equiv.Perm (Fin n)) : permSign σ⁻¹ = permSign σ := by
  simp [permSign]

lemma abs_permSign (σ : Equiv.Perm (Fin n)) : |permSign σ| = 1 := by
  unfold permSign
  exact_mod_cast Equiv.Perm.sign_abs σ

/-- Alternating extension of a test supported on strict ascending rows. -/
noncomputable def alternatingExtension (g : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), permSign σ * g (z ∘ σ)

lemma continuous_alternatingExtension {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (alternatingExtension g) := by
  classical
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  exact hg.comp (continuous_pi fun i => continuous_apply (σ i))

lemma abs_alternatingExtension_le {g : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ z, |g z| ≤ B) (z : Fin n → ℝ) :
    |alternatingExtension g z| ≤ (n.factorial : ℝ) * B := by
  classical
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), |permSign σ * g (z ∘ σ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B := by
      apply Finset.sum_le_sum
      intro σ _
      simpa only [abs_mul, abs_permSign, one_mul] using hB (z ∘ σ)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- Alternation under every coordinate permutation, with the exact sign. -/
lemma alternatingExtension_coordinatePerm (g : (Fin n → ℝ) → ℝ)
    (τ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    alternatingExtension g (z ∘ τ) = permSign τ * alternatingExtension g z := by
  classical
  calc
    _ = permSign τ * ∑ σ : Equiv.Perm (Fin n), permSign (τ * σ) * g (z ∘ ⇑(τ * σ : Equiv.Perm (Fin n))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [permSign_mul]
      have hcomp : (z ∘ τ) ∘ σ = z ∘ ⇑(τ * σ : Equiv.Perm (Fin n)) := rfl
      rw [hcomp]
      simp only [← mul_assoc, permSign_sq, one_mul]
    _ = _ := by
      congr 1
      simpa only [alternatingExtension, Equiv.coe_mulLeft] using
        Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => permSign σ * g (z ∘ σ))

/-- The transposition form used at a two-coordinate first contact. -/
lemma alternatingExtension_swap (g : (Fin n → ℝ) → ℝ) {i j : Fin n} (hij : i ≠ j)
    (z : Fin n → ℝ) : alternatingExtension g (z ∘ Equiv.swap i j) = - alternatingExtension g z := by
  rw [alternatingExtension_coordinatePerm]
  simp [permSign, Equiv.Perm.sign_swap hij]

lemma alternatingExtension_eq_on_strict {g : (Fin n → ℝ) → ℝ}
    (hsupport : ∀ z, ¬ StrictMono z → g z = 0) {z : Fin n → ℝ} (hz : StrictMono z) :
    alternatingExtension g z = g z := by
  classical
  rw [alternatingExtension, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    have hbad : ¬ StrictMono (z ∘ σ) := by
      intro hp
      have hmono : Monotone σ := fun i j hij => hz.le_iff_le.mp (hp.monotone hij)
      exact hσ ((Equiv.Perm.monotone_iff σ).mp hmono)
    rw [hsupport _ hbad, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Tied rows vanish, even though the real division convention at a collision
plays no role in this algebraic extension. -/
lemma alternatingExtension_eq_zero_of_not_injective {g : (Fin n → ℝ) → ℝ}
    (hsupport : ∀ z, ¬ StrictMono z → g z = 0) {z : Fin n → ℝ} (hz : ¬ Function.Injective z) :
    alternatingExtension g z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro σ _
  rw [hsupport, mul_zero]
  intro hstrict
  exact hz (InterlacingDiffusions.injective_of_mem_permutedStrictChamber hstrict)

lemma alternatingExtension_eq_zero_of_tie {g : (Fin n → ℝ) → ℝ}
    (hsupport : ∀ z, ¬ StrictMono z → g z = 0) {z : Fin n → ℝ}
    {i j : Fin n} (hij : i ≠ j) (hz : z i = z j) : alternatingExtension g z = 0 :=
  alternatingExtension_eq_zero_of_not_injective hsupport (fun h => hij (h hz))

noncomputable def productDensity (p : Fin n → ℝ → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, p i (z i)

noncomputable def determinantDensity (p : Fin n → ℝ → ℝ) (z : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j : Fin n => p i (z j))).det

lemma determinantDensity_expansion (p : Fin n → ℝ → ℝ) (z : Fin n → ℝ) :
    determinantDensity p z = ∑ σ : Equiv.Perm (Fin n), permSign σ *
      ∏ i : Fin n, p (σ i) (z i) := by
  rw [determinantDensity, Matrix.det_apply']
  rfl

variable (μ : Measure ℝ) [SigmaFinite μ]

lemma integrable_productDensity (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) μ) :
    Integrable (productDensity p) (Measure.pi fun _ : Fin n => μ) :=
  Integrable.fintype_prod hp

/-- Column-factor integrability is checked against the actual product measure. -/
lemma integrable_determinantDensity (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) μ) :
    Integrable (determinantDensity p) (Measure.pi fun _ : Fin n => μ) := by
  have h := InterlacingDiffusions.integrable_det_rows_pi (fun _ : Fin n => μ)
    (fun _ j t => p j t) (fun _ j => hp j)
  have heq : (fun z : Fin n → ℝ => (Matrix.of (fun i j : Fin n => p j (z i))).det) =
      determinantDensity p := by
    funext z
    rw [← Matrix.det_transpose]
    rfl
  exact heq ▸ h

lemma integrable_test_product {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : ∀ z, |g z| ≤ B) (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) μ) :
    Integrable (fun z => g z * productDensity p z) (Measure.pi fun _ : Fin n => μ) :=
  (integrable_productDensity μ p hp).bdd_mul hg.aestronglyMeasurable
    (Eventually.of_forall fun z => hB z)

lemma integrable_alternatingExtension_product {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : ∀ z, |g z| ≤ B) (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) μ) :
    Integrable (fun z => alternatingExtension g z * productDensity p z)
      (Measure.pi fun _ : Fin n => μ) :=
  integrable_test_product μ (continuous_alternatingExtension hg)
    (abs_alternatingExtension_le hB) p hp

lemma integrable_test_determinant {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : ∀ z, |g z| ≤ B) (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) μ) :
    Integrable (fun z => g z * determinantDensity p z) (Measure.pi fun _ : Fin n => μ) :=
  (integrable_determinantDensity μ p hp).bdd_mul hg.aestronglyMeasurable
    (Eventually.of_forall fun z => hB z)

/-- The actual permutation change of variables. Unlike an ordered determinant
convolution, this needs no diffuse-measure assumption or scalar semigroup law. -/
lemma integral_permuted_test_product (g : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∫ z : Fin n → ℝ, g (z ∘ σ) * productDensity p z ∂Measure.pi fun _ : Fin n => μ) =
      ∫ z : Fin n → ℝ, g z * productDensity (fun i => p (σ i)) z
        ∂Measure.pi fun _ : Fin n => μ := by
  have hchange := (InterlacingDiffusions.measurePreserving_coordinatePerm μ σ).integral_comp'
    (fun z : Fin n → ℝ => g z * productDensity (fun i => p (σ i)) z)
  convert hchange using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change g (z ∘ σ) * (∏ i : Fin n, p i (z i)) =
    g (z ∘ σ) * (∏ i : Fin n, p (σ i) (z (σ i)))
  rw [Equiv.prod_comp (σ : Fin n ≃ Fin n) (fun i => p i (z i))]

/-- Full-space determinant identity, with absolute integrability checked by the
bounded-test and scalar-factor lemmas above. The scalar factors may be signed. -/
theorem integral_alternatingExtension_product_eq_determinant
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B)
    (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) μ) :
    (∫ z : Fin n → ℝ, alternatingExtension g z * productDensity p z
      ∂Measure.pi fun _ : Fin n => μ) =
    ∫ z : Fin n → ℝ, g z * determinantDensity p z ∂Measure.pi fun _ : Fin n => μ := by
  classical
  have hperm (σ : Equiv.Perm (Fin n)) : Integrable
      (fun z : Fin n → ℝ => g (z ∘ σ) * productDensity p z) (Measure.pi fun _ : Fin n => μ) :=
    integrable_test_product μ (hg.comp (continuous_pi fun i => continuous_apply (σ i)))
      (fun z => hB (z ∘ σ)) p hp
  have hperm' (σ : Equiv.Perm (Fin n)) : Integrable
      (fun z : Fin n → ℝ => g z * productDensity (fun i => p (σ i)) z)
      (Measure.pi fun _ : Fin n => μ) :=
    integrable_test_product μ hg hB _ (fun i => hp (σ i))
  have hexp (z : Fin n → ℝ) : alternatingExtension g z * productDensity p z =
      ∑ σ : Equiv.Perm (Fin n), permSign σ * (g (z ∘ σ) * productDensity p z) := by
    simp only [alternatingExtension, Finset.sum_mul, mul_assoc]
  have hdetexp (z : Fin n → ℝ) : g z * determinantDensity p z =
      ∑ σ : Equiv.Perm (Fin n), permSign σ * (g z * productDensity (fun i => p (σ i)) z) := by
    rw [determinantDensity_expansion, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    unfold productDensity
    ring
  simp_rw [hexp, hdetexp]
  rw [integral_finsetSum _ (fun σ _ => (hperm σ).const_mul _),
    integral_finsetSum _ (fun σ _ => (hperm' σ).const_mul _)]
  simp_rw [integral_const_mul, integral_permuted_test_product μ]

/-- Ordered killed-determinant test identity. The ordered restriction follows
from the exact support of the test, so there is no factorial in this formula. -/
theorem integral_alternatingExtension_product_eq_ordered_determinant
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B)
    (hsupport : ∀ z, ¬ StrictMono z → g z = 0)
    (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) μ) :
    (∫ z : Fin n → ℝ, alternatingExtension g z * productDensity p z
      ∂Measure.pi fun _ : Fin n => μ) =
    ∫ z : Fin n → ℝ in {z | StrictMono z}, g z * determinantDensity p z
      ∂Measure.pi fun _ : Fin n => μ := by
  rw [integral_alternatingExtension_product_eq_determinant μ hg hB p hp]
  have hmeas : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
    simpa only [InterlacingDiffusions.strictChamber] using
      InterlacingDiffusions.measurableSet_strictChamber n
  rw [← integral_indicator hmeas]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases hz : StrictMono z
  · simp [hz]
  · simp [hz, hsupport z hz]

/-- Actual Lebesgue version used for independent scalar transition densities. -/
theorem integral_alternatingExtension_product_volume
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B)
    (hsupport : ∀ z, ¬ StrictMono z → g z = 0)
    (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) volume) :
    (∫ z : Fin n → ℝ, alternatingExtension g z * ∏ i : Fin n, p i (z i)) =
    ∫ z : Fin n → ℝ in {z | StrictMono z},
      g z * (Matrix.of (fun i j : Fin n => p i (z j))).det :=
  integral_alternatingExtension_product_eq_ordered_determinant volume hg hB hsupport p hp

/-- Absolute integrability on the actual ordered Lebesgue chamber. -/
lemma integrableOn_test_determinant_volume {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : ∀ z, |g z| ≤ B) (p : Fin n → ℝ → ℝ)
    (hp : ∀ i, Integrable (p i) volume) :
    IntegrableOn (fun z : Fin n → ℝ => g z * (Matrix.of (fun i j : Fin n => p i (z j))).det)
      {z | StrictMono z} volume :=
  (integrable_test_determinant volume hg hB p hp).integrableOn

/-- Both absolute integrability obligations and the ordered determinant identity
in one receiving-project endpoint. -/
theorem killedDeterminant_test_volume {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : ∀ z, |g z| ≤ B)
    (hsupport : ∀ z, ¬ StrictMono z → g z = 0)
    (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) volume) :
    Integrable (fun z : Fin n → ℝ => alternatingExtension g z * ∏ i : Fin n, p i (z i)) volume ∧
    IntegrableOn (fun z : Fin n → ℝ => g z * (Matrix.of (fun i j : Fin n => p i (z j))).det)
      {z | StrictMono z} volume ∧
    (∫ z : Fin n → ℝ, alternatingExtension g z * ∏ i : Fin n, p i (z i)) =
      ∫ z : Fin n → ℝ in {z | StrictMono z},
        g z * (Matrix.of (fun i j : Fin n => p i (z j))).det :=
  ⟨integrable_alternatingExtension_product volume hg hB p hp,
    integrableOn_test_determinant_volume hg hB p hp,
    integral_alternatingExtension_product_volume hg hB hsupport p hp⟩

end HuaPickrell.KilledDeterminant
