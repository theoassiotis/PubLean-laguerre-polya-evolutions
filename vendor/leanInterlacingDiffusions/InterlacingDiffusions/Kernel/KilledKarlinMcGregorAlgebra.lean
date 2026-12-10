module

public import InterlacingDiffusions.Analysis.KarlinMcGregor
public import Mathlib.Probability.Independence.Integration

/-! Alternating terminal tests for the killed Karlin–McGregor argument.
These lemmas concern actual integrals; no positivity or killed-law identity is
included in a definition. The stochastic stopped-law input is kept separate. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace InterlacingDiffusions

/-- Antisymmetrization of the extension by zero from the strict chamber. -/
def chamberAlternatingExtension {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    (strictChamber n).indicator f (y ∘ σ)

/-- The only coordinate permutation preserving strict order is the identity. -/
theorem eq_one_of_strictMono_comp {n : ℕ} {y : Fin n → ℝ}
    (hy : StrictMono y) {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (y ∘ σ)) :
    σ = 1 := by
  have heq := Tuple.unique_monotone hσ.monotone (show Monotone (y ∘ (1 : Equiv.Perm (Fin n))) from hy.monotone)
  apply Equiv.ext
  intro i
  exact hy.injective (congrFun heq i)

/-- The alternating extension has exactly the prescribed live terminal trace. -/
theorem chamberAlternatingExtension_eq {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    {y : Fin n → ℝ} (hy : StrictMono y) : chamberAlternatingExtension f y = f y := by
  classical
  unfold chamberAlternatingExtension
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [Set.indicator_of_mem (show y ∈ strictChamber n from hy)]
  · intro σ _ hσ
    have : y ∘ σ ∉ strictChamber n := fun h => hσ (eq_one_of_strictMono_comp hy h)
    simp [Set.indicator_of_notMem this]
  · simp

/-- Non-injective terminal tuples have zero alternating extension. -/
theorem chamberAlternatingExtension_eq_zero_of_not_injective {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) {y : Fin n → ℝ} (hy : ¬ Function.Injective y) :
    chamberAlternatingExtension f y = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro σ _
  have : y ∘ σ ∉ strictChamber n := fun h =>
    hy (injective_of_mem_permutedStrictChamber (σ := σ) h)
  simp [Set.indicator_of_notMem this]

/-- Reindexing an alternating extension multiplies it by the permutation sign. -/
theorem chamberAlternatingExtension_coordinatePerm {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (τ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    chamberAlternatingExtension f (y ∘ τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * chamberAlternatingExtension f y := by
  classical
  unfold chamberAlternatingExtension
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  change ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (strictChamber n).indicator f ((y ∘ τ) ∘ σ) =
    ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      (((Equiv.Perm.sign (τ * σ) : ℤ) : ℝ) *
        (strictChamber n).indicator f (y ∘ (τ * σ : Equiv.Perm (Fin n))))
  have hsign : ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by norm_cast; simp
  have hcomp : (y ∘ τ) ∘ σ = y ∘ (τ * σ : Equiv.Perm (Fin n)) := rfl
  rw [hcomp, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  symm
  calc
    _ = (((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (strictChamber n).indicator f (y ∘ (τ * σ : Equiv.Perm (Fin n)))) := by ring
    _ = _ := by rw [hsign, one_mul]

/-- Measurability of the actual alternating terminal test. -/
theorem measurable_chamberAlternatingExtension {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (chamberAlternatingExtension f) := by
  classical
  apply Finset.measurable_sum
  intro σ _
  exact measurable_const.mul ((hf.indicator (measurableSet_strictChamber n)).comp
    (coordinatePerm σ).measurable)

/-- A bounded terminal test has a bounded alternating extension. -/
theorem norm_chamberAlternatingExtension_le {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ y, ‖f y‖ ≤ B)
    (y : Fin n → ℝ) :
    ‖chamberAlternatingExtension f y‖ ≤ (n.factorial : ℝ) * B := by
  classical
  unfold chamberAlternatingExtension
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (strictChamber n).indicator f (y ∘ σ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [norm_mul, hsign, one_mul]
      by_cases hy : y ∘ σ ∈ strictChamber n
      · simpa only [indicator_of_mem hy] using hf (y ∘ σ)
      · simp only [indicator_of_notMem hy, norm_zero]
        exact hB
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- Permuting terminal coordinates reindexes the starting rows of a product. -/
theorem scalarProduct_coordinatePerm {n : ℕ} (p : ℝ → ℝ → ℝ)
    (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∏ i, p (x i) ((y ∘ σ.symm) i)) = ∏ i, p (x (σ i)) (y i) := by
  rw [← Equiv.prod_comp σ (fun i => p (x i) ((y ∘ σ.symm) i))]
  simp

/-- The full product density tested against the alternating extension is the
ordered determinant integral. This is a signed analytic identity, independently
of any stochastic stopped-law premise. -/
theorem integral_scalarProduct_mul_chamberAlternatingExtension {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ)
    (x : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (hint : ∀ σ : Equiv.Perm (Fin n), Integrable
      (fun y => (∏ i, p (x (σ i)) (y i)) * (strictChamber n).indicator f y)
      (Measure.pi (fun _ : Fin n => μ))) :
    (∫ y, (∏ i, p (x i) (y i)) * chamberAlternatingExtension f y
      ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ y in strictChamber n, determinantKernel p x y * f y
        ∂Measure.pi (fun _ : Fin n => μ) := by
  classical
  let M := Measure.pi (fun _ : Fin n => μ)
  let G (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :=
    (∏ i, p (x i) (y i)) * (strictChamber n).indicator f (y ∘ σ)
  have hG (σ : Equiv.Perm (Fin n)) : Integrable (G σ) M := by
    have heq : G σ = (fun y => (∏ i, p (x (σ i)) (y i)) *
        (strictChamber n).indicator f y) ∘ coordinatePerm σ := by
      funext y
      dsimp [G, coordinatePerm]
      have hp := scalarProduct_coordinatePerm p x (y ∘ σ) σ
      simpa [Function.comp_def] using congrArg
        (fun q => q * (strictChamber n).indicator f (y ∘ σ)) hp
    rw [heq]
    exact (measurePreserving_coordinatePerm μ σ).integrable_comp_emb
      (coordinatePerm σ).measurableEmbedding |>.mpr (hint σ)
  have hi (σ : Equiv.Perm (Fin n)) :
      (∫ y, G σ y ∂M) = ∫ y, (∏ i, p (x (σ i)) (y i)) *
        (strictChamber n).indicator f y ∂M := by
    have h := (measurePreserving_coordinatePerm μ σ.symm).integral_comp'
      (G σ)
    change (∫ y, G σ (y ∘ σ.symm) ∂M) = _ at h
    rw [← h]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp [G]
      simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      exact congrArg (fun q => q * (strictChamber n).indicator f y)
        (scalarProduct_coordinatePerm p x y σ)
  have hexpand (y : Fin n → ℝ) :
      (∏ i, p (x i) (y i)) * chamberAlternatingExtension f y =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * G σ y := by
    simp only [chamberAlternatingExtension, Finset.mul_sum, G]
    congr 1
    ext σ
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun σ _ => (hG σ).const_mul _)]
  simp_rw [integral_const_mul, hi]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun σ _ => (hint σ).const_mul _)]
  have hdet (y : Fin n → ℝ) :
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ i, p (x (σ i)) (y i)) * (strictChamber n).indicator f y)) =
        (strictChamber n).indicator (fun y => determinantKernel p x y * f y) y := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    simp only [determinantKernel, Matrix.det_apply', Matrix.of_apply]
    by_cases hy : y ∈ strictChamber n <;> simp [hy]
  simp_rw [hdet]
  exact integral_indicator (measurableSet_strictChamber n)

/-- A coordinate permutation preserving the factor measures preserves their
actual finite product measure. -/
theorem measurePreserving_coordinatePerm_factors {n : ℕ}
    (ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (σ : Equiv.Perm (Fin n)) (hν : ∀ i, ν (σ.symm i) = ν i) :
    MeasurePreserving (coordinatePerm σ) (Measure.pi ν) (Measure.pi ν) := by
  have heq : (coordinatePerm σ : (Fin n → ℝ) → (Fin n → ℝ)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm := by
    funext y i
    simp [coordinatePerm, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [heq]
  have h := measurePreserving_piCongrLeft ν σ.symm
  simpa only [hν] using h

/-- Identical scalar transition laws at an equal-coordinate start annihilate
an alternating terminal test. This is the collision cancellation used after
strong Markov; no reflection principle or determinant positivity is assumed. -/
theorem integral_chamberAlternatingExtension_product_eq_zero {n : ℕ}
    (q : ℝ → Measure ℝ) [∀ a, SigmaFinite (q a)]
    (f : (Fin n → ℝ) → ℝ) {z : Fin n → ℝ} (hz : ¬ Function.Injective z) :
    (∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i => q (z i))) = 0 := by
  classical
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, z i = z j ∧ i ≠ j := by
    simpa only [Function.Injective, not_forall, exists_prop] using hz
  have hν (k : Fin n) : q (z ((Equiv.swap i j).symm k)) = q (z k) := by
    simp only [Equiv.symm_swap]
    rw [Equiv.apply_swap_eq_self hij]
  have h := (measurePreserving_coordinatePerm_factors (fun i => q (z i))
    (Equiv.swap i j) hν).integral_comp' (chamberAlternatingExtension f)
  have hanti (y : Fin n → ℝ) : chamberAlternatingExtension f (y ∘ Equiv.swap i j) =
      -chamberAlternatingExtension f y := by
    rw [chamberAlternatingExtension_coordinatePerm, Equiv.Perm.sign_swap hne]
    simp
  change (∫ y, chamberAlternatingExtension f (y ∘ Equiv.swap i j)
    ∂Measure.pi (fun i => q (z i))) = _ at h
  simp_rw [hanti, integral_neg] at h
  linarith

/-- Independence and the actual scalar marginal laws determine the terminal
product law. No product law or transition density is postulated here. -/
theorem independent_terminal_map_eq_product {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin n → ℝ) (ν : Fin n → Measure ℝ)
    (hY : ∀ i, AEMeasurable (fun ω => Y ω i) P)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => Y ω i) P)
    (hmarg : ∀ i, P.map (fun ω => Y ω i) = ν i) :
    P.map Y = Measure.pi ν := by
  have h := hind.map_fun_eq_pi_map hY
  simpa only [hmarg] using h

end InterlacingDiffusions
