module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkov

/-! Absorbing-cemetery and collision cancellation for actual independent
product transitions. These lemmas prepare endpoint killing without identifying
any endpoint diffusion or claiming continuous cemetery-valued paths. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace InterlacingDiffusions

/-- Coordinate reindexing of an arbitrary measurable finite scalar product. -/
def productCoordinatePerm {E : Type*} [MeasurableSpace E] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : (Fin n → E) ≃ᵐ (Fin n → E) where
  toFun y := y ∘ σ
  invFun y := y ∘ σ.symm
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp
  measurable_toFun := measurable_pi_iff.mpr (fun i => measurable_pi_apply (σ i))
  measurable_invFun := measurable_pi_iff.mpr (fun i => measurable_pi_apply (σ.symm i))

/-- Product transitions preserve a permutation fixing the starting tuple,
including products with absorbing cemetery states. -/
theorem measurePreserving_productCoordinatePerm {E : Type*}
    [MeasurableSpace E] {n : ℕ} (q : E → Measure E) [∀ a, SigmaFinite (q a)]
    (z : Fin n → E) (σ : Equiv.Perm (Fin n)) (hfix : z ∘ σ.symm = z) :
    MeasurePreserving (productCoordinatePerm σ) (Measure.pi (fun i => q (z i)))
      (Measure.pi (fun i => q (z i))) := by
  have heq : (productCoordinatePerm σ : (Fin n → E) → (Fin n → E)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => E) σ.symm := by
    funext y i
    simp [productCoordinatePerm, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [heq]
  have hfac (i : Fin n) : q (z (σ.symm i)) = q (z i) := congrArg q (congrFun hfix i)
  simpa only [hfac] using measurePreserving_piCongrLeft (fun i => q (z i)) σ.symm

/-- An antisymmetric test has zero product-transition action at any start with
two equal coordinates. The scalar carrier may include a cemetery. -/
theorem independentTransitionAction_eq_zero_of_swap {E : Type*}
    [MeasurableSpace E] {n : ℕ} (q : ℝ≥0 → E → Measure E)
    [∀ t a, SigmaFinite (q t a)] (t : ℝ≥0) (F : (Fin n → E) → ℝ)
    (z : Fin n → E) (i j : Fin n) (hij : z i = z j)
    (hanti : ∀ y, F (y ∘ Equiv.swap i j) = -F y) :
    independentTransitionAction q t F z = 0 := by
  classical
  have hfix : z ∘ (Equiv.swap i j).symm = z := by
    funext k
    simp only [Function.comp_apply, Equiv.symm_swap]
    exact Equiv.apply_swap_eq_self hij k
  have h := (measurePreserving_productCoordinatePerm (q t) z (Equiv.swap i j) hfix).integral_comp' F
  change (∫ y, F (y ∘ Equiv.swap i j) ∂Measure.pi (fun i => q t (z i))) = _ at h
  simp_rw [hanti, integral_neg] at h
  unfold independentTransitionAction
  linarith

/-- If one starting coordinate is an absorbing cemetery and the test vanishes
whenever any coordinate is cemetery, its actual product-transition action is
zero. Thus physical killing can be retained in total scalar transition laws. -/
theorem independentTransitionAction_eq_zero_of_cemetery {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] {n : ℕ}
    (q : ℝ≥0 → E → Measure E) [∀ t a, SigmaFinite (q t a)]
    (cemetery : E) (habsorbing : ∀ t, q t cemetery = Measure.dirac cemetery)
    (t : ℝ≥0) (F : (Fin n → E) → ℝ)
    (hvanish : ∀ y, (∃ i, y i = cemetery) → F y = 0)
    (z : Fin n → E) (i : Fin n) (hzi : z i = cemetery) :
    independentTransitionAction q t F z = 0 := by
  have hnull : q t (z i) ({cemetery}ᶜ) = 0 := by rw [hzi, habsorbing]; simp
  have hprod : (Measure.pi (fun i => q t (z i)))
      {y | y i ≠ cemetery} = 0 :=
    Measure.pi_eval_preimage_null (fun i => q t (z i)) hnull
  have hae : ∀ᵐ y ∂Measure.pi (fun i => q t (z i)), y i = cemetery := by
    exact ae_iff.mpr hprod
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with y hy
  exact hvanish y ⟨i, hy⟩

/-- Extend a real terminal test by zero whenever a scalar component is the
cemetery `none`. The live test is evaluated on the actual `some` coordinates. -/
def cemeteryTerminalExtension {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (z : Fin n → Option ℝ) : ℝ :=
  if ∀ i, z i ≠ none then F (fun i => (z i).getD 0) else 0

theorem cemeteryTerminalExtension_some {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) : cemeteryTerminalExtension F (fun i => some (y i)) = F y := by
  simp [cemeteryTerminalExtension]

theorem cemeteryTerminalExtension_eq_zero {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (z : Fin n → Option ℝ) (h : ∃ i, z i = none) : cemeteryTerminalExtension F z = 0 := by
  obtain ⟨i, hi⟩ := h
  simp [cemeteryTerminalExtension, show ¬ (∀ j, z j ≠ none) from fun h => h i hi]

/-- The zero-cemetery extension of the actual alternating chamber test retains
its exact permutation sign, including tuples with cemetery coordinates. -/
theorem cemeteryTerminalExtension_alternating_coordinatePerm {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (σ : Equiv.Perm (Fin n)) (z : Fin n → Option ℝ) :
    cemeteryTerminalExtension (chamberAlternatingExtension f) (z ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        cemeteryTerminalExtension (chamberAlternatingExtension f) z := by
  classical
  have hall : (∀ i, (z ∘ σ) i ≠ none) ↔ ∀ i, z i ≠ none :=
    by
      constructor
      · intro h i
        simpa only [Function.comp_apply, σ.apply_symm_apply] using h (σ.symm i)
      · intro h i
        exact h (σ i)
  unfold cemeteryTerminalExtension
  by_cases hz : ∀ i, z i ≠ none
  · rw [ite_eq_left (hall.mpr hz), ite_eq_left hz]
    exact chamberAlternatingExtension_coordinatePerm f σ (fun i => (z i).getD 0)
  · rw [ite_eq_right (fun h => hz (hall.mp h)), ite_eq_right hz, mul_zero]

end InterlacingDiffusions
