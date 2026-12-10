module

public import HuaPickrell.AdditiveCutoff
import Mathlib.Tactic

/-! Scalar strong well-posedness for the primal and dual Hua–Pickrell coefficients. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace HuaPickrell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem reciprocalDrift_fin_one (i : Fin 1) (x : Fin 1 → ℝ) : reciprocalDrift i x = 0 := by
  have he : Finset.univ.erase i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun j hj => (Finset.ne_of_mem_erase hj) (Subsingleton.elim _ _)
  rw [reciprocalDrift, he, Finset.sum_empty]

private theorem particleDrift_fin_one (s : ℂ) (i : Fin 1) (x : Chamber 1) :
    particleDrift s 1 i x = drift s 1 (x.val i) := by
  have he : Finset.univ.erase i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun j hj => (Finset.ne_of_mem_erase hj) (Subsingleton.elim _ _)
  rw [particleDrift, he, Finset.sum_empty, add_zero]

private theorem strict_fin_one (y : Chamber 1) : Strict y := fun i j hij =>
  ((ne_of_lt hij) (Subsingleton.elim i j)).elim

noncomputable def scalarChamber (x : ℝ) : Chamber 1 := ⟨fun _ => x, monotone_const⟩

theorem continuous_scalarChamber : Continuous scalarChamber :=
  (continuous_pi fun _ => continuous_id).subtype_mk _

private theorem exists_additive_level_one (s : ℂ) (D : BrownianBasis 1 Ω μ) (y : Chamber 1) :
    ∃ Y : Time → Ω → Chamber 1, IsAdditiveHPSolution s D y Y := by
  let b := fun i => lampertiRemainder s 1 i
  have hLip := exists_lipschitz_lampertiRemainder s 1
  have hBound (i : Fin 1) : ∃ C : ℝ≥0, ∀ w, ‖b i w‖ ≤ (C : ℝ) := by
    obtain ⟨C, hC⟩ := exists_bound_lampertiRemainder s 1 i
    exact ⟨⟨|C|, abs_nonneg C⟩, fun w => (hC w).trans (le_abs_self C)⟩
  obtain ⟨Z, hZ⟩ := exists_ambientAdditiveSolution D b y.val hLip hBound
  let row : (Fin 1 → ℝ) → Chamber 1 :=
    fun z => ⟨z, fun i j _ => le_of_eq (congrArg z (Subsingleton.elim i j))⟩
  have hrow : Continuous row := continuous_id.subtype_mk _
  let Y := fun t ω => row (Z t ω)
  have heq (i : Fin 1) (z : Fin 1 → ℝ) : additiveParticleDrift s i (row z) = b i z := by
    change reciprocalDrift i z + b i z = b i z
    rw [reciprocalDrift_fin_one, zero_add]
  refine ⟨Y, hZ.initial.mono (fun _ h => congrArg row h),
    (fun t => hrow.comp_stronglyMeasurable (hZ.adapted t)),
    hZ.continuous.mono (fun _ h => hrow.comp h), ?_, ?_,
    Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => strict_fin_one _))⟩
  · filter_upwards [hZ.continuous] with ω hω
    intro t i
    obtain ⟨L, hL⟩ := hLip i
    have hc : Continuous (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal ω)) := by
      simp only [Y, heq]
      exact hL.continuous.comp (hω.comp continuous_real_toNNReal)
    exact hc.intervalIntegrable 0 (t : ℝ)
  · filter_upwards [hZ.equation] with ω hω
    intro t i
    simp only [Y, heq]
    exact hω t i

set_option backward.isDefEq.respectTransparency false in
private theorem isScalarSolution_of_level_one (D : BrownianBasis 1 Ω μ)
    {s : ℂ} {x : Chamber 1} {X : Time → Ω → Chamber 1}
    (hX : IsHPSolution s D x X) :
    IsScalarSolution (drift s 1) D (x.val 0) (fun t ω => (X t ω).val 0) := by
  have h0 : Continuous (fun z : Chamber 1 => z.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  obtain ⟨h, _⟩ := hX
  refine ⟨h.initial.mono (fun _ hz => congrArg (fun z : Chamber 1 => z.val 0) hz),
    (fun t => h0.comp_stronglyMeasurable (h.adapted t)), h.continuous.mono (fun _ hz => h0.comp hz),
    (fun _ => h.integrandAdapted 0), (fun _ => h.integrandContinuous 0), ?_, ?_⟩
  · filter_upwards [h.driftIntegrable] with ω hw
    intro t _
    simpa only [particleDrift_fin_one] using hw t 0
  · filter_upwards [h.equation] with ω hw
    intro t i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa only [particleDrift_fin_one] using hw t 0

set_option backward.isDefEq.respectTransparency false in
private theorem isHPSolution_of_scalar_of_level_one (D : BrownianBasis 1 Ω μ)
    {s : ℂ} {x : ℝ} {X : Time → Ω → ℝ}
    (hX : IsScalarSolution (drift s 1) D x X) :
    IsHPSolution s D (scalarChamber x) (fun t ω => scalarChamber (X t ω)) := by
  refine ⟨⟨hX.initial.mono (fun _ hz => congrArg scalarChamber hz),
    (fun t => continuous_scalarChamber.comp_stronglyMeasurable (hX.adapted t)),
    hX.continuous.mono (fun _ hz => continuous_scalarChamber.comp hz),
    hX.integrandAdapted, hX.integrandContinuous, ?_, ?_⟩,
    Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => strict_fin_one _))⟩
  · filter_upwards [hX.driftIntegrable] with ω hw
    intro t i
    simpa only [particleDrift_fin_one, scalarChamber] using hw t i
  · filter_upwards [hX.equation] with ω hw
    intro t i
    simpa only [particleDrift_fin_one, scalarChamber] using hw t i

/-- Strong existence and pathwise uniqueness for the scalar diffusion
`σ(x)=√(2(1+x²))` and arbitrary affine drift on the real line. -/
theorem exists_unique_scalarSolution_affine (D : BrownianBasis 1 Ω μ) (c d x : ℝ) :
    ∃ X : Time → Ω → ℝ, IsScalarSolution (fun z => c * z + d) D x X ∧
      ∀ Y : Time → Ω → ℝ, IsScalarSolution (fun z => c * z + d) D x Y →
        ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω := by
  let s : ℂ := ⟨-c / 2, d / 2⟩
  have hs : drift s 1 = fun z => c * z + d := by
    funext z
    unfold drift
    rw [Nat.cast_one]
    change (2 - 2 * (1 : ℝ) - 2 * (-c / 2)) * z + 2 * (d / 2) = c * z + d
    ring
  rw [← hs]
  obtain ⟨V, hV⟩ := exists_additive_level_one s D (arsinhChamber (scalarChamber x))
  have hX := isHPSolution_sinh D hV
  rw [sinhChamber_arsinhChamber] at hX
  let X := fun t ω => (sinhChamber (V t ω)).val 0
  refine ⟨X, isScalarSolution_of_level_one D hX, ?_⟩
  intro Y hY
  have hY' := isHPSolution_of_scalar_of_level_one D hY
  exact (isHPSolution_pathwise_unique D hX hY').mono
    (fun _ h t => congrArg (fun z : Chamber 1 => z.val 0) (h t))

/-- The scalar strong-solution clauses of both the primal and the Siegmund-dual inputs. -/
theorem exists_unique_scalarSolution_hp (D : BrownianBasis 1 Ω μ) (s : ℂ) (n : ℕ) (x : ℝ) :
    (∃ X : Time → Ω → ℝ, IsScalarSolution (drift s n) D x X ∧
      ∀ Y : Time → Ω → ℝ, IsScalarSolution (drift s n) D x Y →
        ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω) ∧
    (∃ X : Time → Ω → ℝ, IsScalarSolution (dualDrift s n) D x X ∧
      ∀ Y : Time → Ω → ℝ, IsScalarSolution (dualDrift s n) D x Y →
        ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω) := by
  have hD : drift s n = fun z : ℝ => (2 - 2 * (n : ℝ) - 2 * s.re) * z + 2 * s.im := rfl
  have hQ : dualDrift s n = fun z : ℝ => (2 * (n : ℝ) + 2 * s.re) * z + -(2 * s.im) := by
    funext z
    rw [dualDrift, sub_eq_add_neg]
  rw [hD, hQ]
  exact ⟨exists_unique_scalarSolution_affine D _ _ _, exists_unique_scalarSolution_affine D _ _ _⟩

end HuaPickrell
