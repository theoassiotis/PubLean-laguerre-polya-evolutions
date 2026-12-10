module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
import Mathlib.Tactic

/-! Compact terminal tests on the strict chamber intersected with the scalar
interior, and the actual collision-killed determinant test identity from full
scalar Markov laws with densities only on that interior. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory CompactlySupported
namespace InterlacingDiffusions

def interiorChamberCompactExtension {I : Set ℝ} {n : ℕ}
    (f : C_c(interiorStrictChamber I n, ℝ)) : (Fin n → ℝ) → ℝ := Subtype.val.extend f 0

lemma interiorChamberCompactExtension_apply {I : Set ℝ} {n : ℕ}
    (f : C_c(interiorStrictChamber I n, ℝ)) (y : interiorStrictChamber I n) :
    interiorChamberCompactExtension f y = f y :=
  congrFun (Function.extend_comp Subtype.val_injective f 0) y

lemma continuous_interiorChamberCompactExtension {I : Set ℝ} (hI : IsOpen I) {n : ℕ}
    (f : C_c(interiorStrictChamber I n, ℝ)) : Continuous (interiorChamberCompactExtension f) :=
  HasCompactSupport.continuous_extend_zero (isOpen_interiorStrictChamber hI n) f.continuous f.hasCompactSupport

lemma hasCompactSupport_interiorChamberCompactExtension {I : Set ℝ} {n : ℕ}
    (f : C_c(interiorStrictChamber I n, ℝ)) : HasCompactSupport (interiorChamberCompactExtension f) :=
  f.hasCompactSupport.extend_zero continuous_subtype_val

lemma support_interiorChamberCompactExtension {I : Set ℝ} {n : ℕ}
    (f : C_c(interiorStrictChamber I n, ℝ)) :
    Function.support (interiorChamberCompactExtension f) ⊆ interiorStrictChamber I n := by
  apply Function.support_extend_zero_subset.trans
  rintro y ⟨z,_,rfl⟩
  exact z.property

lemma interiorChamberCompactExtension_eq_zero_of_outside {I : Set ℝ} {n : ℕ}
    (f : C_c(interiorStrictChamber I n, ℝ)) {y : Fin n → ℝ}
    (hy : y ∉ scalarInteriorProduct I n) : interiorChamberCompactExtension f y = 0 :=
  Function.notMem_support.mp (fun h => hy (support_interiorChamberCompactExtension f h).2)

/-- Permuting coordinates cannot move an endpoint/outside coordinate into I^n. -/
lemma scalarInteriorProduct_coordinatePerm_iff (I : Set ℝ) {n : ℕ}
    (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    y ∘ σ ∈ scalarInteriorProduct I n ↔ y ∈ scalarInteriorProduct I n := by
  constructor
  · intro h i
    simpa only [Function.comp_apply,σ.apply_symm_apply] using h (σ.symm i)
  · intro h i
    exact h (σ i)

/-- Alternating a terminal test supported in I^n leaves it zero at every tuple
containing a physical endpoint or any other coordinate outside I. -/
lemma support_chamberAlternatingExtension_interior {I : Set ℝ} {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hsupport : Function.support f ⊆ scalarInteriorProduct I n) :
    Function.support (chamberAlternatingExtension f) ⊆ scalarInteriorProduct I n := by
  classical
  intro y hy
  by_contra hout
  have he : chamberAlternatingExtension f y = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    have houtσ : y ∘ σ ∉ scalarInteriorProduct I n :=
      fun h => hout ((scalarInteriorProduct_coordinatePerm_iff I y σ).mp h)
    have hf : f (y ∘ σ) = 0 := Function.notMem_support.mp (fun h => houtσ (hsupport h))
    by_cases hch : y ∘ σ ∈ strictChamber n <;> simp [hch,hf]
  exact hy he

/-- The actual collision-killed test formula with full scalar endpoint laws
and only interior scalar density equalities. Endpoint atoms vanish because the
actual terminal test vanishes there, rather than being omitted from the laws. -/
theorem killed_terminal_integral_eq_determinant_of_interior_density {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0)
    (hzero : ∀ a, q 0 a = Measure.dirac a) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q T (x i))
    (μ : Measure ℝ) [SigmaFinite μ] (I : Set ℝ) (hI : MeasurableSet I)
    (p : ℝ → ℝ → ℝ) (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, a ∈ I → 0 ≤ p (x i) a)
    (hdensity : ∀ i, (q T (x i)).restrict I = (μ.restrict I).withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hfcompact : HasCompactSupport f)
    (hfsupport : Function.support f ⊆ interiorStrictChamber I n)
    (hjoint : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q rz.1 (chamberAlternatingExtension f) rz.2))
    (hmarkov : ∀ s, s ≤ T → P[fun ω => chamberAlternatingExtension f (X T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction q (T-s) (chamberAlternatingExtension f) (X s ω)) :
    (∫ ω in (collisionEvent X T)ᶜ, f (X T ω) ∂P) =
      ∫ y in strictChamber n, determinantKernel p x y * f y
        ∂Measure.pi (fun _ : Fin n => μ.restrict I) := by
  have hXT : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
  have hY (i : Fin n) : AEMeasurable (fun ω => X T ω i) P :=
    ((measurable_pi_apply i).comp hXT).aemeasurable
  have hprob (i : Fin n) : IsProbabilityMeasure (q T (x i)) := by
    rw [← hmarg i]
    infer_instance
  let := hprob
  have hpi (i : Fin n) : Integrable (p (x i)) (μ.restrict I) :=
    integrable_interior_scalarDensity (q T (x i)) μ I hI (p (x i)) (hp i) (hpos i) (hdensity i)
  obtain ⟨B,hbound⟩ := hfcompact.exists_bound_of_continuous hf
  have hB : 0 ≤ B := (norm_nonneg (f (fun _ => 0))).trans (hbound _)
  calc
    _ = ∫ ω, chamberAlternatingExtension f (X T ω) ∂P :=
      killed_terminal_integral_eq_alternating_of_markov P ℱ X hXa hc q T hzero x hx hinit f hf hfcompact
        (fun y hy => (hfsupport hy).1) hjoint hmarkov
    _ = ∫ y, (∏ i, p (x i) (y i)) * chamberAlternatingExtension f y
        ∂Measure.pi (fun _ : Fin n => μ.restrict I) :=
      independent_terminal_integral_interiorProductDensity P (X T) (fun i => q T (x i)) μ I hI
        (fun i => p (x i)) hp hpos hY hind hmarg hdensity _
        (measurable_chamberAlternatingExtension hf.measurable)
        (support_chamberAlternatingExtension_interior f (fun y hy => (hfsupport hy).2))
    _ = _ := integral_scalarProduct_mul_chamberAlternatingExtension (μ.restrict I) p x f
      (fun σ => integrable_scalarProduct_chamberTest (μ.restrict I) (fun i => p (x (σ i)))
        (fun i => hpi (σ i)) f hf.measurable B hB hbound)

end InterlacingDiffusions
