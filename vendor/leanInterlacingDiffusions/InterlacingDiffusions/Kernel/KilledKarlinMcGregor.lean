module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorPaths
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMeasure

/-! A conditional collision-killed Karlin–McGregor bridge on the full real
line. The scalar diffusion/density construction and the stopped independent
transition law are explicit prerequisites, rather than consequences asserted
by this file. Physical endpoint killing is not identified here. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace InterlacingDiffusions

/-- The actual subprobability terminal law killed at the first collision,
including collision exactly at T. No candidate density occurs in this definition. -/
def collisionKilledTerminalLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) :
    Measure (Fin n → ℝ) := (P.restrict (collisionEvent X T)ᶜ).map (X T)

/-- The actual collision-killed law has mass at most one. -/
theorem collisionKilledTerminalLaw_univ_le_one {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (hXT : Measurable (X T)) :
    collisionKilledTerminalLaw P X T univ ≤ 1 := by
  rw [collisionKilledTerminalLaw, Measure.map_apply hXT MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := P))

/-- Exact stopped independent-transition input on the actual collision event.
This is a nontrivial strong-Markov/product-law prerequisite. The residual time
and stopped state use the concrete capped first collision. The identity is
required for every bounded measurable terminal test, independently of the
chamber test to which the cancellation argument will be applied. -/
def StoppedProductTransitionAtCollision {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n : ℕ} (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (q : ℝ≥0 → ℝ → Measure ℝ) (T : ℝ≥0) : Prop :=
  ∀ F : (Fin n → ℝ) → ℝ, Measurable F →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖F y‖ ≤ B) →
    (∫ ω in collisionEvent X T, F (X T ω) ∂P) =
      ∫ ω in collisionEvent X T,
        (∫ y, F y ∂Measure.pi (fun i =>
          q (T - cappedCollisionTime X T ω) (X (cappedCollisionTime X T ω) ω i))) ∂P

/-- Collision cancellation for the actual alternating terminal test follows
from the exact stopped product law and actual continuous product paths. -/
theorem integral_collision_alternating_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (q : ℝ≥0 → ℝ → Measure ℝ)
    [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T))
    (hstop : StoppedProductTransitionAtCollision P X q T)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ y, ‖f y‖ ≤ B) :
    (∫ ω in collisionEvent X T, chamberAlternatingExtension f (X T ω) ∂P) = 0 := by
  rw [hstop _ (measurable_chamberAlternatingExtension hf)
    ⟨(n.factorial : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB,
      norm_chamberAlternatingExtension_le f B hB hbound⟩]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hC] with ω hω hωC
  exact integral_chamberAlternatingExtension_product_eq_zero _ f
    (not_injective_at_cappedCollisionTime X T ω hω hωC)

/-- Actual collision-killed expectations equal the alternating test of the
actual independent terminal law. The equality uses continuous paths and a
strictly ordered actual initial state. It does not assume a determinant law. -/
theorem killed_terminal_integral_eq_product_of_stopped {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → Fin n → ℝ) (q : ℝ≥0 → ℝ → Measure ℝ)
    [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T))
    (hXT : Measurable (X T))
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q T (x i))
    (hstop : StoppedProductTransitionAtCollision P X q T)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ y, ‖f y‖ ≤ B) :
    (∫ ω in (collisionEvent X T)ᶜ, f (X T ω) ∂P) =
      ∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i => q T (x i)) := by
  let A := chamberAlternatingExtension f
  have hAm : Measurable A := measurable_chamberAlternatingExtension hf
  have hAi : Integrable (fun ω => A (X T ω)) P :=
    (integrable_const ((n.factorial : ℝ) * B)).mono'
      (hAm.comp hXT).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => norm_chamberAlternatingExtension_le f B hB hbound _)
  have hzero := integral_collision_alternating_eq_zero P X q T hc hC hstop f hf B hB hbound
  have hsplit := integral_add_compl hC hAi
  have hlive : (∫ ω in (collisionEvent X T)ᶜ, f (X T ω) ∂P) =
      ∫ ω in (collisionEvent X T)ᶜ, A (X T ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_of_ae hinit,
      ae_restrict_mem hC.compl] with ω hω hω0 hωC
    have horder : StrictMono (X T ω) := strictMono_of_no_collision
      (fun s => X s ω) hω (hω0.symm ▸ hx) T (by
        intro s hs
        by_contra hnot
        exact hωC ⟨s, hs, hnot⟩)
    exact (chamberAlternatingExtension_eq f horder).symm
  have hlaw := independent_terminal_map_eq_product P (X T) (fun i => q T (x i))
    (fun i => ((measurable_pi_apply i).comp hXT).aemeasurable) hind hmarg
  rw [hlive]
  have hall : (∫ ω in (collisionEvent X T)ᶜ, A (X T ω) ∂P) =
      ∫ ω, A (X T ω) ∂P := by
    simpa only [A, hzero, zero_add] using hsplit
  rw [hall, ← integral_map hXT.aemeasurable hAm.aestronglyMeasurable, hlaw]

/-- A genuine collision-killed Karlin–McGregor test identity, conditional on
actual scalar density laws, terminal independence, continuous product paths,
and the separately named stopped product-transition input. Integrability of
all signed terms is derived from the scalar laws and boundedness of f. This
full-real-line result does not construct the scalar diffusion or treat physical
endpoint killing. -/
theorem killed_terminal_integral_eq_determinant_of_stopped {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → Fin n → ℝ) (q : ℝ≥0 → ℝ → Measure ℝ)
    [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T))
    (hXT : Measurable (X T))
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q T (x i))
    (hstop : StoppedProductTransitionAtCollision P X q T)
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, 0 ≤ p (x i) a)
    (hdensity : ∀ i, q T (x i) = μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)))
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ y, ‖f y‖ ≤ B) :
    (∫ ω in (collisionEvent X T)ᶜ, f (X T ω) ∂P) =
      ∫ y in strictChamber n, determinantKernel p x y * f y
        ∂Measure.pi (fun _ : Fin n => μ) := by
  have hY (i : Fin n) : AEMeasurable (fun ω => X T ω i) P :=
    ((measurable_pi_apply i).comp hXT).aemeasurable
  have hd (i : Fin n) : P.map (fun ω => X T ω i) =
      μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)) :=
    (hmarg i).trans (hdensity i)
  have hpi (i : Fin n) : Integrable (p (x i)) μ := by
    have : IsProbabilityMeasure (μ.withDensity (fun a => ENNReal.ofReal (p (x i) a))) := by
      rw [← hd i]
      infer_instance
    exact integrable_scalarDensity_of_finite μ _ (hp i) (hpos i)
  have hlaw := independent_terminal_map_eq_product P (X T) _ hY hind hmarg
  calc
    _ = ∫ y, chamberAlternatingExtension f y ∂Measure.pi (fun i => q T (x i)) :=
      killed_terminal_integral_eq_product_of_stopped P X q T x hx hinit hc hC hXT
        hind hmarg hstop f hf B hB hbound
    _ = ∫ ω, chamberAlternatingExtension f (X T ω) ∂P := by
      rw [← hlaw]
      exact integral_map hXT.aemeasurable
        (measurable_chamberAlternatingExtension hf).aestronglyMeasurable
    _ = ∫ y, (∏ i, p (x i) (y i)) * chamberAlternatingExtension f y
        ∂Measure.pi (fun _ : Fin n => μ) :=
      independent_terminal_integral_productDensity P (X T) μ (fun i => p (x i))
        hp hpos hY hind hd _ (measurable_chamberAlternatingExtension hf)
    _ = _ := integral_scalarProduct_mul_chamberAlternatingExtension μ p x f
      (fun σ => integrable_scalarProduct_chamberTest μ (fun i => p (x (σ i)))
        (fun i => hpi (σ i)) f hf B hB hbound)

/-- Equality of the actual collision-killed terminal measure with the ordered
determinant density, and a.e. nonnegativity of that signed candidate. Both are
derived from the actual killed test identity, without assuming positivity.
The scalar construction and stopped product-transition prerequisite remain
explicit; this theorem addresses no physical endpoint killing. -/
theorem killed_terminal_law_identification_of_stopped {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → Fin n → ℝ) (q : ℝ≥0 → ℝ → Measure ℝ)
    [∀ t a, SigmaFinite (q t a)] (T : ℝ≥0) (x : Fin n → ℝ)
    (hx : StrictMono x) (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T))
    (hXT : Measurable (X T))
    (hind : ProbabilityTheory.iIndepFun (fun i ω => X T ω i) P)
    (hmarg : ∀ i, P.map (fun ω => X T ω i) = q T (x i))
    (hstop : StoppedProductTransitionAtCollision P X q T)
    (μ : Measure ℝ) [SigmaFinite μ] (p : ℝ → ℝ → ℝ)
    (hp : ∀ i, Measurable (p (x i))) (hpos : ∀ i a, 0 ≤ p (x i) a)
    (hdensity : ∀ i, q T (x i) = μ.withDensity (fun a => ENNReal.ofReal (p (x i) a))) :
    (∀ᵐ y ∂(Measure.pi (fun _ : Fin n => μ)).restrict (strictChamber n),
      0 ≤ determinantKernel p x y) ∧
    collisionKilledTerminalLaw P X T =
      ((Measure.pi (fun _ : Fin n => μ)).restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  let ν := collisionKilledTerminalLaw P X T
  let M := (Measure.pi (fun _ : Fin n => μ)).restrict (strictChamber n)
  have hpi (i : Fin n) : Integrable (p (x i)) μ := by
    have hdi : P.map (fun ω => X T ω i) =
        μ.withDensity (fun a => ENNReal.ofReal (p (x i) a)) :=
      (hmarg i).trans (hdensity i)
    have : IsProbabilityMeasure (μ.withDensity (fun a => ENNReal.ofReal (p (x i) a))) := by
      rw [← hdi]
      infer_instance
    exact integrable_scalarDensity_of_finite μ _ (hp i) (hpos i)
  have hk : Integrable (determinantKernel p x) M :=
    (integrable_determinantKernel_of_scalar μ p x hpi).integrableOn
  have htest (F : (Fin n → ℝ) → ℝ) (hF : Measurable F)
      (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖F y‖ ≤ B) :
      (∫ y, F y ∂ν) = ∫ y, determinantKernel p x y * F y ∂M := by
    obtain ⟨B, hB, hbound⟩ := hbound
    change (∫ y, F y ∂(P.restrict (collisionEvent X T)ᶜ).map (X T)) = _
    rw [integral_map hXT.aemeasurable hF.aestronglyMeasurable]
    exact killed_terminal_integral_eq_determinant_of_stopped P X q T x hx hinit hc hC hXT
      hind hmarg hstop μ p hp hpos hdensity F hF B hB hbound
  have : IsFiniteMeasure ν := by
    dsimp [ν, collisionKilledTerminalLaw]
    infer_instance
  exact ⟨ae_nonneg_of_bounded_test_integrals ν M _ hk htest,
    measure_eq_withDensity_of_bounded_test_integrals ν M _ hk htest⟩

end InterlacingDiffusions
