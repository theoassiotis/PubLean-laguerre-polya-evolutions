module

public import HuaPickrell.SDE
import LaguerreEvolution.Internal.ScalarBrownianConstruction
import Mathlib.Tactic

/-! Realization of the filtered Brownian basis used by the finite SDE statements.

The scalar construction and finite-product independence argument come from
the bundled LaguerreEvolution library.
The product proof uses only the scalar Brownian construction and Mathlib's measure APIs.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HuaPickrell

universe u

private theorem brownian_comp_measurePreserving {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {B : Time → Ω → ℝ} {f : Ξ → Ω} (hf : MeasurePreserving f ν μ)
    (hB : IsBrownianReal B μ) :
    IsBrownianReal (fun t ω => B t (f ω)) ν where
  hasLaw I := (hB.hasLaw I).comp hf.hasLaw
  cont := hf.quasiMeasurePreserving.ae hB.cont

private theorem indepFun_pi_vectors {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (n : ℕ) {X : Ω → E} {Y : Ω → F}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ) :
    IndepFun (fun ω : Fin n → Ω => fun i => X (ω i))
      (fun ω : Fin n → Ω => fun i => Y (ω i)) (Measure.pi fun _ => μ) := by
  have hx : Measurable (fun ω : Fin n → Ω => fun i => X (ω i)) :=
    Measurable.of_eval fun i => hX.comp (measurable_pi_apply i)
  have hy : Measurable (fun ω : Fin n → Ω => fun i => Y (ω i)) :=
    Measurable.of_eval fun i => hY.comp (measurable_pi_apply i)
  apply (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mpr
  rw [Measure.pi_map_pi (fun _ => hX.aemeasurable),
    Measure.pi_map_pi (fun _ => hY.aemeasurable)]
  calc
    _ = ((Measure.pi fun _ : Fin n => μ).map
        (fun ω i => (X (ω i), Y (ω i)))).map
          (MeasurableEquiv.arrowProdEquivProdArrow E F (Fin n)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (Measure.pi fun _ : Fin n => (μ.map X).prod (μ.map Y)).map
          (MeasurableEquiv.arrowProdEquivProdArrow E F (Fin n)) := by
      rw [Measure.pi_map_pi (fun _ => (hX.prodMk hY).aemeasurable),
        hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    _ = _ := (measurePreserving_arrowProdEquivProdArrow E F (Fin n)
      (fun _ => μ.map X) (fun _ => μ.map Y)).map_eq

/-- Independent copies of a measurable Brownian motion with their joint natural filtration. -/
noncomputable def BrownianBasis.ofScalar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (n : ℕ) {B : Time → Ω → ℝ}
    (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t)) :
    BrownianBasis n (Fin n → Ω) (Measure.pi fun _ => μ) := by
  let X : Time → (Fin n → Ω) → Fin n → ℝ := fun t ω i => B t (ω i)
  have hX (t : Time) : StronglyMeasurable (X t) :=
    (Measurable.of_eval fun i => (hm t).comp (measurable_pi_apply i)).stronglyMeasurable
  have hind (s t : Time) (hst : s ≤ t) :
      IndepFun (fun ω : Fin n → Ω => fun i => B t (ω i) - B s (ω i))
        (fun ω => fun v : Iic s => X v ω) (Measure.pi fun _ => μ) := by
    have hs : IndepFun (fun ω => B t ω - B s ω) (fun ω (v : Iic s) => B v ω) μ := by
      have h := (hB.toIsPreBrownianReal.indepFun_shift s).comp
        (measurable_pi_apply (t - s)) measurable_id
      simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] using h
    have h := indepFun_pi_vectors n ((hm t).sub (hm s))
      (Measurable.of_eval fun _ => hm _) hs
    exact h.comp (φ := id) (ψ := fun x : Fin n → Iic s → ℝ => fun v i => x i v)
      measurable_id (by fun_prop)
  refine
    { filtration := Filtration.natural X hX
      B := fun i t ω => B t (ω i)
      brownian := fun i =>
        brownian_comp_measurePreserving (measurePreserving_eval (fun _ => μ) i) hB
      adapted := fun i t => (continuous_apply i).comp_stronglyMeasurable
        (Filtration.stronglyAdapted_natural hX t)
      independentPaths := iIndepFun_pi (fun _ : Fin n =>
        (Measurable.of_eval fun t => hm t).aemeasurable)
      incrementIndependent := ?_
      coordinateIncrementIndependent := ?_ }
  · intro s t hst
    rw [Filtration.natural_eq_comap]
    exact hind s t hst
  · intro i s t hst
    rw [Filtration.natural_eq_comap]
    exact (hind s t hst).comp (measurable_pi_apply i) measurable_id

/-- A filtered Brownian basis exists in every finite dimension and probability-space universe. -/
theorem exists_brownianBasis (n : ℕ) :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (μ : @Measure Ω m),
      @IsProbabilityMeasure Ω m μ ∧ Nonempty (@BrownianBasis n Ω m μ) := by
  let e : ULift.{u} (Time → ℝ) ≃ᵐ (Time → ℝ) := MeasurableEquiv.ulift
  let ν := LaguerreGeneral.Internal.ScalarBrownianConstruction.measure
  let μ := ν.map e.symm
  have hmp : MeasurePreserving e μ ν := by
    refine ⟨e.measurable, ?_⟩
    rw [show μ = ν.map e.symm from rfl, Measure.map_map e.measurable e.symm.measurable]
    rw [show (e : ULift.{u} (Time → ℝ) → (Time → ℝ)) ∘ e.symm = id from
      funext e.apply_symm_apply, Measure.map_id]
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  let B := LaguerreGeneral.Internal.ScalarBrownianConstruction.process
  have hB := brownian_comp_measurePreserving hmp
    LaguerreGeneral.Internal.ScalarBrownianConstruction.isBrownianReal_process
  have hm (t : Time) : Measurable (fun ω => B t (e ω)) :=
    (LaguerreGeneral.Internal.ScalarBrownianConstruction.measurable_process t).comp e.measurable
  exact ⟨Fin n → ULift.{u} (Time → ℝ), inferInstance, Measure.pi fun _ => μ,
    inferInstance, ⟨BrownianBasis.ofScalar n hB hm⟩⟩

end HuaPickrell
