import ISDE.Intertwiners.LaplaceResolvent
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! Exponential integration of semigroup orbits in a closed test graph. -/

open Filter MeasureTheory Set

namespace ISDE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A test subspace is a generator core if the orbits of a norm-dense family
of generator-domain functions lie in the closure of its test graph. -/
theorem isGeneratorCore_of_dense_orbit_graphClosure
    (P : Time → V →L[ℝ] V) (hC : ∀ t x, ‖P t x‖ ≤ ‖x‖)
    (hCont : ∀ x, Continuous (fun t => P t x))
    (hAdd : ∀ s t, P (s + t) = (P s).comp (P t))
    (hZero : P 0 = ContinuousLinearMap.id ℝ V)
    (D : Submodule ℝ V) (hDom : D ≤ generatorDomain P)
    (U : Set V) (hU : Dense U)
    (hOrbit : ∀ f ∈ U, ∃ g, HasGeneratorValue P f g ∧ ∀ t,
      (P t f, P t g) ∈ closure {q : V × V | q.1 ∈ D ∧ HasGeneratorValue P q.1 q.2}) :
    IsGeneratorCore P D := by
  let A : Submodule ℝ (V × V) := D.comap (LinearMap.fst ℝ V V) ⊓ generatorGraph P
  let δ : (V × V) →L[ℝ] V := ContinuousLinearMap.fst ℝ V V - ContinuousLinearMap.snd ℝ V V
  let R := A.map δ.toLinearMap
  let S := R.topologicalClosure
  have hS : IsClosed (S : Set V) := Submodule.isClosed_topologicalClosure _
  letI : IsClosed (S : Set V) := hS
  let Q := S.mkQL
  let inv := generatorResolvent_one P hC hCont hAdd hZero
  apply (inv.isGeneratorCore_iff_dense_shiftedValues hDom).2
  have hRange : (R : Set V) = {y : V | ∃ f ∈ D, ∃ g,
      HasGeneratorValue P f g ∧ (1 : ℝ) • f - g = y} := by
    ext y
    constructor
    · rintro ⟨⟨f, g⟩, hf, hg⟩
      change f - g = y at hg
      exact ⟨f, hf.1, g, hf.2, by simpa only [one_smul] using hg⟩
    · rintro ⟨f, hf, g, hg, hfg⟩
      refine ⟨(f, g), ⟨hf, hg⟩, ?_⟩
      change f - g = y
      simpa only [one_smul] using hfg
  rw [← hRange]
  have hm : U ⊆ S := by
    intro f hf
    obtain ⟨g, hfg, hPt⟩ := hOrbit f hf
    have horbit (t : Time) : P t (f - g) ∈ S := by
      have hmem : (P t f, P t g) ∈ closure (A : Set (V × V)) := hPt t
      have himg := mem_closure_image δ.continuous.continuousAt hmem
      change P t f - P t g ∈ closure (R : Set V) at himg
      rw [map_sub]
      change P t f - P t g ∈ (R.topologicalClosure : Set V)
      rw [Submodule.topologicalClosure_coe]
      exact himg
    have hInt := integrableOn_generatorResolvent_one_integrand P hC hCont (f - g)
    have hrec : f = ∫ t in Ioi (0 : ℝ), Real.exp (-t) • P t.toNNReal (f - g) := by
      rw [← generatorResolvent_one_apply_eq_integral P hC hCont hAdd hZero]
      symm
      simpa only [one_smul] using inv.recover hfg
    have hQ : Q f = 0 := by
      rw [hrec, ← Q.integral_comp_comm hInt]
      have hz (t : ℝ) : Q (Real.exp (-t) • P t.toNNReal (f - g)) = 0 := by
        rw [map_smul]
        have ht : Q (P t.toNNReal (f - g)) = 0 := by
          change Submodule.Quotient.mk (p := S) (P t.toNNReal (f - g)) = 0
          exact (Submodule.Quotient.mk_eq_zero S).mpr (horbit t.toNNReal)
        rw [ht, smul_zero]
      simp_rw [hz, integral_zero]
    exact (Submodule.Quotient.mk_eq_zero S).mp hQ
  intro f
  have hf := closure_minimal hm hS (hU f)
  simpa only [S, Submodule.topologicalClosure_coe] using hf

end ISDE
