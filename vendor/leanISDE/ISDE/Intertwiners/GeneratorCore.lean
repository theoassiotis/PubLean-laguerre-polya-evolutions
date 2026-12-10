import ISDE.Intertwiners.Generator
import Mathlib.Topology.Algebra.Module.Basic

/-! The core argument from Borodin–Olshanski, arXiv:1303.2794v2,
Proposition 5.2, used in Lemma 2.9 of arXiv:2408.00717v2.
The Laplace resolvent is the bounded inverse of the shifted generator. -/

open Set

namespace ISDE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two inverse identities of the generator resolvent at a fixed
positive parameter. The generator is represented by its graph. -/
structure GeneratorResolvent (P : Time → V →L[ℝ] V) (c : ℝ) where
  map : V →L[ℝ] V
  hasValue (y : V) : HasGeneratorValue P (map y) (c • map y - y)
  recover {f g : V} : HasGeneratorValue P f g → map (c • f - g) = f

private def shiftMap (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) :
    (V × V) →L[ℝ] V :=
  c • ContinuousLinearMap.fst ℝ V V - ContinuousLinearMap.snd ℝ V V

private theorem shiftMap_apply (c : ℝ) (v : V × V) :
    shiftMap V c v = c • v.1 - v.2 := rfl

private def restrictedGeneratorGraph (P : Time → V →L[ℝ] V) (C : Submodule ℝ V) :
    Submodule ℝ (V × V) :=
  C.comap (LinearMap.fst ℝ V V) ⊓ generatorGraph P

private def shiftRange (P : Time → V →L[ℝ] V) (C : Submodule ℝ V) (c : ℝ) : Submodule ℝ V :=
  (restrictedGeneratorGraph P C).map (shiftMap V c).toLinearMap

private theorem mem_shiftRange {P : Time → V →L[ℝ] V} {C : Submodule ℝ V} {c : ℝ} {y : V} :
    y ∈ shiftRange P C c ↔ ∃ f ∈ C, ∃ g, HasGeneratorValue P f g ∧ c • f - g = y := by
  constructor
  · rintro ⟨⟨f,g⟩, hf, hy⟩
    exact ⟨f, hf.1, g, hf.2, hy⟩
  · rintro ⟨f, hf, g, hgen, rfl⟩
    exact ⟨(f,g), ⟨hf, hgen⟩, rfl⟩

/-- A bounded resolvent with both inverse identities gives a closed generator graph. -/
theorem GeneratorResolvent.isClosed_graph {P : Time → V →L[ℝ] V} {c : ℝ}
    (R : GeneratorResolvent P c) : IsClosed (generatorGraph P : Set (V × V)) := by
  have he : (generatorGraph P : Set (V × V)) = {v | R.map (shiftMap V c v) = v.1} := by
    ext v
    change HasGeneratorValue P v.1 v.2 ↔ R.map (c • v.1 - v.2) = v.1
    constructor
    · exact R.recover
    · intro h
      have hval := R.hasValue (c • v.1 - v.2)
      rw [h, sub_sub_cancel] at hval
      exact hval
  rw [he]
  exact isClosed_eq (R.map.continuous.comp (shiftMap V c).continuous) continuous_fst

private theorem IsGeneratorCore.dense_shiftRange {P : Time → V →L[ℝ] V} {C : Submodule ℝ V} {c : ℝ}
    (hC : IsGeneratorCore P C) (R : GeneratorResolvent P c) :
    Dense (shiftRange P C c : Set V) := by
  intro y
  let v := (R.map y, c • R.map y - y)
  have hv : v ∈ closure (restrictedGeneratorGraph P C : Set (V × V)) := by
    change v ∈ closure ({v | v.1 ∈ C} ∩ (generatorGraph P : Set (V × V)))
    rw [hC.2]
    exact R.hasValue y
  have h := mem_closure_image (shiftMap V c).continuous.continuousAt hv
  have hy : shiftMap V c v = y := by rw [shiftMap_apply]; exact sub_sub_cancel _ _
  rw [hy] at h
  exact h

/-- A generator core also gives a dense family of resolvent arguments. -/
theorem IsGeneratorCore.dense_resolventTests {P : Time → V →L[ℝ] V} {C : Submodule ℝ V} {c : ℝ}
    (hC : IsGeneratorCore P C) (R : GeneratorResolvent P c) :
    Dense {y | R.map y ∈ C} :=
  (hC.dense_shiftRange R).mono fun y hy => by
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_shiftRange.mp hy
    rw [Set.mem_ofPred_eq, R.recover hg]
    exact hf

private theorem GeneratorResolvent.isGeneratorCore_of_dense_shiftRange
    {P : Time → V →L[ℝ] V} {C : Submodule ℝ V} {c : ℝ}
    (R : GeneratorResolvent P c) (hDom : C ≤ generatorDomain P)
    (hD : Dense (shiftRange P C c : Set V)) : IsGeneratorCore P C := by
  refine ⟨hDom, ?_⟩
  change closure (restrictedGeneratorGraph P C : Set (V × V)) =
    (generatorGraph P : Set (V × V))
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ h => h.2) R.isClosed_graph
  · rintro ⟨f,g⟩ hf
    let y := c • f - g
    let F (u : V) := (R.map u, c • R.map u - u)
    have hF : Continuous F := R.map.continuous.prodMk
      ((R.map.continuous.const_smul c).sub continuous_id)
    have hFy : F y = (f,g) := by
      change (R.map (c • f - g), c • R.map (c • f - g) - (c • f - g)) = _
      rw [R.recover hf, sub_sub_cancel]
    have h := mem_closure_image hF.continuousAt (hD y)
    rw [hFy] at h
    apply closure_mono _ h
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_shiftRange.mp hu
    have hEq : F (c • v - w) = (v,w) := by
      change (R.map (c • v - w), c • R.map (c • v - w) - (c • v - w)) = _
      rw [R.recover hw, sub_sub_cancel]
    rw [hEq]
    exact ⟨hv, hw⟩

/-- With a bounded generator resolvent, a subspace of the generator domain is
a core exactly when its shifted generator values are dense. -/
theorem GeneratorResolvent.isGeneratorCore_iff_dense_shiftedValues
    {P : Time → V →L[ℝ] V} {C : Submodule ℝ V} {c : ℝ}
    (R : GeneratorResolvent P c) (hDom : C ≤ generatorDomain P) :
    IsGeneratorCore P C ↔
      Dense {y : V | ∃ f ∈ C, ∃ g, HasGeneratorValue P f g ∧ c • f - g = y} := by
  have hr : (shiftRange P C c : Set V) =
      {y : V | ∃ f ∈ C, ∃ g, HasGeneratorValue P f g ∧ c • f - g = y} := by
    ext y
    exact mem_shiftRange
  rw [← hr]
  exact ⟨fun h => h.dense_shiftRange R, R.isGeneratorCore_of_dense_shiftRange hDom⟩

variable {U : ℕ → Type*} [∀ n, NormedAddCommGroup (U n)] [∀ n, NormedSpace ℝ (U n)]

/-- The span of the linked finite cores in (30). -/
def linkedCore (J : ∀ n, U n →L[ℝ] V) (C : ∀ n, Submodule ℝ (U n)) : Submodule ℝ V :=
  Submodule.span ℝ {f | ∃ n u, u ∈ C n ∧ f = J n u}

/-- Dense link tests and finite cores yield the boundary core, using the
shifted range criterion at one common resolvent parameter. -/
theorem isGeneratorCore_linkedCore_of_resolvents
    (P : ∀ n, Time → U n →L[ℝ] U n) (Q : Time → V →L[ℝ] V)
    (J : ∀ n, U n →L[ℝ] V) (C : ∀ n, Submodule ℝ (U n))
    (hJ : ∀ n t, (Q t).comp (J n) = (J n).comp (P n t))
    (hD : Dense (Submodule.span ℝ {f | ∃ n u, f = J n u} : Set V))
    (hC : ∀ n, IsGeneratorCore (P n) (C n))
    {c : ℝ} (R : GeneratorResolvent Q c) (Rn : ∀ n, GeneratorResolvent (P n) c) :
    IsGeneratorCore Q (linkedCore J C) := by
  have hDom : linkedCore J C ≤ generatorDomain Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, u, hu, rfl⟩
    obtain ⟨v, hv⟩ := mem_generatorDomain_iff.mp ((hC n).1 hu)
    exact mem_generatorDomain_iff.mpr ⟨J n v, hv.intertwine (J n) (hJ n)⟩
  apply R.isGeneratorCore_of_dense_shiftRange hDom
  let D := shiftRange Q (linkedCore J C) c
  have hspan : Submodule.span ℝ {f | ∃ n u, f = J n u} ≤ D.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, u, rfl⟩
    rw [Submodule.topologicalClosure_coe]
    have hu := (hC n).dense_shiftRange (Rn n) u
    have hc := mem_closure_image (J n).continuous.continuousAt hu
    apply closure_mono _ hc
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_shiftRange.mp hv
    apply mem_shiftRange.mpr
    refine ⟨J n f, Submodule.subset_span ⟨n, f, hf, rfl⟩, J n g,
      hg.intertwine (J n) (hJ n), ?_⟩
    rw [map_sub, map_smul]
  intro v
  have hv := hD v
  exact (closure_minimal hspan D.isClosed_topologicalClosure) hv

end ISDE
