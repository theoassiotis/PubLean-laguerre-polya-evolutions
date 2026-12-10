module

public import GLNSpde.Draft.Processes
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.Metrizable.ContinuousMap

/-! Finite path measures are determined by measurable rectangles at
finitely many observation times in the compact-open path topology. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace GLNSpde

open Draft

theorem pathMeasure_ext_of_finset_rectangles {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [PseudoMetrizableSpace S]
    {P Q : Measure (Path S)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (ts : Finset Time) (A : Time → Set S), (∀ t, MeasurableSet (A t)) →
      P {p | ∀ t ∈ ts, p t ∈ A t} = Q {p | ∀ t ∈ ts, p t ∈ A t}) : P = Q := by
  let V (p : Path S) (t : Time) := p t
  have hV : Measurable V := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have hπ : IsPiSystem (squareCylinders (fun _ : Time => {A : Set S | MeasurableSet A})) :=
    isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => MeasurableSet.univ)
  have huniv : P univ = Q univ := by
    simpa using h ∅ (fun _ => (univ : Set S)) (fun _ => MeasurableSet.univ)
  have hEq : P.map V = Q.map V := by
    apply ext_of_generate_finite _ generateFrom_squareCylinders.symm hπ
    · rintro A ⟨ts, U, hU, rfl⟩
      have hU' (t : Time) : MeasurableSet (U t) := mem_univ_pi.mp hU t
      have hs : MeasurableSet ((ts : Set Time).pi U) := MeasurableSet.pi
        (Finset.countable_toSet ts) (fun t _ => hU' t)
      rw [Measure.map_apply hV hs, Measure.map_apply hV hs]
      exact h ts U hU'
    · simpa only [Measure.map_apply hV MeasurableSet.univ, preimage_univ] using huniv
  apply Measure.ext
  intro A hA
  have hC : (inferInstance : MeasurableSpace (Path S)) = MeasurableSpace.comap V MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, V]
  have hA' : MeasurableSet[MeasurableSpace.comap V MeasurableSpace.pi] A := hC ▸ hA
  obtain ⟨B, hB, rfl⟩ := hA'
  rw [← Measure.map_apply hV hB, hEq, Measure.map_apply hV hB]

end GLNSpde
