module

public import LaguerrePolyaEvolutions.Statements
public import GLNSpde.Stochastic.PathCylinderExt
import Mathlib.Data.Finset.Max
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The path-law uniqueness step of Proposition 3.5 and Theorem 1.2.
The Markov identities are hypotheses on the original filtrations of the two realisations. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory TopologicalSpace
open GLNSpde.Draft

namespace LaguerrePolyaEvolutions

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
variable {Ω Ω' : Type} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']

/-- The terminal distribution on each event in the original past is the
transition kernel applied to the current distribution on that event. -/
def OriginalFiltrationMarkovTerminals (K : Time → Time → Kernel S S)
    (P : Measure Ω) (F : Filtration Time mΩ) (X : Ω → Path S) : Prop :=
  ∀ s t : Time, s < t → ∀ {A : Set Ω}, MeasurableSet[F s] A →
    (P.restrict A).map (fun ω => X ω t) =
      ((P.restrict A).map (fun ω => X ω s)).bind (K s t)

/-- The real-valued indicator test identity on each event in the original past. -/
def OriginalFiltrationMarkovTests (K : Time → Time → Kernel S S)
    (P : Measure Ω) (F : Filtration Time mΩ) (X : Ω → Path S) : Prop :=
  ∀ s t : Time, s < t → ∀ {A : Set Ω}, MeasurableSet[F s] A →
    ∀ {B : Set S}, MeasurableSet B →
      P.real ((fun ω => X ω t) ⁻¹' B ∩ A) = ∫ ω in A, (K s t (X ω s)).real B ∂P

/-- The deterministic-time Markov conditional expectation on the original
filtration for every bounded Borel real function. -/
def OriginalFiltrationMarkov (K : Time → Time → Kernel S S)
    (P : Measure Ω) (F : Filtration Time mΩ) (X : Ω → Path S) : Prop :=
  ∀ s t : Time, s < t → ∀ f : S → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    condExp (F s) P (fun ω => f (X ω t)) =ᵐ[P] fun ω => ∫ y, f y ∂K s t (X ω s)

theorem OriginalFiltrationMarkov.toTests {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration Time mΩ} {X : Ω → Path S} {K : Time → Time → Kernel S S}
    (h : OriginalFiltrationMarkov K P F X) (hX : Adapted F (fun t ω => X ω t)) :
    OriginalFiltrationMarkovTests K P F X := by
  intro s t hst A hA B hB
  have hm : Measurable (fun ω => X ω t) := (hX t).mono (F.le t) le_rfl
  have hf : Measurable (B.indicator (1 : S → ℝ)) := measurable_const.indicator hB
  have hb (x : S) : |B.indicator (1 : S → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ B <;> simp [hx]
  have hi : Integrable (fun ω => B.indicator (1 : S → ℝ) (X ω t)) P :=
    (integrable_const (1 : ℝ)).mono' (hf.comp hm).aestronglyMeasurable
      (ae_of_all _ fun ω => hb (X ω t))
  have hc := h s t hst _ hf ⟨1, hb⟩
  have he := (setIntegral_condExp (F.le s) hi hA).symm.trans
    (integral_congr_ae (ae_restrict_of_ae hc))
  have hpre : (fun ω => B.indicator (1 : S → ℝ) (X ω t)) =
      ((fun ω => X ω t) ⁻¹' B).indicator 1 := by
    funext ω
    exact (indicator_comp_right (fun ω => X ω t) (s := B) (g := (1 : S → ℝ)) (x := ω)).symm
  simpa only [hpre, integral_indicator_one hB,
    integral_indicator_one (hm hB), measureReal_restrict_apply (hm hB)] using he

theorem OriginalFiltrationMarkovTests.toTerminals {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration Time mΩ} {X : Ω → Path S} {K : Time → Time → Kernel S S}
    (h : OriginalFiltrationMarkovTests K P F X) (hX : Adapted F (fun t ω => X ω t))
    (hK : ∀ s t, s < t → IsMarkovKernel (K s t)) : OriginalFiltrationMarkovTerminals K P F X := by
  intro s t hst A hA
  let : IsMarkovKernel (K s t) := hK s t hst
  have hm (r : Time) : Measurable (fun ω => X ω r) := (hX r).mono (F.le r) le_rfl
  have hκ : Measurable (fun ω => K s t (X ω s)) := (K s t).measurable.comp (hm s)
  ext B hB
  rw [← measureReal_eq_measureReal_iff, map_measureReal_apply (hm t) hB,
    measureReal_restrict_apply (hm t hB), h s t hst hA hB, measureReal_def,
    Measure.bind_map (hm s).aemeasurable (K s t).aemeasurable,
    Measure.bind_apply hB hκ.aemeasurable]
  exact integral_toReal (((K s t).measurable_coe hB).comp (hm s)).aemeasurable
    (ae_of_all _ fun ω => measure_lt_top (K s t (X ω s)) B)

private def pathRectangleEvent (X : Ω → Path S) (ts : Finset Time) (A : Time → Set S) : Set Ω :=
  {ω | ∀ t ∈ ts, X ω t ∈ A t}

omit [MeasurableSpace S] mΩ in
@[simp] private theorem pathRectangleEvent_empty (X : Ω → Path S) (A : Time → Set S) :
    pathRectangleEvent X ∅ A = univ := by
  ext ω
  simp [pathRectangleEvent]

private theorem measurableSet_pathRectangleEvent {F : Filtration Time mΩ} {X : Ω → Path S}
    (hX : Adapted F (fun t ω => X ω t)) (ts : Finset Time) (A : Time → Set S)
    (hA : ∀ t, MeasurableSet (A t)) {s : Time} (hs : ∀ t ∈ ts, t ≤ s) :
    MeasurableSet[F s] (pathRectangleEvent X ts A) := by
  have he : pathRectangleEvent X ts A = ⋂ t ∈ ts, (fun ω => X ω t) ⁻¹' A t := by
    ext ω
    simp [pathRectangleEvent]
  rw [he]
  exact MeasurableSet.biInter ts.countable_toSet fun t ht =>
    ((hX t).mono (F.mono (hs t ht)) le_rfl) (hA t)

private theorem map_restrict_pathRectangleEvent_insert (P : Measure Ω) {X : Ω → Path S}
    (ts : Finset Time) {s : Time} (A : Time → Set S) (hA : MeasurableSet (A s))
    (hX : Measurable (fun ω => X ω s)) :
    (P.restrict (pathRectangleEvent X (insert s ts) A)).map (fun ω => X ω s) =
      ((P.restrict (pathRectangleEvent X ts A)).map (fun ω => X ω s)).restrict (A s) := by
  have he : pathRectangleEvent X (insert s ts) A =
      (fun ω => X ω s) ⁻¹' A s ∩ pathRectangleEvent X ts A := by
    ext ω
    simp [pathRectangleEvent]
  rw [he, Measure.restrict_map hX hA, Measure.restrict_restrict (hX hA)]

variable [BorelSpace S] [SecondCountableTopology S] [PseudoMetrizableSpace S]

/-- Equality of the initial laws and the original-filtration terminal identities
with a common transition kernel family imply equality on compact-open path space. -/
theorem pathLaw_eq_of_originalFiltrationMarkovTerminals
    {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'} [IsFiniteMeasure P']
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {X : Ω → Path S} {X' : Ω' → Path S}
    (hX : Adapted F (fun t ω => X ω t)) (hX' : Adapted F' (fun t ω => X' ω t))
    {K : Time → Time → Kernel S S}
    (hP : OriginalFiltrationMarkovTerminals K P F X)
    (hP' : OriginalFiltrationMarkovTerminals K P' F' X')
    (h₀ : P.map (fun ω => X ω 0) = P'.map (fun ω => X' ω 0)) : P.map X = P'.map X' := by
  have hm (t : Time) : Measurable (fun ω => X ω t) := (hX t).mono (F.le t) le_rfl
  have hm' (t : Time) : Measurable (fun ω => X' ω t) := (hX' t).mono (F'.le t) le_rfl
  have hstep {s t : Time} (hst : s ≤ t) {A : Set Ω} {A' : Set Ω'}
      (hA : MeasurableSet[F s] A) (hA' : MeasurableSet[F' s] A')
      (he : (P.restrict A).map (fun ω => X ω s) = (P'.restrict A').map (fun ω => X' ω s)) :
      (P.restrict A).map (fun ω => X ω t) = (P'.restrict A').map (fun ω => X' ω t) := by
    rcases hst.lt_or_eq with hst | rfl
    · rw [hP s t hst hA, hP' s t hst hA', he]
    · exact he
  have hfinite (ts : Finset Time) (A : Time → Set S) (hA : ∀ t, MeasurableSet (A t)) :
      ∀ s : Time, (∀ t ∈ ts, t ≤ s) →
        (P.restrict (pathRectangleEvent X ts A)).map (fun ω => X ω s) =
          (P'.restrict (pathRectangleEvent X' ts A)).map (fun ω => X' ω s) := by
    induction ts using Finset.induction_on_max with
    | empty =>
      intro s _
      simpa only [pathRectangleEvent_empty, Measure.restrict_univ] using
        hstep (zero_le : (0 : Time) ≤ s) MeasurableSet.univ MeasurableSet.univ
          (by simpa only [Measure.restrict_univ] using h₀)
    | insert t ts ht ih =>
      intro s hs
      have hle (r : Time) (hr : r ∈ insert t ts) : r ≤ t := by
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact le_rfl
        · exact (ht r hr).le
      apply hstep (hs t (Finset.mem_insert_self _ _))
        (measurableSet_pathRectangleEvent hX _ A hA hle)
        (measurableSet_pathRectangleEvent hX' _ A hA hle)
      rw [map_restrict_pathRectangleEvent_insert P ts A (hA t) (hm t),
        map_restrict_pathRectangleEvent_insert P' ts A (hA t) (hm' t),
        ih t (fun r hr => (ht r hr).le)]
  have hpath : Measurable X := ContinuousMap.measurable_iff_eval.mpr hm
  have hpath' : Measurable X' := ContinuousMap.measurable_iff_eval.mpr hm'
  apply GLNSpde.pathMeasure_ext_of_finset_rectangles
  intro ts A hA
  let s := ts.sup id
  have hs : ∀ t ∈ ts, t ≤ s := fun _ ht => Finset.le_sup (f := id) ht
  have hC : MeasurableSet {p : Path S | ∀ t ∈ ts, p t ∈ A t} := by
    have he : {p : Path S | ∀ t ∈ ts, p t ∈ A t} =
        ⋂ t ∈ ts, (fun p : Path S => p t) ⁻¹' A t := by
      ext p
      simp
    rw [he]
    exact MeasurableSet.biInter ts.countable_toSet fun t _ =>
      ContinuousMap.measurable_eval t (hA t)
  rw [Measure.map_apply hpath hC, Measure.map_apply hpath' hC]
  change P (pathRectangleEvent X ts A) = P' (pathRectangleEvent X' ts A)
  have he := congrArg (fun μ : Measure S => μ univ) (hfinite ts A hA s hs)
  simpa only [Measure.map_apply (hm s) MeasurableSet.univ,
    Measure.map_apply (hm' s) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    using he

/-- Two continuous adapted processes with a common initial law and common
bounded Borel Markov conditional expectations on their original filtrations
have the same law on compact-open path space. -/
theorem pathLaw_eq_of_originalFiltrationMarkov
    {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'} [IsFiniteMeasure P']
    {F : Filtration Time mΩ} {F' : Filtration Time mΩ'} {X : Ω → Path S} {X' : Ω' → Path S}
    (hX : Adapted F (fun t ω => X ω t)) (hX' : Adapted F' (fun t ω => X' ω t))
    {K : Time → Time → Kernel S S} (hK : ∀ s t, s < t → IsMarkovKernel (K s t))
    (hP : OriginalFiltrationMarkov K P F X) (hP' : OriginalFiltrationMarkov K P' F' X')
    (h₀ : P.map (fun ω => X ω 0) = P'.map (fun ω => X' ω 0)) : P.map X = P'.map X' :=
  pathLaw_eq_of_originalFiltrationMarkovTerminals hX hX'
    ((hP.toTests hX).toTerminals hX hK) ((hP'.toTests hX').toTerminals hX' hK) h₀

/-- The uniqueness clause for `AdmitsLaw` follows once all its weak
realisations satisfy the common terminal identity on their original filtrations. -/
theorem admitsLaw_unique_of_originalFiltrationMarkovTerminals
    {value : S → Entire} {L : Drift} {Q : Entire → ℂ → ℂ → ℂ} {g : S}
    {K : Time → Time → Kernel S S}
    (hMarkov : ∀ {Λ : Type} [mΛ : MeasurableSpace Λ]
      (P : ProbabilityMeasure Λ) (F : Filtration Time mΛ) (X : Λ → Path S),
      WeakSolution value L Q P F X → (∀ᵐ ω ∂(P : Measure Λ), X ω 0 = g) →
        OriginalFiltrationMarkovTerminals K (P : Measure Λ) F X)
    {μ ν : PathLaw S} (hμ : AdmitsLaw value L Q g μ) (hν : AdmitsLaw value L Q g ν) : μ = ν := by
  rcases hμ with ⟨Ω₁, m₁, P, F, X, hX, h₀, hμ⟩
  rcases hν with ⟨Ω₂, m₂, P', F', X', hX', h₀', hν⟩
  let : MeasurableSpace Ω₁ := m₁
  let : MeasurableSpace Ω₂ := m₂
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hμ, ← hν]
  apply pathLaw_eq_of_originalFiltrationMarkovTerminals (K := K)
  · intro t
    rw [BorelSpace.measurable_eq (α := S)]
    exact hX.2.2.1 t
  · intro t
    rw [BorelSpace.measurable_eq (α := S)]
    exact hX'.2.2.1 t
  · exact hMarkov P F X hX h₀
  · exact hMarkov P' F' X' hX' h₀'
  · calc
      (P : Measure Ω₁).map (fun ω => X ω 0) = Measure.dirac g := by
        rw [Measure.map_congr h₀, Measure.map_const, measure_univ, one_smul]
      _ = (P' : Measure Ω₂).map (fun ω => X' ω 0) := by
        rw [Measure.map_congr h₀', Measure.map_const, measure_univ, one_smul]

end LaguerrePolyaEvolutions
