module

public import GLNSpde.Finite.MatrixGLTrace
public import GLNSpde.Finite.KilledLogConstruction

/-! Bundling an actual raw finite Brownian vector on a measurable full
trace retains the whole original-filtration future-independence contract.
This is the precise interface to the checked strict canonical strong law. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Stochastic
namespace GLNSpde
open Draft



theorem matrix_rawBrownian_exists_pathFamily {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time mΩ) (B : Fin n → Time → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hBa : ∀ i, StronglyAdapted F (B i))
    (hpath : iIndepFun (fun i ω t => B i t ω) P)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (F s) P) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      ∃ C : Fin n → G → Path ℝ,
        isBrownianFamily (P.comap (Subtype.val : G → Ω)) (traceFiltration F G) C ∧
          ∀ i (ω : G) t, C i ω t = B i t ω := by
  obtain ⟨G,hG,hfull,hprops⟩ := exists_measurable_full_set
    (ae_all_iff.mpr fun i => (hB i).cont)
  haveI : IsProbabilityMeasure (P.comap (Subtype.val : G → Ω)) :=
    fullMeasureTrace_probability G hG hfull
  have hMP := fullMeasureTrace_inclusion P G hG hfull
  let C : Fin n → G → Path ℝ := fun i ω => ⟨fun t => B i t ω,hprops ω ω.property i⟩
  have hm (i : Fin n) (t : Time) : Measurable (B i t) :=
    ((hBa i t).mono (F.le t)).measurable
  have hC (i : Fin n) : Measurable (C i) := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (hm i t).comp measurable_subtype_coe
  have hBt (i : Fin n) : IsBrownianReal (fun t ω => C i ω t) (P.comap Subtype.val) :=
    ⟨traceProcess_isPreBrownian (hB i).toIsPreBrownianReal G hG hfull,
      Filter.Eventually.of_forall fun ω => hprops ω ω.property i⟩
  have hBind : iIndepFun C (P.comap Subtype.val) := by
    apply iIndepFun_continuousPaths_of_raw
    exact iIndepFun_pullback _ hMP _ (fun i => Measurable.of_eval fun t => hm i t) hpath
  have hinc (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω i => C i ω t-C i ω s) inferInstance)
        (traceFiltration F G s) (P.comap Subtype.val) := by
    have hp := independence_pullback Subtype.val hMP _ _
      (Measurable.of_eval fun i => (hm i t).sub (hm i s)).comap_le (F.le s) (hind s t hst)
    simpa only [traceFiltration_apply,MeasurableSpace.comap_comp,C,
      Function.comp_def,ContinuousMap.coe_mk,Pi.sub_apply] using hp
  refine ⟨G,hG,hfull,C,?_,fun _ _ _ => rfl⟩
  apply isBrownianFamily_of_raw (traceFiltration F G) C hC hBind hBt _ hinc
  intro i t
  exact (hBa i t).measurable.comp (comap_measurable Subtype.val)

end GLNSpde
