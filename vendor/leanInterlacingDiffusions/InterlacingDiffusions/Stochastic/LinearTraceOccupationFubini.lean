module

public import InterlacingDiffusions.Stochastic.LinearTraceOccupation
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Actual Fubini consequence of zero stopped occupation. The conclusion is
Lebesgue-almost every time, never an arbitrary fixed-time boundary claim. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic
namespace LinearTraceOccupation

lemma exists_joint_measurable_continuous_modification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Z : ℝ≥0 → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (Z t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) :
    ∃ W : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous (fun t => W t ω)) ∧ StronglyMeasurable (Function.uncurry W) ∧
      ∀ᵐ ω ∂P, ∀ t, W t ω = Z t ω := by
  classical
  obtain ⟨N,hNsub,hNm,hNmeas⟩ := exists_measurable_superset P {ω | ¬Continuous (fun t => Z t ω)}
  have hNzero : P N = 0 := hNmeas.trans (ae_iff.mp hc)
  let W := fun t ω => if ω ∈ N then 0 else Z t ω
  have hWc (ω : Ω) : Continuous (fun t => W t ω) := by
    by_cases hω : ω ∈ N
    · simpa only [W, ite_eq_left hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · have hh : Continuous (fun t => Z t ω) := by
        by_contra hbad
        exact hω (hNsub hbad)
      simpa only [W, ite_eq_right hω] using hh
  have hWm (t : ℝ≥0) : StronglyMeasurable (W t) :=
    stronglyMeasurable_const.piecewise hNm (hm t)
  refine ⟨W,hWc,stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hWc hWm,?_⟩
  filter_upwards [show ∀ᵐ ω ∂P, ω ∉ N from ae_iff.mpr (by simpa using hNzero)] with ω hω t
  simp only [W, ite_eq_right hω]

/-- Genuine Fubini, after deriving a jointly measurable continuous modification
from the given actual measurable continuous process. -/
lemma ae_time_ae_ne_zero_of_pathwise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (Z : ℝ≥0 → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (Z t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (ρ : Ω → ℝ≥0) (hρ : Measurable ρ) (T : ℝ≥0)
    (hpath : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)), Z r.toNNReal ω ≠ 0) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ᵐ ω ∂P, r ≤ (ρ ω : ℝ) → Z r.toNNReal ω ≠ 0 := by
  obtain ⟨W,hWc,hWm,hWZ⟩ := exists_joint_measurable_continuous_modification Z hm hc
  have hpath' : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      r ≤ (ρ ω : ℝ) → W r.toNNReal ω ≠ 0 := by
    filter_upwards [hpath,hWZ] with ω hp he
    have hh := (ae_restrict_iff' measurableSet_Ioc).mp hp
    filter_upwards [hh.filter_mono (ae_restrict_le), ae_restrict_mem measurableSet_Ioc] with r hr hrt
    intro hrρ
    rw [he]
    exact hr ⟨hrt.1,hrρ⟩
  have hle : MeasurableSet {q : Ω × ℝ | q.2 ≤ (ρ q.1 : ℝ)} :=
    measurableSet_le measurable_snd ((measurable_coe_nnreal_real.comp hρ).comp measurable_fst)
  have hz : Measurable (fun q : Ω × ℝ => W q.2.toNNReal q.1) :=
    hWm.measurable.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hzero : MeasurableSet {q : Ω × ℝ | W q.2.toNNReal q.1 = 0} :=
    measurableSet_eq_fun hz measurable_const
  have hs : MeasurableSet {q : Ω × ℝ | q.2 ≤ (ρ q.1 : ℝ) → W q.2.toNNReal q.1 ≠ 0} := by
    convert hle.compl.union hzero.compl using 1
    ext q
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  have hh := (Measure.ae_ae_comm hs).mp hpath'
  filter_upwards [hh] with r hr
  filter_upwards [hr,hWZ] with ω hp he
  intro hrρ
  rw [← he]
  exact hp hrρ

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The genuine marginal consequence is restricted to Lebesgue-a.e. time. -/
theorem ae_time_ae_trace_ne_zero (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime S.filtration (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ι → ℝ≥0) (R D V : ℝ≥0)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, ‖S.K t ω i‖ ≤ (C i : ℝ))
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |trace c d (S.X t ω)| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂P, (∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), |c i * S.a r.toNNReal ω i|) ≤ (D : ℝ))
    (hV : ∀ᵐ ω ∂P, (∑ i, |c i| * ((S.kL i ω (ρ ω) - S.kL i ω 0) +
      (S.kU i ω (ρ ω) - S.kU i ω 0))) ≤ (V : ℝ))

    (hpos : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, trace c d (S.X t ω) = 0 → 0 < quadratic c (S.K t ω)) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ᵐ ω ∂P, r ≤ (ρ ω : ℝ) → trace c d (S.X r.toNNReal ω) ≠ 0 := by
  have hm (t : ℝ≥0) : StronglyMeasurable (fun ω => trace c d (S.X t ω)) :=
    ((traceCLM c).continuous.comp_stronglyMeasurable ((S.hXa t).mono (S.filtration.le t))).sub stronglyMeasurable_const
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => trace c d (S.X t ω)) :=
    S.hXc.mono fun ω hω => ((traceCLM c).continuous.comp hω).sub continuous_const
  have hρm : Measurable ρ := by
    simpa only [Function.comp_def, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
      WithTop.measurable_untopA.comp hρ.measurable'
  exact ae_time_ae_ne_zero_of_pathwise _ hm hc ρ hρm T
    (ae_trace_ne_zero S c d ρ hρ T hT C R D V hK hR hD hV hpos)

/-- The corresponding marginal face probability vanishes only for a.e. time. -/
theorem ae_time_face_probability_zero (S : Data (ι := ι) mΩ P)
    (c : ι → ℝ) (d : ℝ) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime S.filtration (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) (C : ι → ℝ≥0) (R D V : ℝ≥0)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, ‖S.K t ω i‖ ≤ (C i : ℝ))
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, |trace c d (S.X t ω)| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂P, (∑ i, ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), |c i * S.a r.toNNReal ω i|) ≤ (D : ℝ))
    (hV : ∀ᵐ ω ∂P, (∑ i, |c i| * ((S.kL i ω (ρ ω) - S.kL i ω 0) +
      (S.kU i ω (ρ ω) - S.kU i ω 0))) ≤ (V : ℝ))

    (hpos : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, trace c d (S.X t ω) = 0 → 0 < quadratic c (S.K t ω)) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      P {ω | r ≤ (ρ ω : ℝ) ∧ trace c d (S.X r.toNNReal ω) = 0} = 0 := by
  filter_upwards [ae_time_ae_trace_ne_zero S c d ρ hρ T hT C R D V hK hR hD hV hpos] with r hr
  have hh : ∀ᵐ ω ∂P, ¬(r ≤ (ρ ω : ℝ) ∧ trace c d (S.X r.toNNReal ω) = 0) :=
    hr.mono fun ω hω hbad => hω hbad.1 hbad.2
  simpa only [not_not] using ae_iff.mp hh

end LinearTraceOccupation
end InterlacingDiffusions.Stochastic
