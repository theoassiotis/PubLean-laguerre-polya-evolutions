module

public import GLNSpde.Draft.Processes
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

/-! On a continuous path space, bounded continuous tests of the past
prefix determine the entire canonical-filtration martingale identity. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace GLNSpde

open Draft

variable {S : Type} [TopologicalSpace S]

/-- Restrict a path to the compact initial time interval. -/
def pathPrefix (s : Time) (p : Path S) : C(Iic s, S) :=
  p.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem continuous_pathPrefix (s : Time) : Continuous (pathPrefix (S := S) s) :=
  ContinuousMap.continuous_precomp _

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [PseudoMetrizableSpace S]

private instance compactTimePrefix (s : Time) : CompactSpace (Iic s) := by
  apply isCompact_iff_compactSpace.mp
  rw [← Icc_bot]
  exact isCompact_Icc

theorem pathFiltration_eq_comap_pathPrefix (s : Time) :
    (pathFiltration (S := S) s) = (borel C(Iic s, S)).comap (pathPrefix s) := by
  rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  change (⨆ r : Iic s, (‹MeasurableSpace S›).comap (fun p : Path S => p r.val)) = _
  simp only [MeasurableSpace.comap_comp, Function.comp_def]
  rw [BorelSpace.measurable_eq (α := S)]
  rfl

private theorem pathPrefix_test_stronglyMeasurable (s : Time) (g : C(Iic s, S) →ᵇ ℝ) :
    StronglyMeasurable[pathFiltration s] (fun p : Path S => g (pathPrefix s p)) := by
  apply Measurable.stronglyMeasurable
  rw [pathFiltration_eq_comap_pathPrefix]
  exact g.continuous.measurable.comp (comap_measurable _)

theorem Martingale.integral_mul_pathPrefix_eq {P : Measure (Path S)} [IsFiniteMeasure P]
    {Y : Process (Path S) ℝ} (hY : Martingale Y pathFiltration P) {s t : Time} (hst : s ≤ t)
    (g : C(Iic s, S) →ᵇ ℝ) :
    (∫ p, g (pathPrefix s p) * Y s p ∂P) = ∫ p, g (pathPrefix s p) * Y t p ∂P := by
  let f (p : Path S) := g (pathPrefix s p)
  have hf := pathPrefix_test_stronglyMeasurable s g
  have hft : Integrable (f * Y t) P := (hY.integrable t).bdd_mul
    ((hf.mono (pathFiltration.le s)).aestronglyMeasurable)
    (ae_of_all _ fun p => g.norm_coe_le_norm (pathPrefix s p))
  have hpull := condExp_mul_of_stronglyMeasurable_left hf hft (hY.integrable t)
  have he : P[f * Y t | pathFiltration s] =ᵐ[P] f * Y s :=
    hpull.trans ((hY.condExp_ae_eq hst).mono fun _ h => congrArg (f _ * ·) h)
  calc
    _ = ∫ p, P[f * Y t | pathFiltration s] p ∂P := (integral_congr_ae he).symm
    _ = _ := integral_condExp (pathFiltration.le s)

/-- Bounded continuous tests of a measurable observation determine the
weighted integrals on its entire measurable past. -/
theorem setIntegral_eq_of_continuous_tests {Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] {P : Measure Ω} [IsFiniteMeasure P]
    {V : Ω → E} (hV : Measurable V) {Y Z : Ω → ℝ} (hY : Measurable Y) (hZ : Measurable Z)
    (C : ℝ) (hbound : ∀ ω, ‖Y ω‖ ≤ C ∧ ‖Z ω‖ ≤ C)
    (hTests : ∀ (g : E →ᵇ ℝ),
      (∫ ω, g (V ω) * Y ω ∂P) = ∫ ω, g (V ω) * Z ω ∂P)
    (A : Set E) (hA : MeasurableSet A) :
    (∫ ω in V ⁻¹' A, Y ω ∂P) = ∫ ω in V ⁻¹' A, Z ω ∂P := by
  let w (U : Ω → ℝ) (ω : Ω) := (U ω + C).toNNReal
  let Q (U : Ω → ℝ) : Measure Ω := P.withDensity (fun ω => w U ω)
  have hw (U : Ω → ℝ) (hU : Measurable U) : Measurable (w U) := (hU.add_const C).real_toNNReal
  have hc (U : Ω → ℝ) (hb : ∀ ω, ‖U ω‖ ≤ C) (ω : Ω) : (w U ω : ℝ) = U ω + C := by
    apply Real.coe_toNNReal
    have h := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb ω)).1
    linarith
  have hfinite (U : Ω → ℝ) (hb : ∀ ω, ‖U ω‖ ≤ C) : IsFiniteMeasure (Q U) := by
    constructor
    rw [show Q U = P.withDensity (fun ω => w U ω) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle (ω : Ω) : (w U ω : ℝ≥0∞) ≤ ENNReal.ofReal (2 * C) := by
      rw [← ENNReal.ofReal_coe_nnreal, hc U hb]
      have h := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb ω)).2
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (lintegral_mono hle).trans_lt (by simp [lintegral_const, ENNReal.mul_lt_top])
  let _ : IsFiniteMeasure (Q Y) := hfinite Y (fun ω => (hbound ω).1)
  let _ : IsFiniteMeasure (Q Z) := hfinite Z (fun ω => (hbound ω).2)
  have hmap (U : Ω → ℝ) (hU : Measurable U) (hb : ∀ ω, ‖U ω‖ ≤ C)
      (g : E → ℝ) (hg : Measurable g) :
      (∫ v, g v ∂(Q U).map V) = ∫ ω, g (V ω) * (U ω + C) ∂P := by
    rw [integral_map hV.aemeasurable hg.aestronglyMeasurable]
    rw [show Q U = P.withDensity (fun ω => w U ω) from rfl,
      integral_withDensity_eq_integral_smul (hw U hU)]
    simp_rw [NNReal.smul_def, hc U hb, smul_eq_mul, mul_comm (U _ + C)]
  have hme : (Q Y).map V = (Q Z).map V := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [hmap Y hY (fun ω => (hbound ω).1) g g.continuous.measurable,
      hmap Z hZ (fun ω => (hbound ω).2) g g.continuous.measurable]
    have hg := g.continuous.measurable.comp hV
    have hgb (ω : Ω) : ‖g (V ω)‖ ≤ ‖g‖ := g.norm_coe_le_norm _
    have hI (U : Ω → ℝ) (hU : Measurable U) (hb : ∀ ω, ‖U ω‖ ≤ C) :
        Integrable (fun ω => g (V ω) * U ω) P :=
      ((integrable_const C).mono' hU.aestronglyMeasurable (ae_of_all _ hb)).bdd_mul
        hg.aestronglyMeasurable (ae_of_all _ hgb)
    have hIc : Integrable (fun ω => g (V ω) * C) P :=
      (integrable_const C).bdd_mul hg.aestronglyMeasurable (ae_of_all _ hgb)
    simp_rw [mul_add]
    rw [integral_add (hI Y hY (fun ω => (hbound ω).1)) hIc,
      integral_add (hI Z hZ (fun ω => (hbound ω).2)) hIc, hTests g]
  let g : E → ℝ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  have h := congrArg (fun ν : Measure E => ∫ v, g v ∂ν) hme
  change (∫ v, g v ∂(Q Y).map V) = ∫ v, g v ∂(Q Z).map V at h
  rw [hmap Y hY (fun ω => (hbound ω).1) g hg, hmap Z hZ (fun ω => (hbound ω).2) g hg] at h
  have hid (U : Ω → ℝ) (ω : Ω) :
      g (V ω) * (U ω + C) = (V ⁻¹' A).indicator (fun ω => U ω + C) ω := by
    by_cases hω : V ω ∈ A <;> simp [g, hω]
  simp_rw [hid, integral_indicator (hV hA)] at h
  have hI (U : Ω → ℝ) (hU : Measurable U) (hb : ∀ ω, ‖U ω‖ ≤ C) :
      IntegrableOn U (V ⁻¹' A) P :=
    ((integrable_const C).mono' hU.aestronglyMeasurable (ae_of_all _ hb)).integrableOn
  rw [integral_add (hI Y hY (fun ω => (hbound ω).1)) (integrable_const _),
    integral_add (hI Z hZ (fun ω => (hbound ω).2)) (integrable_const _)] at h
  exact add_right_cancel h

theorem martingale_of_continuous_pathPrefix_tests {P : Measure (Path S)} [IsFiniteMeasure P]
    {Y : Process (Path S) ℝ} (ha : StronglyAdapted pathFiltration Y) (C : ℝ)
    (hC : ∀ t p, ‖Y t p‖ ≤ C)
    (hTests : ∀ s t, s ≤ t → ∀ (g : C(Iic s, S) →ᵇ ℝ),
      (∫ p, g (pathPrefix s p) * Y s p ∂P) = ∫ p, g (pathPrefix s p) * Y t p ∂P) :
    Martingale Y pathFiltration P := by
  have hm (t : Time) : Measurable (Y t) := ((ha t).mono (pathFiltration.le t)).measurable
  have hi (t : Time) : Integrable (Y t) P :=
    (integrable_const C).mono' (hm t).aestronglyMeasurable (ae_of_all _ <| hC t)
  refine ⟨ha, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm⟩
  intro A hA _
  rw [pathFiltration_eq_comap_pathPrefix] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  exact setIntegral_eq_of_continuous_tests (continuous_pathPrefix s).measurable (hm s) (hm t) C
    (fun p => ⟨hC s p, hC t p⟩) (hTests s t hst) B hB

end GLNSpde
