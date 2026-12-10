module

public import GLNSpde.Finite.LogBrownianBridgeVector
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Exact deterministic-window conditional Brownian bridge laws, before
conditioning on avoidance, for Proposition 2.13. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde
open Draft

/-- Independence identifies the actual regular conditional law as a
constant kernel, on the entire endpoint measure. -/
theorem condDistrib_eq_const_of_indep {Ω E A : Type} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → A}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P) :
    condDistrib Y X P =ᵐ[P.map X] Kernel.const E (P.map Y) := by
  apply condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY.aemeasurable
  rw [Measure.compProd_const]
  exact hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

/-- Conditional expectations of arbitrary bounded measurable reconstructions
follow from the actual independent-factor conditional law. -/
theorem condExp_reconstruction_of_indep {Ω E A : Type} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → A}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (f : E × A → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ q, ‖f q‖ ≤ C) :
    P[fun ω => f (X ω, Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω => ∫ a, f (X ω, a) ∂P.map Y := by
  have hi : Integrable f (P.map (fun ω => (X ω, Y ω))) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  have h := condExp_prod_ae_eq_integral_condDistrib' hX hY.aemeasurable hi
  have hc := condDistrib_eq_const_of_indep hX hY hind
  filter_upwards [h, ae_of_ae_map hX.aemeasurable hc] with ω hω hcω
  rw [hcω, Kernel.const_apply] at hω
  exact hω

/-- The actual centered compact-open bridge has its unconditional law under
the regular conditional distribution given the Brownian endpoint. -/
theorem brownianBridgeResidualPath_condDistrib {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B)
    {T : Time} (hT : T ≠ 0) :
    condDistrib (brownianBridgeResidualPath T B) (fun ω => B ω T) P =ᵐ[P.map (fun ω => B ω T)]
      Kernel.const ℝ (P.map (brownianBridgeResidualPath T B)) :=
  condDistrib_eq_const_of_indep ((ContinuousMap.measurable_eval T).comp hBm)
    (measurable_brownianBridgeResidualPath T hBm) (brownianBridgeResidualPath_indep_endpoint hB hT).symm

/-- Reconstruct a clipped path from its centered bridge and endpoint. -/
def brownianBridgeReconstruction (T : Time) (q : ℝ × Path ℝ) : Path ℝ :=
  ⟨fun u => q.2 u + ((min u T : Time) : ℝ) / (T : ℝ) * q.1,
    q.2.continuous.add (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).mul
      continuous_const)⟩

theorem measurable_brownianBridgeReconstruction (T : Time) :
    Measurable (brownianBridgeReconstruction T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ((ContinuousMap.measurable_eval u).comp measurable_snd).add (measurable_const.mul measurable_fst)

/-- The reconstruction agrees at every time with the original Brownian path
clipped at the actual conditioning horizon. -/
theorem brownianBridgeReconstruction_apply {Ω : Type} (T : Time) (B : Ω → Path ℝ)
    (ω : Ω) (u : Time) :
    brownianBridgeReconstruction T (B ω T, brownianBridgeResidualPath T B ω) u = B ω (min u T) := by
  change B ω (min u T) - _ + _ = _
  exact sub_add_cancel _ _

/-- The full-window conditional bridge formula for every bounded measurable
continuous-path test. The whole centered bridge is integrated independently
of the actual endpoint. -/
theorem brownianPath_condExp_bridge {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B)
    {T : Time} (hT : T ≠ 0) (f : Path ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
    P[fun ω => f (brownianBridgeReconstruction T (B ω T, brownianBridgeResidualPath T B ω)) |
      MeasurableSpace.comap (fun ω => B ω T) inferInstance] =ᵐ[P]
      fun ω => ∫ p, f (brownianBridgeReconstruction T (B ω T, p))
        ∂P.map (brownianBridgeResidualPath T B) :=
  condExp_reconstruction_of_indep ((ContinuousMap.measurable_eval T).comp hBm)
    (measurable_brownianBridgeResidualPath T hBm) (brownianBridgeResidualPath_indep_endpoint hB hT).symm
    (fun q => f (brownianBridgeReconstruction T q))
    (hf.comp (measurable_brownianBridgeReconstruction T)) C (fun _q => hC _)

/-- Conditioning the full finite Brownian family on its terminal row leaves
independent centered bridges, with their exact product marginal law. -/
theorem brownianBridgeVectorPath_condDistrib {ι Ω : Type} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → Ω → Path ℝ} (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P)
    (hpaths : iIndepFun B P) (hBm : ∀ i, Measurable (B i)) {T : Time} (hT : T ≠ 0) :
    condDistrib (fun ω i => brownianBridgeResidualPath T (B i) ω) (fun ω i => B i ω T) P
      =ᵐ[P.map (fun ω i => B i ω T)]
        Kernel.const (ι → ℝ) (Measure.pi (fun i => P.map (brownianBridgeResidualPath T (B i)))) := by
  have hE : Measurable (fun ω i => B i ω T) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval T).comp (hBm i)
  have hR : Measurable (fun ω i => brownianBridgeResidualPath T (B i) ω) :=
    Measurable.of_eval fun i => measurable_brownianBridgeResidualPath T (hBm i)
  have h := condDistrib_eq_const_of_indep hE hR (brownianBridgeVectorPath_indep_endpoint hB hpaths hT).symm
  have hmap := (brownianBridgeVectorPath_independent hpaths T).map_fun_eq_pi_map
    (fun i => (measurable_brownianBridgeResidualPath T (hBm i)).aemeasurable)
  rwa [hmap] at h

end GLNSpde
