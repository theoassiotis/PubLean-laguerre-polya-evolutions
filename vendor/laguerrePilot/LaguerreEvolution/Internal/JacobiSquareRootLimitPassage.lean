module

public import LaguerreEvolution.Internal.RegularizedJacobiContinuousLimit
public import LaguerreEvolution.Internal.DominatedItoTerminalLimit
public import LaguerreEvolution.Internal.CoupledPicardGlobalEquation
public import LaguerreEvolution.Internal.ItoQuadraticEnergy
import Mathlib.Tactic

/-! Actual bounded coefficient and integral passage to the square-root noise.
The drift cutoff remains fixed and positive throughout these results. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma jacobiItoDiffusion_global_bound (x : ℝ) : ‖jacobiItoDiffusion x‖ ≤ 1 := by
  rw [← jacobiNoiseRegularization_zero_scale]
  exact jacobiNoiseRegularization_bound 0 le_rfl x

lemma jacobiNoiseRegularization_tendsto_zero_scale
    {ι : Type*} {l : Filter ι} (ε x : ι → ℝ) (x₀ : ℝ)
    (hε : Tendsto ε l (𝓝 0)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun k => jacobiNoiseRegularization (ε k) (x k)) l
      (𝓝 (jacobiItoDiffusion x₀)) := by
  have hq := ((jacobiClippedVariance_lipschitz.continuous.tendsto x₀).comp hx).add hε
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
    ((Real.continuous_sqrt.tendsto _ |>.comp hq).sub
      (Real.continuous_sqrt.tendsto _ |>.comp hε))
  simpa only [Function.comp_def,jacobiNoiseRegularization,add_zero,Real.sqrt_zero,sub_zero,
    ← jacobiItoDiffusion_eq_clipped] using h

lemma bounded_global_vector_drift_integrals_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (b : (Fin n → ℝ) → ℝ) (hb : Continuous b)
    (C : ℝ≥0) (hbound : ∀ z, ‖b z‖ ≤ (C : ℝ))
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) :
    ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
      Tendsto (fun k => ∫ r in Ioc (0 : ℝ) (S : ℝ), b (X k r.toNNReal ω)) atTop
        (𝓝 (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω))) := by
  filter_upwards [ae_all_iff.mpr hc,hlim] with ω hcω hl S
  apply tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ))
    (fun k => ((hb.comp (hcω k)).comp continuous_real_toNNReal).aestronglyMeasurable)
    (integrable_const _)
  · exact fun _ => Eventually.of_forall fun _ => hbound _
  · exact Eventually.of_forall fun r => (hb.tendsto _).comp (hl r.toNNReal)

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_square_root_limit_fixed_time_residual
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (n : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ) (i : Fin n)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 ≤ ε k) (hεlim : Tendsto ε atTop (𝓝 0))
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (S : ℝ≥0)
    (hXI : ∀ k, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => jacobiNoiseRegularization (ε k) (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (X k r.toNNReal ω) i)
        =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (G : predictableL2Closure ℱ P)
    (hG : (G.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S) :
    (fun ω => Y S ω i-Y 0 ω i-
      ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (Y r.toNNReal ω) i)
      =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G := by
  choose H hH hHI using hXI
  let K := fun k t ω => jacobiNoiseRegularization (ε k) (X k t ω i)
  have hKl : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => K k t ω) atTop
      (𝓝 (jacobiItoDiffusion (Y t ω i))) := by
    filter_upwards [hlim] with ω hl t
    exact jacobiNoiseRegularization_tendsto_zero_scale ε (fun k => X k t ω i)
      (Y t ω i) hεlim (((continuous_apply i).tendsto _).comp (hl t))
  have hconv := ito_terminal_dominated_tendstoInMeasure hB ℱ hBa hind K
    (fun t ω => jacobiItoDiffusion (Y t ω i)) 1 S H G hH hG
    (fun k => Eventually.of_forall fun ω t => jacobiNoiseRegularization_bound (ε k) (hε k) _) hKl
  let C := Real.toNNReal (2 * |θ| * (|a|+|a+b|+2*n/δ^2))
  have hbound (z : Fin n → ℝ) : ‖jacobiDriftRegularization n a b θ δ z i‖ ≤ (C : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact jacobiDriftRegularization_bound n a b θ δ hδ z i
  have hd := bounded_global_vector_drift_integrals_tendsto n
    (fun z => jacobiDriftRegularization n a b θ δ z i)
    (jacobiDriftRegularization_lipschitz n a b θ δ hδ i).continuous C hbound X Y hXc hlim
  have hp : ∀ᵐ ω ∂P, Tendsto (fun k => itoTerminalIsometry hB ℱ hBa hind (H k) ω) atTop
      (𝓝 (Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (Y r.toNNReal ω) i)) := by
    filter_upwards [hlim,hd,ae_all_iff.mpr hHI] with ω hl hdω hi
    have hS := ((continuous_apply i).tendsto _).comp (hl S)
    have h0 := ((continuous_apply i).tendsto _).comp (hl 0)
    exact ((hS.sub h0).sub (hdω S)).congr' (Eventually.of_forall fun k => hi k)
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun k => (Lp.memLp _).aestronglyMeasurable) hp) hconv

end LaguerreGeneral.Internal
