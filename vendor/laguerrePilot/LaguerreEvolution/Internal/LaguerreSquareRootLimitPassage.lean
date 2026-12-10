module

public import LaguerreEvolution.Internal.RegularizedLaguerreNonnegativeSDE
public import LaguerreEvolution.Internal.JacobiSquareRootLimitPassage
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

lemma laguerreItoDiffusion_clipped_bound (R : ℝ) (hR : 0 ≤ R) (x : ℝ) : ‖laguerreItoDiffusion (laguerreClip R x)‖ ≤ 2 * Real.sqrt R := by
  rw [← laguerreNoiseRegularization_zero_scale]
  exact laguerreNoiseRegularization_bound R 0 hR le_rfl x

lemma laguerreNoiseRegularization_tendsto_zero_scale
    {ι : Type*} {l : Filter ι} (R : ℝ) (ε x : ι → ℝ) (x₀ : ℝ)
    (hε : Tendsto ε l (𝓝 0)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun k => laguerreNoiseRegularization R (ε k) (x k)) l
      (𝓝 (laguerreItoDiffusion (laguerreClip R x₀))) := by
  have hq := (((laguerreClip_lipschitz R).continuous.tendsto x₀).comp hx).add hε
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
    ((Real.continuous_sqrt.tendsto _ |>.comp hq).sub
      (Real.continuous_sqrt.tendsto _ |>.comp hε))
  simpa only [Function.comp_def,laguerreNoiseRegularization,add_zero,Real.sqrt_zero,sub_zero,
    laguerreItoDiffusion] using h

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_square_root_limit_fixed_time_residual
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (n : ℕ) (d θ R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (i : Fin n)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 ≤ ε k) (hεlim : Tendsto ε atTop (𝓝 0))
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (S : ℝ≥0)
    (hXI : ∀ k, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => laguerreNoiseRegularization R (ε k) (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (X k r.toNNReal ω) i)
        =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (G : predictableL2Closure ℱ P)
    (hG : (G.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip R (Y t ω i))) S) :
    (fun ω => Y S ω i-Y 0 ω i-
      ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)
      =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G := by
  choose H hH hHI using hXI
  let K := fun k t ω => laguerreNoiseRegularization R (ε k) (X k t ω i)
  have hKl : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => K k t ω) atTop
      (𝓝 (laguerreItoDiffusion (laguerreClip R (Y t ω i)))) := by
    filter_upwards [hlim] with ω hl t
    exact laguerreNoiseRegularization_tendsto_zero_scale R ε (fun k => X k t ω i)
      (Y t ω i) hεlim (((continuous_apply i).tendsto _).comp (hl t))
  have hconv := ito_terminal_dominated_tendstoInMeasure hB ℱ hBa hind K
    (fun t ω => laguerreItoDiffusion (laguerreClip R (Y t ω i))) (⟨2 * Real.sqrt R, by positivity⟩ : ℝ≥0) S H G hH hG
    (fun k => Eventually.of_forall fun ω t => laguerreNoiseRegularization_bound R (ε k) hR (hε k) _) hKl
  let C := Real.toNNReal (2 * |θ| * (|d| / 2 + 2 * n * R ^ 2 / δ ^ 2))
  have hbound (z : Fin n → ℝ) : ‖laguerreDriftRegularization n d θ R δ z i‖ ≤ (C : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact laguerreDriftRegularization_bound n d θ R δ hR hδ z i
  have hd := bounded_global_vector_drift_integrals_tendsto n
    (fun z => laguerreDriftRegularization n d θ R δ z i)
    ((continuous_apply i).comp (laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).continuous) C hbound X Y hXc hlim
  have hp : ∀ᵐ ω ∂P, Tendsto (fun k => itoTerminalIsometry hB ℱ hBa hind (H k) ω) atTop
      (𝓝 (Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)) := by
    filter_upwards [hlim,hd,ae_all_iff.mpr hHI] with ω hl hdω hi
    have hS := ((continuous_apply i).tendsto _).comp (hl S)
    have h0 := ((continuous_apply i).tendsto _).comp (hl 0)
    exact ((hS.sub h0).sub (hdω S)).congr' (Eventually.of_forall fun k => hi k)
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun k => (Lp.memLp _).aestronglyMeasurable) hp) hconv

end LaguerreGeneral.Internal
