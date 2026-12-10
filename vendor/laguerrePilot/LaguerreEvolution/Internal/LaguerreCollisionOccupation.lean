module

public import LaguerreEvolution.Internal.LaguerreEndpointCollisionOccupation
public import LaguerreEvolution.Internal.LaguerreInteriorCollisionOccupation
import Mathlib.Tactic

/-! Zero collision occupation on the very same chosen weak Laguerre path limit,
combining actual strict-source positive collision Fatou and zero-cluster estimates. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_limit_collision_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1 / 2 : ℝ) ≤ θ)
    (X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ m, StronglyAdapted ℱ (X m))
    (hXc : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t => X m t ω))
    (hXcube : ∀ m, ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ X m t ω i)
    (hXstrict : ∀ m, ∀ᵐ ω ∂P, ∀ t, StrictMono (X m t ω))
    (hWmart : ∀ m i, Martingale (fun t ω => W m t ω i) ℱ P)
    (hWH : ∀ m i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X m t ω i)) T ∧
      (fun ω => W m T ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ m, ∀ᵐ ω ∂P, ∀ t i, X m t ω i = X m 0 ω i + W m t ω i +
      ∫ u in Ioc (0 : ℝ) (t : ℝ), laguerreItoDrift n d θ (X m u.toNNReal ω) i)
    (A : ℝ≥0 → ℝ)
    (hTrace : ∀ m T, Integrable (fun ω => laguerreTrace n (X m T ω)) P ∧
      (∫ ω, laguerreTrace n (X m T ω) ∂P) ≤ A T)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYcube : ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Y t ω i)
    (hYorder : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun m => X m t ω) atTop (𝓝 (Y t ω))) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y t.toNNReal ω) := by
  have hpositive := laguerre_source_limit_positive_collision_occupation_zero n B hB ℱ hBa hind d θ hd hθ
    X W Y hXa hXc hXcube hXstrict hWmart hWH hEq A hTrace hconv
  have hzero (r k : ℕ) (h : r + k = n) (hr : 2 ≤ r) :
      ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ¬(endpointClusterSum r (fun i => Y t.toNNReal ω (Fin.cast h i)) = 0 ∧
          ∀ j : Fin k, 0 < Y t.toNNReal ω (Fin.cast h (Fin.natAdd r j))) := by
    subst n
    have hmean := laguerre_source_limit_endpoint_weighted_occupation_zero r k hr d θ hd hθ
      B hB ℱ hBa hind hcross hjoint X W Y hXa hXc hXcube hXstrict hWmart hWH hEq
      hYm hYc hYcube hconv A hTrace
    have hz := endpoint_cluster_occupation_zero_of_expected_weights P r k Y hYm hYc hmean
    filter_upwards [hz] with ω hω
    filter_upwards [hω] with t ht
    simpa only [Fin.cast_refl,Equiv.coe_refl,Function.comp_id,id_eq] using ht (Equiv.refl _)
  exact laguerre_collision_occupation_zero_of_endpoint_and_positive P n Y hYcube hYorder hpositive hzero

end LaguerreGeneral.Internal
