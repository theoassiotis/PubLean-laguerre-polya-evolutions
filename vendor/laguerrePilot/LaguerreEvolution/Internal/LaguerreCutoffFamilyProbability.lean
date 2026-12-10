module

public import LaguerreEvolution.Internal.LaguerreCollisionScales
public import LaguerreEvolution.Internal.LaguerreTraceSquareRoot
import Mathlib.Tactic

/-! Summable actual gap/trace exit estimates for the simultaneous spatial and
gap cutoff schedule. These consume the solution's own original-driver classes. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_family_bad_probability_geometric
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ S₀ κ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (hS₀ : 0 ≤ S₀) (hκ : 0 < κ) (k : ℕ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (hXI : ∀ i t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X t ω i))) t ∧
      (fun ω => X t ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (t : ℝ), laguerreDriftRegularization n d θ
          (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) (X r.toNNReal ω) i)
        =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hgap0 : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → κ ≤ |X 0 ω i-X 0 ω j|)
    (hinit : ∀ᵐ ω ∂P, laguerreTrace n (X 0 ω) = S₀) (T : ℝ≥0) :
    P.real (closedPrefixEvent
        (fun t ω => jacobiGapSensor n (laguerreGapScale S₀ κ k) (X t ω)) T ∪
      closedPrefixEvent (fun t ω => laguerreSpatialScale S₀ k-laguerreTrace n (X t ω)) T) ≤
      ((1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)+
        2*(S₀+laguerreTraceDimension n d θ*(T : ℝ)))*(1/2 : ℝ)^k := by
  let R := laguerreSpatialScale S₀ k
  let η := laguerreGapScale S₀ κ k
  let K : ℝ := (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)
  let A := S₀+laguerreTraceDimension n d θ*(T : ℝ)
  have hθ0 : 0 ≤ θ := by linarith only [hθ]
  have hR : 0 < R := laguerreSpatialScale_pos S₀ hS₀ k
  have hη : 0 < η := laguerreGapScale_pos S₀ κ k
  have hA : 0 ≤ A := add_nonneg hS₀
    (mul_nonneg (laguerreTraceDimension_nonneg n d θ hd hθ0) T.coe_nonneg)
  have h₀R : S₀ ≤ R := (laguerreSpatialScale_initial_lt S₀ hS₀ k).le
  have hhalf : η/2 ≤ η := by linarith only [hη]
  have htail : A/R ≤ A*(1/2 : ℝ)^k := laguerreSpatialScale_tail_bound S₀ A hS₀ hA k
  have hratio : (K*(Real.log R-Real.log κ))/(Real.log R-Real.log η) ≤ K*(1/2 : ℝ)^k := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (laguerreGapScale_log_ratio S₀ κ hS₀ k) (by dsimp only [K]; positivity)
  have hgap := laguerre_cutoff_gap_probability_bound n d θ R (η/2) (η/2) η κ hd hθ
    (half_pos hη) (half_pos hη) hhalf hhalf
    (laguerreGapScale_lt_radius S₀ κ hS₀ k) (laguerreGapScale_le_initial_gap S₀ κ hS₀ hκ k)
    B hB ℱ hBa hind hcross hjoint X hXa hXc hX hXI hgap0 S₀ hinit h₀R T
  have htrace := laguerre_sqrt_cutoff_trace_exit_bound n d θ R (η/2) hd hθ0 hR.le
    (half_pos hη) B hB ℱ hBa hind X hXa hXc hX hXI S₀ hinit R hR h₀R T
  have hgap' : P.real (closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T) ≤
      (K+A)*(1/2 : ℝ)^k := by
    exact hgap.trans ((add_le_add hratio htail).trans_eq (by ring))
  have htrace' := htrace.trans htail
  exact (measureReal_union_le _ _).trans ((add_le_add hgap' htrace').trans_eq (by
    change (K+A)*(1/2 : ℝ)^k+A*(1/2 : ℝ)^k=(K+2*A)*(1/2 : ℝ)^k
    ring))

end LaguerreGeneral.Internal
