module

public import LaguerreEvolution.Internal.LaguerreSquareRootCutoffSDE
public import LaguerreEvolution.Internal.LaguerreCutoffFamilyProbability
public import LaguerreEvolution.Internal.JacobiCollisionScale
import Mathlib.Tactic

/-! Actual simultaneous spatial/gap cutoff solutions and summable bad-prefix
events. Their eventual equality is supplied by stopped same-driver uniqueness. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_laguerre_collision_cutoff_family
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (d θ S₀ κ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (hS₀ : 0 ≤ S₀) (hκ : 0 < κ)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξnonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ ξ ω i)
    (hξtrace : ∀ᵐ ω ∂P, laguerreTrace n (ξ ω) = S₀)
    (hξgap : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → κ ≤ |ξ ω i-ξ ω j|) :
    ∃ X J : ℕ → ℝ≥0 → Ω → Fin n → ℝ,
      (∀ k, StronglyAdapted ℱ (X k) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧ (X k 0 =ᵐ[P] ξ) ∧
        (∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J k t ω)) ∧
        (∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k t ω i))) S ∧
          (fun ω => J k S ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ᵐ ω ∂P, ∀ S i, X k S ω i = ξ ω i+
          (∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ
            (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) (X k r.toNNReal ω) i)+J k S ω i) ∧
        ∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k t ω i))) S ∧
          (fun ω => X k S ω i-X k 0 ω i-
            ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ
              (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) (X k r.toNNReal ω) i)
            =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ k (T : ℝ≥0), P.real (closedPrefixEvent
          (fun t ω => jacobiGapSensor n (laguerreGapScale S₀ κ k) (X k t ω)) T ∪
        closedPrefixEvent (fun t ω => laguerreSpatialScale S₀ k-laguerreTrace n (X k t ω)) T) ≤
        ((1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)+
          2*(S₀+laguerreTraceDimension n d θ*(T : ℝ)))*(1/2 : ℝ)^k) ∧
      ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
        0 < laguerreTraceGapSensor n (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k) (X k t ω) := by
  have hξ2 (i : Fin n) : MemLp (fun ω => ξ ω i) 2 P := by
    apply MemLp.of_bound ((((continuous_apply i).comp_stronglyMeasurable hξa).mono (ℱ.le 0)).aestronglyMeasurable) S₀
    filter_upwards [hξnonneg,hξtrace] with ω hn ht
    rw [Real.norm_eq_abs,abs_of_nonneg (hn i)]
    exact (laguerreTrace_coordinate_le n (ξ ω) hn i).trans_eq ht
  have hθ0 : 0 ≤ θ := by linarith only [hθ]
  choose X J hsol using fun k : ℕ => exists_laguerre_square_root_cutoff_sde
    n B hB ℱ hBa hind d θ (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2)
    hd hθ0 (laguerreSpatialScale_pos S₀ hS₀ k).le (half_pos (laguerreGapScale_pos S₀ κ k))
    ξ hξa hξ2 hξnonneg
  have hdata (k : ℕ) : StronglyAdapted ℱ (X k) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧ (X k 0 =ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => J k t ω)) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k t ω i))) S ∧
        (fun ω => J k S ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ᵐ ω ∂P, ∀ S i, X k S ω i = ξ ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ
          (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) (X k r.toNNReal ω) i)+J k S ω i) ∧
      ∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreItoDiffusion (laguerreClip (laguerreSpatialScale S₀ k) (X k t ω i))) S ∧
        (fun ω => X k S ω i-X k 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ
            (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k/2) (X k r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    rcases hsol k with ⟨hXa,hXc,_hX2,hX0,hX,_hJa,hJc,hcoord,hrec,hXI,_hd,_hcap⟩
    exact ⟨hXa,hXc,hX0,hX,hJc,(fun i S => (hcoord i).2.2.1 S),hrec,hXI⟩
  have hprob (k : ℕ) (T : ℝ≥0) := laguerre_cutoff_family_bad_probability_geometric
    n d θ S₀ κ hd hθ hS₀ hκ k B hB ℱ hBa hind hcross hjoint (X k)
    (hdata k).1 (hdata k).2.1 (hdata k).2.2.2.1 (hdata k).2.2.2.2.2.2.2
    (by
      filter_upwards [(hdata k).2.2.1,hξgap] with ω hz hg
      simpa only [hz] using hg)
    (by
      filter_upwards [(hdata k).2.2.1,hξtrace] with ω hz ht
      simpa only [hz] using ht) T
  refine ⟨X,J,hdata,hprob,?_⟩
  have hDim : 0 ≤ laguerreTraceDimension n d θ := laguerreTraceDimension_nonneg n d θ hd hθ0
  have hgood (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      0 < laguerreTraceGapSensor n (laguerreSpatialScale S₀ k) (laguerreGapScale S₀ κ k) (X k t ω) := by
    have hbc := ae_eventually_notMem_of_half_probability
      (fun k => closedPrefixEvent (fun t ω => jacobiGapSensor n (laguerreGapScale S₀ κ k) (X k t ω)) (m : ℝ≥0) ∪
        closedPrefixEvent (fun t ω => laguerreSpatialScale S₀ k-laguerreTrace n (X k t ω)) (m : ℝ≥0))
      _ (by positivity) (fun k => hprob k m)
    filter_upwards [hbc,ae_all_iff.mpr (fun k => (hdata k).2.1)] with ω hb hc
    filter_upwards [hb] with k hk t ht
    apply lt_min
    · apply lt_of_not_ge
      intro hbad
      exact hk (Or.inl ((closedPrefixEvent_iff _ (m : ℝ≥0) ω
        ((jacobiGapSensor_continuous n _).comp (hc k))).mpr ⟨t,ht,hbad⟩))
    · apply lt_of_not_ge
      intro hbad
      exact hk (Or.inr ((closedPrefixEvent_iff _ (m : ℝ≥0) ω
        (continuous_const.sub ((laguerreTrace_continuous n).comp (hc k)))).mpr ⟨t,ht,hbad⟩))
  exact ae_all_iff.mpr hgood

end LaguerreGeneral.Internal
