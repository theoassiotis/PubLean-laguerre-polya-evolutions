module

public import LaguerreEvolution.Internal.LaguerreCoordinateEquationAfterEntrance
public import LaguerreEvolution.Internal.NEWLaguerreCoordinateCompactTest
import Mathlib.Tactic

/-! Actual source-limit coordinate equation from the proved compact coordinate
provider, actual finite-energy test Itô, and explicit drift L1 down to zero. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_coordinate_equation_of_source_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P,Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P,∀ t,∀ i, 0 ≤ X k t ω i)
    (hsep : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω))
    (ha : ∀ k i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X k r.toNNReal ω) i) volume s t)
    (hXI : ∀ k i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreItoDrift n d θ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Y t ω i)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hYsep : ∀ᵐ ω ∂P, ∀ t, 0 < t → Function.Injective (Y t ω))
    (J : ℝ≥0 → Ω → Fin n → ℝ)
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hL1 : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, ∀ i : Fin n, IntegrableOn
      (fun u : ℝ => laguerreItoDrift n d θ (Y u.toNNReal ω) i) (Ioc (0 : ℝ) (S : ℝ))) :
    ∀ᵐ ω ∂P, ∀ t i,
      Y t ω i=Y 0 ω i+J t ω i+
        ∫ u in Ioc (0 : ℝ) (t : ℝ), laguerreItoDrift n d θ (Y u.toNNReal ω) i := by
  let δ := fun k : ℕ => 1/((k : ℝ)+1)
  let R := fun m : ℕ => (m : ℝ)+1
  let f := fun m k i => laguerreCoordinateCompactTest n (δ k) (R m) i
  let g := fun m k i => laguerreCoordinateCompactGenerator n d θ (δ k) (R m) i
  have hδ (k) : 0 < δ k := by dsimp only [δ]; positivity
  have hR (m) : 0 ≤ R m := by dsimp only [R]; positivity
  apply laguerre_coordinate_equation_of_localized_tests n d θ B hB ℱ hBa hind
    Y J hYa hYc hY hYsep hJc hJI f g
    (fun m k i => laguerreCoordinateCompactTest_contDiff n (δ k) (R m) i)
    (fun m k i => laguerreCoordinateCompactGenerator_continuous n d θ (δ k) (R m) (hδ k) (hR m) i)
    _ _ hL1
  · intro m k i z hz ht hgap
    have htR : laguerreTrace n z ≤ R m := ht.trans (by dsimp only [R]; linarith)
    have hj := laguerreCoordinateCompactTest_coordinate_jets n (δ k) (R m) (hδ k) i z hz htR hgap
    exact ⟨hj.1,hj.2.1,
      laguerreCoordinateCompactGenerator_eq_drift_of_separated n d θ (δ k) (R m) (hδ k) i z hz htR hgap⟩
  · intro m k i
    obtain ⟨C₁,C₂,Cσ,CΓ,h₁,h₂,hσ,hΓ⟩ :=
      laguerreCoordinateCompactTest_global_bounds n d θ (δ k) (R m) (hδ k) (hR m) i
    obtain ⟨I,hI,_hM,_hMc,_hM2,hF⟩ := laguerre_continuous_test_ito_of_source_limit
      n d θ B hB ℱ hBa hind hcross hjoint X hXa hXc hX hsep ha hXI
      Y hYa hYc hY hlim (f m k i) (laguerreCoordinateCompactTest_contDiff n (δ k) (R m) i)
      C₁ C₂ h₁ h₂ (g m k i)
      (laguerreCoordinateCompactGenerator_continuous n d θ (δ k) (R m) (hδ k) (hR m) i)
      (fun z _hz hn => (laguerreCoordinateCompactGenerator_eq_source_rate n d θ (δ k) (R m) (hδ k) i z hn).symm)
      Cσ CΓ (fun z _hz j => hσ z j) (fun z _hz => hΓ z)
    exact ⟨I,fun j => ⟨(hI j).2.2.1,(hI j).2.2.2.2⟩,hF⟩

end LaguerreGeneral.Internal
