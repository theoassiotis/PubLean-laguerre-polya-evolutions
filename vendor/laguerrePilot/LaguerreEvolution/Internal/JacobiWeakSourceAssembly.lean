module

public import LaguerreEvolution.Internal.JacobiCoordinateEquationAfterEntrance
public import LaguerreEvolution.Internal.JacobiSynchronousUniqueness
import Mathlib.Tactic

/-! Assembly of the actual weak-source equation and uniqueness contracts for a
fixed path limit and its fixed noise. Positive-time order is an explicit input. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma intervalIntegrable_of_nonnegative_Ioc_integrable
    (f : ℝ≥0 → ℝ)
    (hf : ∀ S : ℝ≥0, IntegrableOn (fun r : ℝ => f r.toNNReal) (Ioc (0 : ℝ) (S : ℝ))) :
    ∀ s t : ℝ, IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume s t := by
  have hzero (t : ℝ) : IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume 0 t := by
    by_cases ht : 0 ≤ t
    · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      simpa only [Real.coe_toNNReal t ht] using hf t.toNNReal
    · have ht' : t ≤ 0 := (lt_of_not_ge ht).le
      apply IntervalIntegrable.symm
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht').mpr
      have hh : IntegrableOn (fun _r : ℝ => f 0) (Ioc t 0) := integrableOn_const (hs := by simp)
      exact hh.congr_fun (fun r hr => by rw [Real.toNNReal_of_nonpos hr.2]) measurableSet_Ioc
  intro s t
  exact (hzero s).symm.trans (hzero t)

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_residual_terminal_of_equation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (a b θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (Y J : ℝ≥0 → Ω → Fin n → ℝ)
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ᵐ ω ∂P, ∀ t i, Y t ω i=Y 0 ω i+J t ω i+
      ∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i) :
    ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
  intro i S
  obtain ⟨H,hH,hJ⟩ := hJI i S
  refine ⟨H,hH,?_⟩
  filter_upwards [hEq,hJ] with ω he hj
  have hh := he S i
  linarith only [hh,hj]

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_weak_source_contract_of_positive_order {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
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
    (hX : ∀ k, ∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hsep : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω))
    (ha : ∀ k i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X k r.toNNReal ω) i) volume s t)
    (hXI : ∀ k i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYordered : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ orderedUnitCube n)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hYstrict : ∀ᵐ ω ∂P, ∀ t, 0 < t → StrictMono (Y t ω))
    (J : ℝ≥0 → Ω → Fin n → ℝ)
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hθ : 0 ≤ θ) (W : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hXstrict : ∀ k, ∀ᵐ ω ∂P, ∀ t, StrictMono (X k t ω))
    (hWmart : ∀ k i, Martingale (fun t ω => W k t ω i) ℱ P)
    (hWH : ∀ k i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
      (fun ω => W k S ω i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ k, ∀ᵐ ω ∂P, ∀ t i, X k t ω i=X k 0 ω i+W k t ω i+
      ∫ u in Ioc (0 : ℝ) (t : ℝ),jacobiItoDrift n a b θ (X k u.toNNReal ω) i)
    (hJa : StronglyAdapted ℱ J)
    (hJmart : ∀ i, Martingale (fun t ω => J t ω i) ℱ P)
    (hJ2 : ∀ i t, MemLp (fun ω => J t ω i) 2 P) :
    StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t, Y t ω ∈ orderedUnitCube n) ∧
    (∀ᵐ ω ∂P, ∀ t, 0 < t → StrictMono (Y t ω)) ∧
    StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
    (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
      (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
      ∀ S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
        (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
    (∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t) ∧
    (∀ᵐ ω ∂P, ∀ t i, Y t ω i=Y 0 ω i+J t ω i+
      ∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i) ∧
    (∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
    (∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω)) := by
  have hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1 :=
    hYordered.mono fun _ h t => (h t).2
  have hYsep : ∀ᵐ ω ∂P, ∀ t, 0 < t → Function.Injective (Y t ω) :=
    hYstrict.mono fun _ h t ht => (h t ht).injective
  have hL1 := (jacobi_source_limit_drift_integrable n B hB ℱ hBa hind a b θ hθ
    X W Y hXa hXc hX hXstrict hWmart hWH hEq hYc hYsep hlim).2
  have hYd (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t :=
    hL1.mono fun ω h => intervalIntegrable_of_nonnegative_Ioc_integrable
      (fun t => jacobiItoDrift n a b θ (Y t ω) i) (fun S => h S i)
  have hYeq := jacobi_coordinate_equation_of_source_limit n a b θ B hB ℱ hBa hind hcross hjoint
    X hXa hXc hX hsep ha hXI Y hYa hYc hY hlim hYsep J hJc hJI hL1
  have hYs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω) := by
    filter_upwards [hYsep] with ω hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hs _ (Real.toNNReal_pos.mpr hr)
  exact ⟨hYa,hYc,hYordered,hYstrict,hJa,hJc,fun i => ⟨hJmart i,hJ2 i,hJI i⟩,
    hYd,hYeq,jacobi_source_residual_terminal_of_equation n a b θ B hB ℱ hBa hind Y J hJI hYeq,hYs⟩

end LaguerreGeneral.Internal
