module

public import InterlacingDiffusions.Stochastic.C12IntegratedJoinedBlockMean
public import InterlacingDiffusions.Stochastic.C12CompactBlockContacts

/-! Literal equal and unequal signed backward block stopped means, on actual
joined prefixes with the original primal/dual coefficients. All scalar row
jet/PDE/CDF/symmetry and actual contact geometry inputs remain visible. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology NNReal BigOperators
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic
open Analysis

/-- Actual literal unequal-level backward block stopped mean. -/
theorem unequal_integrated_block_closed_exit_mean
    {Ω A : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (brownian : (Fin (n+1) ⊕ Fin n) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (brownian i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (brownian i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => brownian i t ω - brownian i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω - brownian i s ω) (fun ω => brownian j t ω - brownian j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω - brownian i s ω,brownian j t ω - brownian j s ω)) inferInstance) (ℱ s) P)
    (a drift ahat drifthat : ℝ → ℝ)
    (lower upper : Fin (n+1) → Ω → C(ℝ≥0, ℝ))
    (cutX : Fin (n+1) → Ω → ℝ≥0) (cutY : Fin n → Ω → ℝ≥0)
    (X : ∀ i, ReflectedPrefixEquation P (brownian (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
      (fun r => Real.sqrt (2*a r)) drift (lower i) (upper i) (cutX i))
    (Y : ∀ j, UnreflectedPrefixEquation P (brownian (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
      (fun r => Real.sqrt (2*ahat r)) drifthat (cutY j))
    (κ : Ω → ℝ≥0) (hκX : ∀ i, ∀ᵐ ω ∂P, κ ω ≤ cutX i ω)
    (hκY : ∀ j, ∀ᵐ ω ∂P, κ ω ≤ cutY j ω)
    (μ : Measure A) [IsFiniteMeasure μ]
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin (n+1) → ℝ) (yp : A → Fin n → ℝ)
    (D : (Fin (n+1) ⊕ Fin n) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i) (fun τ r => diffusionBlockRows (fun a b => if a.val ≤ b.val then 1 else 0) p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ)
    (hv : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A =>
      diffusionBlockRows (fun a b => if a.val ≤ b.val then 1 else 0) p F phat mhat (xp q.2) (yp q.2) i q.1.1 q.1.2 j) (D i ×ˢ univ))
    (hjt : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).time q.1.1 q.1.2) (D i ×ˢ univ))
    (hjx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).space q.1.1 q.1.2) (D i ×ˢ univ))
    (hjxx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).hessian q.1.1 q.1.2) (D i ×ˢ univ))
    (hPDE : ∀ z i j τ r, (τ,r) ∈ D i →
      (J z i j).time τ r = diffusionBlockRowCoefficient a ahat i r * (J z i j).hessian τ r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J z i j).space τ r 1)
    (f : A → ℝ) (hf : Continuous f)
    (C : Set (ℝ × ((Fin (n+1) ⊕ Fin n) → ℝ))) (hC : IsCompact C)
    (hCU : C ⊆ C12IntegratedBlock.domain D θ)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ((s : ℝ),Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)) ∈ C)
    (hcontactL : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = lower i ω s →
      ∃ j, (X i).path s ω = (Y j).path s ω)
    (hcontactU : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = upper i ω s →
      ∃ j, (X i).path s ω = (Y j).path s ω)
    (hapos : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i,
      0 ≤ diffusionBlockRowCoefficient a ahat i
        (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i))
    (hm : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j, mhat ((Y j).path s ω) ≠ 0)
    (hCDF : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j z k,
      HasDerivAt (fun r => F (θ-s) r (yp z k))
        (-phat (θ-s) (yp z k) ((Y j).path s ω)) ((Y j).path s ω))
    (hsym : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j z k,
      phat (θ-s) (yp z k) ((Y j).path s ω) * mhat (yp z k) =
        phat (θ-s) ((Y j).path s ω) (yp z k) * mhat ((Y j).path s ω))
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (N : (Fin (n+1) ⊕ Fin n) → ℝ≥0)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ‖diffusionBlockRowCoefficient (fun r => Real.sqrt (2*a r)) (fun r => Real.sqrt (2*ahat r)) i
        (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i)‖ ≤ (N i : ℝ)) :
    let Q : ℝ → ((Fin (n+1) ⊕ Fin n) → ℝ) → ℝ := fun s w =>
      ∫ z, f z * BlockFormula.unequalDensity (p (θ-s)) (F (θ-s)) (phat (θ-s)) mhat
        (fun i => w (.inl i)) (xp z) (fun j => w (.inr j)) (yp z) ∂μ
    Integrable (fun ω => Q (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      Q 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω))) P ∧
    (∫ ω, Q (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      Q 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω)) ∂P) = 0 :=
  joinedPrefix_integrated_block_closed_exit_mean brownian hB ℱ hBa hind hcross hjoint a drift ahat drifthat lower upper cutX cutY X Y κ hκX hκY
    μ (fun a b => if a.val ≤ b.val then 1 else 0) p F phat mhat xp yp D hD J θ hv hjt hjx hjxx hPDE f hf C hC hCU htrace
    hcontactL hcontactU hapos hm hCDF hsym q hqa hqc T t ht hcut N hnoise

/-- Actual literal equal-level backward block stopped mean. -/
theorem equal_integrated_block_closed_exit_mean
    {Ω A : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (brownian : (Fin n ⊕ Fin n) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (brownian i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (brownian i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => brownian i t ω - brownian i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω - brownian i s ω) (fun ω => brownian j t ω - brownian j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω - brownian i s ω,brownian j t ω - brownian j s ω)) inferInstance) (ℱ s) P)
    (a drift ahat drifthat : ℝ → ℝ)
    (lower upper : Fin n → Ω → C(ℝ≥0, ℝ))
    (cutX : Fin n → Ω → ℝ≥0) (cutY : Fin n → Ω → ℝ≥0)
    (X : ∀ i, ReflectedPrefixEquation P (brownian (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
      (fun r => Real.sqrt (2*a r)) drift (lower i) (upper i) (cutX i))
    (Y : ∀ j, UnreflectedPrefixEquation P (brownian (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
      (fun r => Real.sqrt (2*ahat r)) drifthat (cutY j))
    (κ : Ω → ℝ≥0) (hκX : ∀ i, ∀ᵐ ω ∂P, κ ω ≤ cutX i ω)
    (hκY : ∀ j, ∀ᵐ ω ∂P, κ ω ≤ cutY j ω)
    (μ : Measure A) [IsFiniteMeasure μ]
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin n → ℝ) (yp : A → Fin n → ℝ)
    (D : (Fin n ⊕ Fin n) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i) (fun τ r => diffusionBlockRows (fun a b => if a.val < b.val then 1 else 0) p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ)
    (hv : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A =>
      diffusionBlockRows (fun a b => if a.val < b.val then 1 else 0) p F phat mhat (xp q.2) (yp q.2) i q.1.1 q.1.2 j) (D i ×ˢ univ))
    (hjt : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).time q.1.1 q.1.2) (D i ×ˢ univ))
    (hjx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).space q.1.1 q.1.2) (D i ×ˢ univ))
    (hjxx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).hessian q.1.1 q.1.2) (D i ×ˢ univ))
    (hPDE : ∀ z i j τ r, (τ,r) ∈ D i →
      (J z i j).time τ r = diffusionBlockRowCoefficient a ahat i r * (J z i j).hessian τ r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J z i j).space τ r 1)
    (f : A → ℝ) (hf : Continuous f)
    (C : Set (ℝ × ((Fin n ⊕ Fin n) → ℝ))) (hC : IsCompact C)
    (hCU : C ⊆ C12IntegratedBlock.domain D θ)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ((s : ℝ),Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)) ∈ C)
    (hcontactL : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = lower i ω s →
      ∃ j, (X i).path s ω = (Y j).path s ω)
    (hcontactU : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = upper i ω s →
      ∃ j, (X i).path s ω = (Y j).path s ω)
    (hapos : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i,
      0 ≤ diffusionBlockRowCoefficient a ahat i
        (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i))
    (hm : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j, mhat ((Y j).path s ω) ≠ 0)
    (hCDF : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j z k,
      HasDerivAt (fun r => F (θ-s) r (yp z k))
        (-phat (θ-s) (yp z k) ((Y j).path s ω)) ((Y j).path s ω))
    (hsym : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ j z k,
      phat (θ-s) (yp z k) ((Y j).path s ω) * mhat (yp z k) =
        phat (θ-s) ((Y j).path s ω) (yp z k) * mhat ((Y j).path s ω))
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (N : (Fin n ⊕ Fin n) → ℝ≥0)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ‖diffusionBlockRowCoefficient (fun r => Real.sqrt (2*a r)) (fun r => Real.sqrt (2*ahat r)) i
        (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i)‖ ≤ (N i : ℝ)) :
    let Q : ℝ → ((Fin n ⊕ Fin n) → ℝ) → ℝ := fun s w =>
      ∫ z, f z * BlockFormula.equalDensity (p (θ-s)) (F (θ-s)) (phat (θ-s)) mhat
        (fun i => w (.inl i)) (xp z) (fun j => w (.inr j)) (yp z) ∂μ
    Integrable (fun ω => Q (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      Q 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω))) P ∧
    (∫ ω, Q (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      Q 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω)) ∂P) = 0 :=
  joinedPrefix_integrated_block_closed_exit_mean brownian hB ℱ hBa hind hcross hjoint a drift ahat drifthat lower upper cutX cutY X Y κ hκX hκY
    μ (fun a b => if a.val < b.val then 1 else 0) p F phat mhat xp yp D hD J θ hv hjt hjx hjxx hPDE f hf C hC hCU htrace
    hcontactL hcontactU hapos hm hCDF hsym q hqa hqc T t ht hcut N hnoise

end InterlacingDiffusions.Stochastic
