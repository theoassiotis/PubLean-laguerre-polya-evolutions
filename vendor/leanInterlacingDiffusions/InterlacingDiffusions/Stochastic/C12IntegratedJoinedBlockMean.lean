module

public import InterlacingDiffusions.Stochastic.C12CompactJoinedPrefix
public import InterlacingDiffusions.Analysis.C12IntegratedBlockContinuity

/-! A direct stopped mean for the actual signed integrated backward block
on actual joined X/Y prefixes. Scalar row jets/PDE/terminal continuity and
actual differentiated cumulative duality remain explicit. Generic test-jet,
generator and Neumann conclusions are constructed, not supplied. This compact
branch permits exterior artificial X walls only when actual contact geometry
proves they are avoided. -/

set_option maxSynthPendingDepth 4

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology NNReal BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
open Analysis

/-- Reorder the diagonal generator into the exact prefix Itô convention. -/
lemma c12OnPrefixGenerator_eq_zero_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ℝ × (ι → ℝ))} {F : ℝ → (ι → ℝ) → ℝ} (J : C12JetsOn U F)
    (d σ : ι → ℝ) (t : ℝ) (w : ι → ℝ)
    (h : J.time t w + ∑ i, ((1/2:ℝ) * (σ i)^2 * J.secondPartial i i t w +
      d i * J.partial i t w) = 0) : c12OnPrefixGenerator J d σ t w = 0 := by
  simpa only [c12OnPrefixGenerator,Finset.sum_add_distrib,Finset.mul_sum,
    mul_assoc,mul_comm,mul_left_comm,add_assoc,add_comm,add_left_comm] using h

/-- The actual integrated block generator, derived from actual scalar row
PDEs with the original primal/dual noise sqrt(2a) and drift. -/
lemma integratedBlock_prefix_generator_zero
    {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {nx ny : ℕ} (μ : Measure A) [IsFiniteMeasure μ] (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i) (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ) (C : C12IntegratedBlock.ContinuousFamily B p F phat mhat xp yp D hD J θ)
    (f : A → ℝ) (hf : Continuous f) (a drift ahat drifthat : ℝ → ℝ)
    (hPDE : ∀ z i j τ r, (τ,r) ∈ D i →
      (J z i j).time τ r = diffusionBlockRowCoefficient a ahat i r * (J z i j).hessian τ r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J z i j).space τ r 1)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (t,w) ∈ C12IntegratedBlock.domain D θ)
    (ha : ∀ i, 0 ≤ diffusionBlockRowCoefficient a ahat i (w i)) :
    c12OnPrefixGenerator (C12IntegratedBlock.weightedJets μ B p F phat mhat xp yp D hD J θ C f hf)
      (fun i => diffusionBlockRowCoefficient drift drifthat i (w i))
      (fun i => diffusionBlockRowCoefficient (fun r => Real.sqrt (2*a r))
        (fun r => Real.sqrt (2*ahat r)) i (w i)) t w = 0 := by
  apply c12OnPrefixGenerator_eq_zero_of_diagonal
  have h := C12IntegratedBlock.sqrtNoise_generator_zero μ B p F phat mhat xp yp D hD J θ C f hf
    a drift ahat drifthat hPDE t w hw ha
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> rfl

/-- Direct source-facing compact stopped mean. X/Y are the supplied actual
prefix equations on one basis; Y pushes are constructed as zero. The scalar
row PDE gives the generator, and true X=Y contact plus cumulative duality and
speed symmetry gives Neumann. No generic J/hGenerator/hNeumann input occurs. -/
theorem joinedPrefix_integrated_block_closed_exit_mean
    {Ω A : Type*} {mΩ : MeasurableSpace Ω}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {nx ny : ℕ}
    (brownian : (Fin nx ⊕ Fin ny) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (brownian i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (brownian i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => brownian i t ω - brownian i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω - brownian i s ω) (fun ω => brownian j t ω - brownian j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω - brownian i s ω,brownian j t ω - brownian j s ω)) inferInstance) (ℱ s) P)
    (a drift ahat drifthat : ℝ → ℝ)
    (lower upper : Fin nx → Ω → C(ℝ≥0, ℝ))
    (cutX : Fin nx → Ω → ℝ≥0) (cutY : Fin ny → Ω → ℝ≥0)
    (X : ∀ i, ReflectedPrefixEquation P (brownian (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
      (fun r => Real.sqrt (2*a r)) drift (lower i) (upper i) (cutX i))
    (Y : ∀ j, UnreflectedPrefixEquation P (brownian (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
      (fun r => Real.sqrt (2*ahat r)) drifthat (cutY j))
    (κ : Ω → ℝ≥0) (hκX : ∀ i, ∀ᵐ ω ∂P, κ ω ≤ cutX i ω)
    (hκY : ∀ j, ∀ᵐ ω ∂P, κ ω ≤ cutY j ω)
    (μ : Measure A) [IsFiniteMeasure μ] (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i) (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ)
    (hv : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A =>
      diffusionBlockRows B p F phat mhat (xp q.2) (yp q.2) i q.1.1 q.1.2 j) (D i ×ˢ univ))
    (hjt : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).time q.1.1 q.1.2) (D i ×ˢ univ))
    (hjx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).space q.1.1 q.1.2) (D i ×ˢ univ))
    (hjxx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × A => (J q.2 i j).hessian q.1.1 q.1.2) (D i ×ˢ univ))
    (hPDE : ∀ z i j τ r, (τ,r) ∈ D i →
      (J z i j).time τ r = diffusionBlockRowCoefficient a ahat i r * (J z i j).hessian τ r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J z i j).space τ r 1)
    (f : A → ℝ) (hf : Continuous f)
    (C : Set (ℝ × ((Fin nx ⊕ Fin ny) → ℝ))) (hC : IsCompact C)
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
    (N : (Fin nx ⊕ Fin ny) → ℝ≥0)
    (hnoise : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ‖diffusionBlockRowCoefficient (fun r => Real.sqrt (2*a r)) (fun r => Real.sqrt (2*ahat r)) i
        (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i)‖ ≤ (N i : ℝ)) :
    let Q : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ := fun s w =>
      ∫ z, f z * C12Block.test B p F phat mhat (xp z) (yp z) (θ-s) w ∂μ
    Integrable (fun ω => Q (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      Q 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω))) P ∧
    (∫ ω, Q (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      Q 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω)) ∂P) = 0 := by
  let Cj := C12IntegratedBlock.continuousFamily_of_rows B p F phat mhat xp yp D hD J θ hv hjt hjx hjxx
  let K := C12IntegratedBlock.weightedJets μ B p F phat mhat xp yp D hD J θ Cj f hf
  let σ : (Fin nx ⊕ Fin ny) → ℝ → ℝ := diffusionBlockRowCoefficient (fun r => Real.sqrt (2*a r)) (fun r => Real.sqrt (2*ahat r))
  let b : (Fin nx ⊕ Fin ny) → ℝ → ℝ := diffusionBlockRowCoefficient drift drifthat
  have hNX (ω : Ω) (s : ℝ≥0)
      (hs : ((s : ℝ),Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)) ∈ C)
      (hmω : ∀ j, mhat ((Y j).path s ω) ≠ 0)
      (hCDFω : ∀ j z k, HasDerivAt (fun r => F (θ-s) r (yp z k))
        (-phat (θ-s) (yp z k) ((Y j).path s ω)) ((Y j).path s ω))
      (hsymω : ∀ j z k, phat (θ-s) (yp z k) ((Y j).path s ω) * mhat (yp z k) =
        phat (θ-s) ((Y j).path s ω) (yp z k) * mhat ((Y j).path s ω))
      (i : Fin nx) (j : Fin ny) (hxy : (X i).path s ω = (Y j).path s ω) :
      K.partial (.inl i) s (Sum.elim (fun k => (X k).path s ω) (fun l => (Y l).path s ω)) = 0 := by
    apply C12IntegratedBlock.reflecting μ B p F phat mhat xp yp D hD J θ Cj f hf
      s (fun k => (X k).path s ω) (fun l => (Y l).path s ω) (hCU hs) i j hxy (hmω j)
    · intro z k
      rw [← hxy]
      have hrow := (J z (.inl i) (.inl k)).scalar_hasDerivAt_space
        ((hCU hs).2 (.inl i))
      exact hrow.differentiableAt
    · exact hCDFω j
    · exact hsymω j
  have hnL : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = lower i ω s →
      K.partial (.inl i) s (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω)) = 0 := by
    filter_upwards [htrace,hcontactL,hm,hCDF,hsym] with ω htr hc hmω hfω hsω s hs i hwall
    obtain ⟨j,hxy⟩ := hc s hs i hwall
    exact hNX ω s (htr s hs) (hmω s hs) (hfω s hs) (hsω s hs) i j hxy
  have hnU : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, (X i).path s ω = upper i ω s →
      K.partial (.inl i) s (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω)) = 0 := by
    filter_upwards [htrace,hcontactU,hm,hCDF,hsym] with ω htr hc hmω hfω hsω s hs i hwall
    obtain ⟨j,hxy⟩ := hc s hs i hwall
    exact hNX ω s (htr s hs) (hmω s hs) (hfω s hs) (hsω s hs) i j hxy
  have hgen : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      c12OnPrefixGenerator K (fun i => b i (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i))
        (fun i => σ i (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω) i)) s
        (Sum.elim (fun k => (X k).path s ω) (fun j => (Y j).path s ω)) = 0 := by
    filter_upwards [htrace,hapos] with ω htr ha s hs
    exact integratedBlock_prefix_generator_zero μ B p F phat mhat xp yp D hD J θ Cj f hf
      a drift ahat drifthat hPDE s _ (hCU (htr s hs)) (ha s hs)
  exact joinedPrefix_local_closed_exit_mean brownian hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY
    K hcross hjoint (C12IntegratedBlock.isOpen_domain D hD θ) C hC hCU htrace hnL hnU hgen
    q hqa hqc T t ht hcut N hnoise

end InterlacingDiffusions.Stochastic
