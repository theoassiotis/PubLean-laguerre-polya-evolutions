module

public import InterlacingDiffusions.Stochastic.BrownianEqualBlockIto
public import InterlacingDiffusions.Stochastic.CompactStoppedIto
public import LaguerreEvolution.Internal.JacobiClosedGapExit

/-! Actual stopped means of the signed Brownian block kernel increments.
The canonical local integral clipping families supply actual integrability and
means after compact localization. No transition law or kernel positivity is
asserted. Raw spatial exit prefixes carry no original-filtration stopping claim.
The argument uses the bundled LaguerreEvolution lemma
`boundedClosedExitTime_nonneg_through`, including its contact endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The actual signed unequal kernel increment evaluated at a random time. -/
def brownianBlockStoppedIncrement {Ω : Type*} {n : ℕ} (D : ℝ)
    (xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (W : ℝ≥0 → Ω → BrownianBlockCoordinate n → ℝ) (ρ : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  brownianBlockHeat (D - (ρ ω : ℝ)) (fun i => W (ρ ω) ω (Sum.inl i)) xp
    (fun j => W (ρ ω) ω (Sum.inr j)) yp -
      brownianBlockHeat D (fun i => W 0 ω (Sum.inl i)) xp (fun j => W 0 ω (Sum.inr j)) yp

/-- The actual signed equal kernel increment evaluated at a random time. -/
def brownianEqualBlockStoppedIncrement {Ω : Type*} {n : ℕ} (D : ℝ) (xp yp : Fin n → ℝ)
    (W : ℝ≥0 → Ω → BrownianEqualBlockCoordinate n → ℝ) (ρ : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  brownianEqualBlockHeat (D - (ρ ω : ℝ)) (fun i => W (ρ ω) ω (Sum.inl i)) xp
    (fun j => W (ρ ω) ω (Sum.inr j)) yp -
      brownianEqualBlockHeat D (fun i => W 0 ω (Sum.inl i)) xp (fun j => W 0 ω (Sum.inr j)) yp

/-- The actual raw closed spatial-exit prefix, capped at the working time. -/
def brownianSpaceExitPrefix {Ω ι : Type*} [Fintype ι]
    (W : ℝ≥0 → Ω → ι → ℝ) (R T t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min t (boundedClosedExitTime (fun s ω => (R : ℝ) - ‖W s ω‖) T ω)

/-- The actual state remains in the radius ball through the actual closed
spatial exit, including the contact endpoint and the zero-clock case. -/
theorem brownianSpaceExitPrefix_state_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (W : ℝ≥0 → Ω → ι → ℝ) (R T t : ℝ≥0)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun s => W s ω))
    (hinit : ∀ᵐ ω ∂P, ‖W 0 ω‖ ≤ (R : ℝ)) :
    ∀ᵐ ω ∂P, ∀ s ≤ brownianSpaceExitPrefix W R T t ω, ‖W s ω‖ ≤ (R : ℝ) := by
  filter_upwards [hWc, hinit] with ω hW h0
  intro s hs
  have hclock : s ≤ boundedClosedExitTime (fun u ω => (R : ℝ) - ‖W u ω‖) T ω :=
    hs.trans (min_le_right _ _)
  have h := boundedClosedExitTime_nonneg_through (fun u ω => (R : ℝ) - ‖W u ω‖) T ω
    (continuous_const.sub hW.norm) (sub_nonneg.mpr h0) s hclock
  exact sub_nonneg.mp h

set_option backward.isDefEq.respectTransparency false in
/-- The actual signed kernel increment at a genuine bounded stopping time is
integrable and has zero mean. Compact derivative caps are proved by the
canonical compact-localization theorem, not supplied as premises. -/
theorem brownianBlock_bounded_stopping_mean {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : BrownianBlockCoordinate n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (W : ℝ≥0 → Ω → BrownianBlockCoordinate n → ℝ) (hWa : StronglyAdapted ℱ W)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω))
    (kL kU : BrownianBlockCoordinate n → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hWI : ∀ i T,
      (fun ω => W T ω i - W 0 ω i - (kL i ω T - kU i ω T)) =ᵐ[P]
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))
          (fun _ => stronglyMeasurable_const) (Filter.Eventually.of_forall (fun _ => continuous_const)) T)
    (hcontactL : ∀ i : Fin (n + 1), ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hcontactU : ∀ i : Fin (n + 1), ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hbottomL : ∀ j : Fin n, ∀ᵐ ω ∂P, (kL (Sum.inr j) ω).measure = 0)
    (hbottomU : ∀ j : Fin n, ∀ᵐ ω ∂P, (kU (Sum.inr j) ω).measure = 0)
    {ε : ℝ} (hε : 0 < ε) (D : ℝ) (xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (t : ℝ≥0) (hρt : ∀ ω, ρ ω ≤ t) (hband : 2 * ε < D - (t : ℝ)) (R : ℝ≥0)
    (hWbound : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖W s ω‖ ≤ (R : ℝ)) :
    Integrable (brownianBlockStoppedIncrement D xp yp W ρ) P ∧
      (∫ ω, brownianBlockStoppedIncrement D xp yp W ρ ω ∂P) = 0 := by
  obtain ⟨J, hJ, hformula⟩ := brownianBlock_backward_canonicalLocal
    B hB ℱ hBa hind hcross hjoint W hWa hWc kL kU hkL hkU hkL0 hkU0 hRa hWI
    hcontactL hcontactU hbottomL hbottomU hε D xp yp
  have hF : ContDiff ℝ 2 (brownianBlockItoTest ε D xp yp) :=
    (contDiff_brownianBlockItoTest hε D xp yp).of_le (by norm_num)
  have hmean := compactCanonicalIto_bounded_stopping_sum_mean
    B hB ℱ hBa hind W (fun _ _ _ => 1) hWa hWc
    (fun _ _ => stronglyMeasurable_const)
    (fun _ => Filter.Eventually.of_forall (fun _ => continuous_const))
    (brownianBlockItoTest ε D xp yp) hF J (by simpa only [mul_one] using hJ)
    ρ hρ t hρt R (fun _ => 1) hWbound
    (fun _ => Filter.Eventually.of_forall (fun _ _ _ => by simp))
  have he : brownianBlockStoppedIncrement D xp yp W ρ =ᵐ[P] (fun ω => ∑ i, J i (ρ ω) ω) := by
    filter_upwards [hformula] with ω hf
    have hρt' : (ρ ω : ℝ) ≤ t := by exact_mod_cast hρt ω
    have hb : 2 * ε < D - (ρ ω : ℝ) := by linarith
    exact hf (ρ ω) hb
  refine ⟨hmean.1.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact hmean.2

set_option backward.isDefEq.respectTransparency false in
/-- The actual signed kernel increment at a genuine bounded stopping time is
integrable and has zero mean. Compact derivative caps are proved by the
canonical compact-localization theorem, not supplied as premises. -/
theorem brownianEqualBlock_bounded_stopping_mean {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : BrownianEqualBlockCoordinate n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (W : ℝ≥0 → Ω → BrownianEqualBlockCoordinate n → ℝ) (hWa : StronglyAdapted ℱ W)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω))
    (kL kU : BrownianEqualBlockCoordinate n → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hWI : ∀ i T,
      (fun ω => W T ω i - W 0 ω i - (kL i ω T - kU i ω T)) =ᵐ[P]
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))
          (fun _ => stronglyMeasurable_const) (Filter.Eventually.of_forall (fun _ => continuous_const)) T)
    (hcontactL : ∀ i : Fin n, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hcontactU : ∀ i : Fin n, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hbottomL : ∀ j : Fin n, ∀ᵐ ω ∂P, (kL (Sum.inr j) ω).measure = 0)
    (hbottomU : ∀ j : Fin n, ∀ᵐ ω ∂P, (kU (Sum.inr j) ω).measure = 0)
    {ε : ℝ} (hε : 0 < ε) (D : ℝ) (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (t : ℝ≥0) (hρt : ∀ ω, ρ ω ≤ t) (hband : 2 * ε < D - (t : ℝ)) (R : ℝ≥0)
    (hWbound : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖W s ω‖ ≤ (R : ℝ)) :
    Integrable (brownianEqualBlockStoppedIncrement D xp yp W ρ) P ∧
      (∫ ω, brownianEqualBlockStoppedIncrement D xp yp W ρ ω ∂P) = 0 := by
  obtain ⟨J, hJ, hformula⟩ := brownianEqualBlock_backward_canonicalLocal
    B hB ℱ hBa hind hcross hjoint W hWa hWc kL kU hkL hkU hkL0 hkU0 hRa hWI
    hcontactL hcontactU hbottomL hbottomU hε D xp yp
  have hF : ContDiff ℝ 2 (brownianEqualBlockItoTest ε D xp yp) :=
    (contDiff_brownianEqualBlockItoTest hε D xp yp).of_le (by norm_num)
  have hmean := compactCanonicalIto_bounded_stopping_sum_mean
    B hB ℱ hBa hind W (fun _ _ _ => 1) hWa hWc
    (fun _ _ => stronglyMeasurable_const)
    (fun _ => Filter.Eventually.of_forall (fun _ => continuous_const))
    (brownianEqualBlockItoTest ε D xp yp) hF J (by simpa only [mul_one] using hJ)
    ρ hρ t hρt R (fun _ => 1) hWbound
    (fun _ => Filter.Eventually.of_forall (fun _ _ _ => by simp))
  have he : brownianEqualBlockStoppedIncrement D xp yp W ρ =ᵐ[P] (fun ω => ∑ i, J i (ρ ω) ω) := by
    filter_upwards [hformula] with ω hf
    have hρt' : (ρ ω : ℝ) ≤ t := by exact_mod_cast hρt ω
    have hb : 2 * ε < D - (ρ ω : ℝ) := by linarith
    exact hf (ρ ω) hb
  refine ⟨hmean.1.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact hmean.2

set_option backward.isDefEq.respectTransparency false in
/-- The actual raw spatial closed-exit prefix gives an integrable, zero-mean
signed kernel increment. Its state bound is derived from initial norm and
actual continuity, and no stopping hypothesis on the raw clock is supplied. -/
theorem brownianBlock_space_exit_prefix_mean {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : BrownianBlockCoordinate n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (W : ℝ≥0 → Ω → BrownianBlockCoordinate n → ℝ) (hWa : StronglyAdapted ℱ W)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω))
    (kL kU : BrownianBlockCoordinate n → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hWI : ∀ i T,
      (fun ω => W T ω i - W 0 ω i - (kL i ω T - kU i ω T)) =ᵐ[P]
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))
          (fun _ => stronglyMeasurable_const) (Filter.Eventually.of_forall (fun _ => continuous_const)) T)
    (hcontactL : ∀ i : Fin (n + 1), ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hcontactU : ∀ i : Fin (n + 1), ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hbottomL : ∀ j : Fin n, ∀ᵐ ω ∂P, (kL (Sum.inr j) ω).measure = 0)
    (hbottomU : ∀ j : Fin n, ∀ᵐ ω ∂P, (kU (Sum.inr j) ω).measure = 0)
    {ε : ℝ} (hε : 0 < ε) (D : ℝ) (xp : Fin (n + 1) → ℝ) (yp : Fin n → ℝ)
    (R T t : ℝ≥0) (ht : t ≤ T) (hband : 2 * ε < D - (t : ℝ))
    (hinit : ∀ᵐ ω ∂P, ‖W 0 ω‖ ≤ (R : ℝ)) :
    Integrable (brownianBlockStoppedIncrement D xp yp W (brownianSpaceExitPrefix W R T t)) P ∧
      (∫ ω, brownianBlockStoppedIncrement D xp yp W (brownianSpaceExitPrefix W R T t) ω ∂P) = 0 := by
  obtain ⟨J, hJ, hformula⟩ := brownianBlock_backward_canonicalLocal
    B hB ℱ hBa hind hcross hjoint W hWa hWc kL kU hkL hkU hkL0 hkU0 hRa hWI
    hcontactL hcontactU hbottomL hbottomU hε D xp yp
  have hF : ContDiff ℝ 2 (brownianBlockItoTest ε D xp yp) :=
    (contDiff_brownianBlockItoTest hε D xp yp).of_le (by norm_num)
  let sensor : ℝ≥0 → Ω → ℝ := fun s ω => (R : ℝ) - ‖W s ω‖
  have hsa : StronglyAdapted ℱ sensor := fun s => stronglyMeasurable_const.sub (hWa s).norm
  have hsc : ∀ᵐ ω ∂P, Continuous (fun s => sensor s ω) :=
    hWc.mono (fun ω hc => continuous_const.sub hc.norm)
  have hb : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime sensor T ω), ‖W s ω‖ ≤ (R : ℝ) := by
    exact brownianSpaceExitPrefix_state_bound W R T t hWc hinit
  have hmean := compactCanonicalIto_closed_exit_prefix_sum_mean
    B hB ℱ hBa hind W (fun _ _ _ => 1) hWa hWc
    (fun _ _ => stronglyMeasurable_const)
    (fun _ => Filter.Eventually.of_forall (fun _ => continuous_const))
    (brownianBlockItoTest ε D xp yp) hF J (by simpa only [mul_one] using hJ)
    sensor hsa hsc T t ht R (fun _ => 1) hb
    (fun _ => Filter.Eventually.of_forall (fun _ _ _ => by simp))
  change Integrable (fun ω => ∑ i, J i (brownianSpaceExitPrefix W R T t ω) ω) P ∧
    (∫ ω, ∑ i, J i (brownianSpaceExitPrefix W R T t ω) ω ∂P) = 0 at hmean
  have he : brownianBlockStoppedIncrement D xp yp W (brownianSpaceExitPrefix W R T t) =ᵐ[P]
      (fun ω => ∑ i, J i (brownianSpaceExitPrefix W R T t ω) ω) := by
    filter_upwards [hformula] with ω hf
    have hρt : brownianSpaceExitPrefix W R T t ω ≤ t := min_le_left _ _
    have hρt' : (brownianSpaceExitPrefix W R T t ω : ℝ) ≤ t := by exact_mod_cast hρt
    have hb : 2 * ε < D - (brownianSpaceExitPrefix W R T t ω : ℝ) := by linarith
    exact hf (brownianSpaceExitPrefix W R T t ω) hb
  refine ⟨hmean.1.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact hmean.2

set_option backward.isDefEq.respectTransparency false in
/-- The actual raw spatial closed-exit prefix gives an integrable, zero-mean
signed kernel increment. Its state bound is derived from initial norm and
actual continuity, and no stopping hypothesis on the raw clock is supplied. -/
theorem brownianEqualBlock_space_exit_prefix_mean {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : BrownianEqualBlockCoordinate n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (W : ℝ≥0 → Ω → BrownianEqualBlockCoordinate n → ℝ) (hWa : StronglyAdapted ℱ W)
    (hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω))
    (kL kU : BrownianEqualBlockCoordinate n → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hWI : ∀ i T,
      (fun ω => W T ω i - W 0 ω i - (kL i ω T - kU i ω T)) =ᵐ[P]
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ))
          (fun _ => stronglyMeasurable_const) (Filter.Eventually.of_forall (fun _ => continuous_const)) T)
    (hcontactL : ∀ i : Fin n, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kL (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hcontactU : ∀ i : Fin n, ∀ᵐ ω ∂P, ∀ᵐ t ∂(kU (Sum.inl i) ω).measure,
      ∃ j : Fin n, W t ω (Sum.inl i) = W t ω (Sum.inr j))
    (hbottomL : ∀ j : Fin n, ∀ᵐ ω ∂P, (kL (Sum.inr j) ω).measure = 0)
    (hbottomU : ∀ j : Fin n, ∀ᵐ ω ∂P, (kU (Sum.inr j) ω).measure = 0)
    {ε : ℝ} (hε : 0 < ε) (D : ℝ) (xp : Fin n → ℝ) (yp : Fin n → ℝ)
    (R T t : ℝ≥0) (ht : t ≤ T) (hband : 2 * ε < D - (t : ℝ))
    (hinit : ∀ᵐ ω ∂P, ‖W 0 ω‖ ≤ (R : ℝ)) :
    Integrable (brownianEqualBlockStoppedIncrement D xp yp W (brownianSpaceExitPrefix W R T t)) P ∧
      (∫ ω, brownianEqualBlockStoppedIncrement D xp yp W (brownianSpaceExitPrefix W R T t) ω ∂P) = 0 := by
  obtain ⟨J, hJ, hformula⟩ := brownianEqualBlock_backward_canonicalLocal
    B hB ℱ hBa hind hcross hjoint W hWa hWc kL kU hkL hkU hkL0 hkU0 hRa hWI
    hcontactL hcontactU hbottomL hbottomU hε D xp yp
  have hF : ContDiff ℝ 2 (brownianEqualBlockItoTest ε D xp yp) :=
    (contDiff_brownianEqualBlockItoTest hε D xp yp).of_le (by norm_num)
  let sensor : ℝ≥0 → Ω → ℝ := fun s ω => (R : ℝ) - ‖W s ω‖
  have hsa : StronglyAdapted ℱ sensor := fun s => stronglyMeasurable_const.sub (hWa s).norm
  have hsc : ∀ᵐ ω ∂P, Continuous (fun s => sensor s ω) :=
    hWc.mono (fun ω hc => continuous_const.sub hc.norm)
  have hb : ∀ᵐ ω ∂P, ∀ s ≤ min t (boundedClosedExitTime sensor T ω), ‖W s ω‖ ≤ (R : ℝ) := by
    exact brownianSpaceExitPrefix_state_bound W R T t hWc hinit
  have hmean := compactCanonicalIto_closed_exit_prefix_sum_mean
    B hB ℱ hBa hind W (fun _ _ _ => 1) hWa hWc
    (fun _ _ => stronglyMeasurable_const)
    (fun _ => Filter.Eventually.of_forall (fun _ => continuous_const))
    (brownianEqualBlockItoTest ε D xp yp) hF J (by simpa only [mul_one] using hJ)
    sensor hsa hsc T t ht R (fun _ => 1) hb
    (fun _ => Filter.Eventually.of_forall (fun _ _ _ => by simp))
  change Integrable (fun ω => ∑ i, J i (brownianSpaceExitPrefix W R T t ω) ω) P ∧
    (∫ ω, ∑ i, J i (brownianSpaceExitPrefix W R T t ω) ω ∂P) = 0 at hmean
  have he : brownianEqualBlockStoppedIncrement D xp yp W (brownianSpaceExitPrefix W R T t) =ᵐ[P]
      (fun ω => ∑ i, J i (brownianSpaceExitPrefix W R T t ω) ω) := by
    filter_upwards [hformula] with ω hf
    have hρt : brownianSpaceExitPrefix W R T t ω ≤ t := min_le_left _ _
    have hρt' : (brownianSpaceExitPrefix W R T t ω : ℝ) ≤ t := by exact_mod_cast hρt
    have hb : 2 * ε < D - (brownianSpaceExitPrefix W R T t ω : ℝ) := by linarith
    exact hf (brownianSpaceExitPrefix W R T t ω) hb
  refine ⟨hmean.1.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact hmean.2

end InterlacingDiffusions.Stochastic
