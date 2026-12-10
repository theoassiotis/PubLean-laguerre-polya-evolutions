module

public import InterlacingDiffusions.Stochastic.BrownianInterlacingPrefix
public import InterlacingDiffusions.Stochastic.BrownianBlockStoppedMean

/-! Actual Brownian interlacing prefix kernel means from the explicit constructed
reflected coordinates. The gap and radius cutoffs remain in force. No killing
limit, positivity, Markov property or transition-law assertion is made. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The actual minimum of working time, supplied gap clock, and closed radius exit. -/
def interlacingSpacePrefixStop {Ω ι : Type*} [Fintype ι]
    (W : ℝ≥0 → Ω → ι → ℝ) (gap : Ω → ℝ≥0) (R T t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min t (min (gap ω) (boundedClosedExitTime (fun s ω => (R : ℝ) - ‖W s ω‖) T ω))

set_option backward.isDefEq.respectTransparency false in
/-- An actual constructed Brownian interlacing prefix has the signed backward
kernel mean at the genuine minimum of its time, gap and radius clocks. All
semimartingale inputs and compact derivative bounds are constructed internally. -/
theorem brownianInterlacingPrefix_kernel_mean {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : BrownianPrefixCoordinate n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (hc : ∀ i ω, Continuous (fun t => B i t ω))
    (δ : ℝ) (hδ : 0 < δ) (x : Fin (n + 2) → ℝ) (y : Fin (n + 1) → ℝ)
    (hxy : unequalInterlaces x y) (hgap : ∀ i : Fin n, 2 * δ ≤ y i.succ - y i.castSucc) (T : ℝ≥0)
    (R : ℝ≥0) (hR : max ‖x‖ ‖y‖ ≤ (R : ℝ)) (t : ℝ≥0) (_ht : t ≤ T)
    {ε : ℝ} (hε : 0 < ε) (D : ℝ) (hband : 2 * ε < D - (t : ℝ))
    (xp : Fin (n + 2) → ℝ) (yp : Fin (n + 1) → ℝ) :
    let W := brownianPrefixState δ hδ x y hxy hgap B hc T
    let ρ := interlacingSpacePrefixStop W (brownianPrefixExit δ y B T) R T t
    IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)) ∧
    (∀ ω, ρ ω ≤ brownianPrefixExit δ y B T ω) ∧
    (∀ ω, unequalInterlaces (fun i => W (ρ ω) ω (Sum.inl i)) (fun j => W (ρ ω) ω (Sum.inr j))) ∧
    (∀ ω i, W (ρ ω) ω (Sum.inl i) =
      unequalRawPath (brownianPrefixInput δ hδ x y hxy hgap B hc T) i ω (ρ ω)) ∧
    Integrable (fun ω => brownianBlockHeat (D - (ρ ω : ℝ))
      (fun i => W (ρ ω) ω (Sum.inl i)) xp (fun j => W (ρ ω) ω (Sum.inr j)) yp) P ∧
    (∫ ω, brownianBlockHeat (D - (ρ ω : ℝ))
      (fun i => W (ρ ω) ω (Sum.inl i)) xp (fun j => W (ρ ω) ω (Sum.inr j)) yp ∂P) =
        brownianBlockHeat D x xp y yp := by
  classical
  let W := brownianPrefixState δ hδ x y hxy hgap B hc T
  let ρ := interlacingSpacePrefixStop W (brownianPrefixExit δ y B T) R T t
  obtain ⟨hgapStop, hWa, hWc, hkLc, hkUc, hkL0, hkU0, hRa, hWI, hcL, hcU, hbL, hbU, hinit, hinter, hpre⟩ :=
    brownianInterlacingPrefix_itoData B hB ℱ hBa hind hcross hjoint hc δ hδ x y hxy hgap T
  let sensor : ℝ≥0 → Ω → ℝ := fun s ω => (R : ℝ) - ‖W s ω‖
  have hsa : StronglyAdapted ℱ sensor := fun s => stronglyMeasurable_const.sub (hWa s).norm
  have hsc (ω) : Continuous (fun s => sensor s ω) := continuous_const.sub (hWc ω).norm
  have hspaceStop := boundedClosedExitTime_isStoppingTime_of_continuous ℱ sensor hsa hsc T
  have hstop : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)) := by
    have h := (isStoppingTime_const ℱ t).min (hgapStop.min hspaceStop)
    simpa only [ρ, interlacingSpacePrefixStop, WithTop.coe_min] using h
  have hρt (ω) : ρ ω ≤ t := min_le_left _ _
  have hρgap (ω) : ρ ω ≤ brownianPrefixExit δ y B T ω :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρspace (ω) : ρ ω ≤ brownianSpaceExitPrefix W R T t ω :=
    min_le_min le_rfl (min_le_right _ _)
  have h0bound : ∀ᵐ ω ∂P, ‖W 0 ω‖ ≤ (R : ℝ) := Filter.Eventually.of_forall (fun ω => by
    apply (pi_norm_le_iff_of_nonneg R.coe_nonneg).mpr
    intro i
    cases i with
    | inl i =>
      calc
        ‖W 0 ω (Sum.inl i)‖ = ‖x i‖ := congrArg norm ((hinit ω).1 i)
        _ ≤ (R : ℝ) := (norm_le_pi_norm x i).trans ((le_max_left _ _).trans hR)
    | inr j =>
      calc
        ‖W 0 ω (Sum.inr j)‖ = ‖y j‖ := congrArg norm ((hinit ω).2 j)
        _ ≤ (R : ℝ) := (norm_le_pi_norm y j).trans ((le_max_right _ _).trans hR))
  have hspaceBound := brownianSpaceExitPrefix_state_bound W R T t
    (Filter.Eventually.of_forall hWc) h0bound
  have hWbound : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω, ‖W s ω‖ ≤ (R : ℝ) :=
    hspaceBound.mono (fun ω h s hs => h s (hs.trans (hρspace ω)))
  have hmean := brownianBlock_bounded_stopping_mean B hB ℱ hBa hind hcross hjoint
    W hWa (Filter.Eventually.of_forall hWc)
    (brownianPrefixLower δ hδ x y hxy hgap B hc T)
    (brownianPrefixUpper δ hδ x y hxy hgap B hc T)
    (fun i => Filter.Eventually.of_forall (hkLc i))
    (fun i => Filter.Eventually.of_forall (hkUc i))
    (fun i => Filter.Eventually.of_forall (hkL0 i))
    (fun i => Filter.Eventually.of_forall (hkU0 i)) hRa hWI
    (fun i => Filter.Eventually.of_forall (hcL i))
    (fun i => Filter.Eventually.of_forall (hcU i))
    (fun j => Filter.Eventually.of_forall (hbL j))
    (fun j => Filter.Eventually.of_forall (hbU j)) hε D xp yp
    ρ hstop t hρt hband R hWbound
  let c := brownianBlockHeat D x xp y yp
  let Z : Ω → ℝ := fun ω => brownianBlockHeat (D - (ρ ω : ℝ))
    (fun i => W (ρ ω) ω (Sum.inl i)) xp (fun j => W (ρ ω) ω (Sum.inr j)) yp
  have he : Z = fun ω => brownianBlockStoppedIncrement D xp yp W ρ ω + c := by
    ext ω
    have hx : (fun i => W 0 ω (Sum.inl i)) = x := funext (hinit ω).1
    have hy : (fun j => W 0 ω (Sum.inr j)) = y := funext (hinit ω).2
    dsimp only [Z, brownianBlockStoppedIncrement, c]
    rw [hx, hy]
    ring
  have hi : Integrable Z P := by
    rw [he]
    exact hmean.1.add (integrable_const c)
  have hm : (∫ ω, Z ω ∂P) = c := by
    rw [he, integral_add hmean.1 (integrable_const c), hmean.2]
    simp
  exact ⟨hstop, hρgap, (fun ω => hinter ω (ρ ω) (hρgap ω)),
    (fun ω i => hpre ω (ρ ω) (hρgap ω) i), hi, hm⟩

end InterlacingDiffusions.Stochastic
