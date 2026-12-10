module

public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeConsistencyRegulators
public import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetimeClocks

/-! The actual time/norm/gap clock family is consistent in paths and both
pushes before every common clock. The supplied metadata are outputs of the
actual family constructor; no consistency or exhaustion is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Derive all-pair consistency for the SAME actual witnesses returned by
the clock-family constructor. Neither path nor individual push consistency
is an input. No assertion at a wall-touch endpoint is made here. -/
theorem reflected_yw_clock_family_consistent
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} (L M : ℝ≥0) (hb : LipschitzWith L b)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y) ^ 2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (D : ℕ → Ω → Reflection.GlobalData)
    (S : ∀ n, ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u (ywLifetimeClock l u M n))
    (hinit : ∀ n ω, additiveReflectedPath (D n) 0 ω = ξ ω)
    (hwall : ∀ n ω t, t ≤ ywLifetimeClock l u M n ω →
      (D n ω).lower t = l ω t ∧ (D n ω).upper t = u ω t)
    (hproj : ∀ n, (S n).path = additiveReflectedPath (D n) ∧
      (S n).lowerPush = additiveReflectedLower (D n) ∧
      (S n).upperPush = additiveReflectedUpper (D n)) :
    ∀ n m, ∀ᵐ ω ∂P, ∀ t,
      t ≤ min (ywLifetimeClock l u M n ω) (ywLifetimeClock l u M m ω) →
      additiveReflectedPath (D n) t ω = additiveReflectedPath (D m) t ω ∧
      additiveReflectedLower (D n) ω t = additiveReflectedLower (D m) ω t ∧
      additiveReflectedUpper (D n) ω t = additiveReflectedUpper (D m) ω t := by
  have hord (n m : ℕ) (hnm : n ≤ m) : ∀ᵐ ω ∂P, ∀ t, t ≤ ywLifetimeClock l u M n ω →
      additiveReflectedPath (D n) t ω = additiveReflectedPath (D m) t ω ∧
      additiveReflectedLower (D n) ω t = additiveReflectedLower (D m) ω t ∧
      additiveReflectedUpper (D n) ω t = additiveReflectedUpper (D m) ω t := by
    have hcut : ∀ᵐ ω ∂P, ywLifetimeClock l u M n ω ≤ ywLifetimeClock l u M m ω :=
      Eventually.of_forall fun ω => ywLifetimeClock_mono l u M ω hnm
    have h0 : (S n).path 0 =ᵐ[P] (S m).path 0 := by
      apply Eventually.of_forall
      intro ω
      rw [(hproj n).1, (hproj m).1]
      exact (hinit n ω).trans (hinit m ω).symm
    have hw : ∀ᵐ ω ∂P, ∀ t, t ≤ ywLifetimeClock l u M n ω →
        (D n ω).lower t = (D m ω).lower t ∧ (D n ω).upper t = (D m ω).upper t := by
      apply Eventually.of_forall
      intro ω t ht
      have ht' := ht.trans (ywLifetimeClock_mono l u M ω hnm)
      exact ⟨(hwall n ω t ht).1.trans (hwall m ω t ht').1.symm,
        (hwall n ω t ht).2.trans (hwall m ω t ht').2.symm⟩
    have hcons := (S n).path_regulators_consistent (S m) hcut
      (ywLifetimeSensor_adapted ℱ l u hl hu M n)
      (Eventually.of_forall (ywLifetimeSensor_continuous l u M n)) hρ K
      (D₀ := univ) (fun x _ y _ hxy => hnoise x y hxy)
      (Eventually.of_forall fun _ _ _ => mem_univ _)
      (Eventually.of_forall fun _ _ _ => mem_univ _) L hb.lipschitzOnWith h0
      (D n) (D m) (hproj n).1 (hproj m).1 (hproj n).2.1 (hproj m).2.1
      (hproj n).2.2 (hproj m).2.2 hw
    simpa only [ywLifetimeClock, (hproj n).1, (hproj m).1, (hproj n).2.1, (hproj m).2.1,
      (hproj n).2.2, (hproj m).2.2] using hcons
  intro n m
  rcases le_total n m with hnm | hmn
  · filter_upwards [hord n m hnm] with ω h t ht
    exact h t (ht.trans (min_le_left _ _))
  · filter_upwards [hord m n hmn] with ω h t ht
    have he := h t (ht.trans (min_le_right _ _))
    exact ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩

end InterlacingDiffusions.Stochastic
