module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedScale
public import InterlacingDiffusions.Stochastic.RegulatorAdapted

/-! Individual adapted versions of the actual fixed-wall prefix regulators
are recovered from the adapted net and their disjoint contact sets. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

/-- The original frozen Stieltjes regulators of a deterministic compact
prefix admit individually adapted versions with the same actual measures
almost surely. -/
theorem ReflectedPrefixEquation.exists_adapted_frozen_regulators
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {l u : ℝ} {τ : Ω → ℝ≥0}
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b (scalarConstantWall l) (scalarConstantWall u) τ)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hlu : l < u) (T : ℝ≥0) (hT : ∀ ω, T ≤ τ ω) :
    ∃ L U : Ω → StieltjesFunction ℝ≥0,
      (∀ᵐ ω ∂P, L ω = stoppedStieltjes (S.lowerPush ω) T ∧
        U ω = stoppedStieltjes (S.upperPush ω) T) ∧
      StronglyAdapted ℱ (fun t ω => L ω t) ∧ StronglyAdapted ℱ (fun t ω => U ω t) ∧
      (∀ ω, Continuous (L ω) ∧ Continuous (U ω) ∧ L ω 0 = 0 ∧ U ω 0 = 0) := by
  classical
  let Good (ω : Ω) : Prop :=
    Continuous (fun t => S.path t ω) ∧ Continuous (S.lowerPush ω) ∧ Continuous (S.upperPush ω) ∧
    S.lowerPush ω 0 = 0 ∧ S.upperPush ω 0 = 0 ∧
    (∀ t ≤ τ ω, l ≤ S.path t ω) ∧ (∀ t ≤ τ ω, S.path t ω ≤ u) ∧
    (∀ᵐ t ∂(S.lowerPush ω).measure.restrict (Iic (τ ω)), S.path t ω = l) ∧
    (∀ᵐ t ∂(S.upperPush ω).measure.restrict (Iic (τ ω)), S.path t ω = u)
  have hg : ∀ᵐ ω ∂P, Good ω := by
    filter_upwards [S.continuous_path, S.continuous_lower, S.continuous_upper,
      S.lower_zero, S.upper_zero, S.lower_bound, S.upper_bound, S.lower_contact, S.upper_contact]
      with ω hX hL hU hL₀ hU₀ hLB hUB hLC hUC
    exact ⟨hX, hL, hU, hL₀, hU₀, hLB, hUB, hLC, hUC⟩
  obtain ⟨N, hNcover, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hNF : MeasurableSet[ℱ 0] N := hnull N hNm hN0
  have hGood (ω : Ω) (hω : ω ∉ N) : Good ω := by
    by_contra hn
    exact hω (hNcover hn)
  let L (ω : Ω) := if ω ∈ N then (0 : StieltjesFunction ℝ≥0)
    else stoppedStieltjes (S.lowerPush ω) T
  let U (ω : Ω) := if ω ∈ N then (0 : StieltjesFunction ℝ≥0)
    else stoppedStieltjes (S.upperPush ω) T
  let X (t : ℝ≥0) (ω : Ω) := if ω ∈ N then l else S.path (min t T) ω
  have hLU (ω : Ω) : Continuous (L ω) ∧ Continuous (U ω) ∧ L ω 0 = 0 ∧ U ω 0 = 0 := by
    by_cases hω : ω ∈ N
    · simp only [L,U,ite_eq_left hω,StieltjesFunction.zero_apply]
      exact ⟨continuous_const, continuous_const, trivial, trivial⟩
    · obtain ⟨_,hL,hU,hL0,hU0,_,_,_,_⟩ := hGood ω hω
      simp only [L,U,ite_eq_right hω,stoppedStieltjes_apply, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le), hL0, hU0]
      exact ⟨continuous_stoppedStieltjes _ hL T, continuous_stoppedStieltjes _ hU T, trivial,trivial⟩
  have hXC (ω : Ω) : Continuous (fun t => X t ω) := by
    by_cases hω : ω ∈ N
    · simpa only [X, ite_eq_left hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => l))
    · simp only [X, ite_eq_right hω]
      change Continuous ((fun t => S.path t ω) ∘ fun t => min (id t) T)
      exact (hGood ω hω).1.comp (continuous_id.min continuous_const)
  have hXa : Adapted ℱ X := by
    intro t
    have hNm' : MeasurableSet[ℱ t] N := ℱ.mono (show 0 ≤ t from bot_le) _ hNF
    exact measurable_const.piecewise hNm'
      (((S.adapted (min t T)).mono (ℱ.mono (min_le_left _ _))).measurable)
  have hNet : Adapted ℱ (fun t ω => L ω t - U ω t) := by
    intro t
    have hNm' : MeasurableSet[ℱ t] N := ℱ.mono (show 0 ≤ t from bot_le) _ hNF
    have he : (fun ω => L ω t - U ω t) = N.piecewise (fun _ => (0 : ℝ))
        (fun ω => S.lowerPush ω (min t T) - S.upperPush ω (min t T)) := by
      funext ω
      by_cases hω : ω ∈ N <;> simp [L,U,hω]
    change Measurable[ℱ t] (fun ω => L ω t - U ω t)
    rw [he]
    exact measurable_const.piecewise hNm'
      (((S.regulator_adapted (min t T)).mono (ℱ.mono (min_le_left _ _))).measurable)
  have hBounds (t : ℝ≥0) (ω : Ω) : l ≤ X t ω ∧ X t ω ≤ u := by
    by_cases hω : ω ∈ N
    · simpa only [X, ite_eq_left hω] using (show l ≤ l ∧ l ≤ u from ⟨le_rfl,hlu.le⟩)
    · have hg' := hGood ω hω
      have he : min t T ≤ τ ω := (min_le_right _ _).trans (hT ω)
      simpa only [X, ite_eq_right hω] using ⟨hg'.2.2.2.2.2.1 _ he, hg'.2.2.2.2.2.2.1 _ he⟩
  have hLC (ω : Ω) : ∀ᵐ t ∂(L ω).measure, X t ω = l := by
    by_cases hω : ω ∈ N
    · exact Eventually.of_forall fun t => ite_eq_left hω
    · rw [show L ω = stoppedStieltjes (S.lowerPush ω) T by simp [L,hω], stoppedStieltjes_measure]
      have he := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hT ω))
        (hGood ω hω).2.2.2.2.2.2.2.1
      filter_upwards [he, ae_restrict_mem measurableSet_Iic] with t hEq ht
      simpa only [X, ite_eq_right hω, min_eq_left (show t ≤ T from ht)] using hEq
  have hUC (ω : Ω) : ∀ᵐ t ∂(U ω).measure, X t ω = u := by
    by_cases hω : ω ∈ N
    · simp [U,hω]
    · rw [show U ω = stoppedStieltjes (S.upperPush ω) T by simp [U,hω], stoppedStieltjes_measure]
      have he := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hT ω))
        (hGood ω hω).2.2.2.2.2.2.2.2
      filter_upwards [he, ae_restrict_mem measurableSet_Iic] with t hEq ht
      simpa only [X, ite_eq_right hω, min_eq_left (show t ≤ T from ht)] using hEq
  let XC (ω : Ω) : C(ℝ≥0, ℝ) := ⟨fun t => X t ω, hXC ω⟩
  let LC (ω : Ω) : C(ℝ≥0, ℝ) := ⟨L ω, (hLU ω).1⟩
  let UC (ω : Ω) : C(ℝ≥0, ℝ) := ⟨U ω, (hLU ω).2.1⟩
  let Z (ω : Ω) : C(ℝ≥0, ℝ) := XC ω - LC ω + UC ω
  let Sol (ω : Ω) :
      TwoWallSolution (Z ω) (scalarConstantWall l ω) (scalarConstantWall u ω) := {
    path := XC ω
    lowerPush := L ω
    upperPush := U ω
    continuous_lower := (hLU ω).1
    continuous_upper := (hLU ω).2.1
    lower_zero := (hLU ω).2.2.1
    upper_zero := (hLU ω).2.2.2
    decomposition := fun t => by
      change X t ω = ((X t ω - L ω t) + U ω t) + L ω t - U ω t
      ring
    lower_bound := fun t => (hBounds t ω).1
    upper_bound := fun t => (hBounds t ω).2
    lower_contact := by
      change (L ω).measure {t | l < X t ω} = 0
      simpa only [not_not] using
        (ae_iff.mp ((hLC ω).mono fun t ht => show ¬l < X t ω by rw [ht]; exact lt_irrefl _))
    upper_contact := by
      change (U ω).measure {t | X t ω < u} = 0
      simpa only [not_not] using
        (ae_iff.mp ((hUC ω).mono fun t ht => show ¬X t ω < u by rw [ht]; exact lt_irrefl _)) }
  obtain ⟨hLa,hUa⟩ := stronglyAdapted_twoWall_regulators ℱ Z (scalarConstantWall l)
    (scalarConstantWall u) Sol (fun _ _ => hlu) (fun _ => measurable_const)
    (fun _ => measurable_const) hXa hNet
  refine ⟨L, U, ?_, hLa,hUa,hLU⟩
  have hAE : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hN0
  exact hAE.mono fun ω hω => ⟨ite_eq_right hω,ite_eq_right hω⟩

end InterlacingDiffusions.Stochastic
