module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedTransport
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePatch

/-! The original-coordinate reflected equation on the entire fixed-wall
lifetime and its common pair of adapted regulators. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

local notation "s" => scalarScalePrimitive a b c 1

set_option maxHeartbeats 800000 in
/-- The inverse-scale path gives an actual all-time fixed-wall reflected SDE
under interior regularity (R). Each physical wall push is adapted and agrees
with the corresponding rescaled scale-coordinate push on all times almost surely. -/
theorem exists_source_reflectedYWLifetimeSolution (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (hx : x ∈ Icc l u)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∃ Q : ReflectedYWLifetimeSolution P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      (compactWallNormBound l u) (fun _ => x) (scalarConstantWall l) (scalarConstantWall u),
      Q.path = F.path ∧ StronglyAdapted ℱ Q.lowerPush ∧ StronglyAdapted ℱ Q.upperPush ∧
      (∀ᵐ ω ∂P, ∀ t,
        Q.lowerPush t ω = deriv F.model.inverse (s l) * F.reflected.lowerPush t ω ∧
        Q.upperPush t ω = deriv F.model.inverse (s u) * F.reflected.upperPush t ω) := by
  let Lw : Ω → C(ℝ≥0, ℝ) := scalarConstantWall l
  let Uw : Ω → C(ℝ≥0, ℝ) := scalarConstantWall u
  let M := compactWallNormBound l u
  let τ := ywLifetimeClock Lw Uw M
  let ω₀ : Ω := Classical.choice (nonempty_of_isProbabilityMeasure P)
  let T (n : ℕ) : ℝ≥0 := τ n ω₀
  have hτconst (n : ℕ) : τ n = (fun _ => T n) := by
    funext ω
    rfl
  have hPrefix (n : ℕ) : ∃ S : ReflectedPrefixEquation P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b Lw Uw (τ n), S.path = F.path ∧
      (∀ᵐ ω ∂P, ∀ t ≤ τ n ω,
        S.lowerPush ω t = deriv F.model.inverse (s l) * F.reflected.lowerPush t ω ∧
        S.upperPush ω t = deriv F.model.inverse (s u) * F.reflected.upperPush t ω) ∧
      StronglyAdapted ℱ (fun t ω => S.lowerPush ω t) ∧
      StronglyAdapted ℱ (fun t ω => S.upperPush ω t) ∧
      (∀ ω, S.lowerPush ω 0 = 0 ∧ S.upperPush ω 0 = 0) := by
    rw [hτconst n]
    exact F.exists_source_reflectedPrefixEquation_with_regulator_agreement R hc hAl hlu huC hseg hnull (T n)
  let S (n : ℕ) := (hPrefix n).choose
  let L (n : ℕ) (t : ℝ≥0) (ω : Ω) := (S n).lowerPush ω t
  let U (n : ℕ) (t : ℝ≥0) (ω : Ω) := (S n).upperPush ω t
  have hS (n : ℕ) := (hPrefix n).choose_spec
  have hLcons (n m : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ min (τ n ω) (τ m ω) → L n t ω = L m t ω := by
    filter_upwards [(hS n).2.1, (hS m).2.1] with ω hn hm t ht
    exact ((hn t (ht.trans (min_le_left _ _))).1).trans ((hm t (ht.trans (min_le_right _ _))).1).symm
  have hUcons (n m : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ min (τ n ω) (τ m ω) → U n t ω = U m t ω := by
    filter_upwards [(hS n).2.1, (hS m).2.1] with ω hn hm t ht
    exact ((hn t (ht.trans (min_le_left _ _))).2).trans ((hm t (ht.trans (min_le_right _ _))).2).symm
  have hLp := ywLifetimePatch_prefix_agreement P τ (ywLifetimeClock_mono Lw Uw M) L hLcons
  have hUp := ywLifetimePatch_prefix_agreement P τ (ywLifetimeClock_mono Lw Uw M) U hUcons
  have hLa := ywLifetimePatch_stronglyAdapted ℱ L (fun n => (hS n).2.2.1)
  have hUa := ywLifetimePatch_stronglyAdapted ℱ U (fun n => (hS n).2.2.2.1)
  refine ⟨{
    path := F.path
    lowerPush := ywLifetimePatch L
    upperPush := ywLifetimePatch U
    adapted := F.path_adapted
    net_adapted := fun t => (hLa t).sub (hUa t)
    initial := F.path_initial R hc hseg (Icc_subset_Icc hAl.le huC.le hx)
    lower_zero := ywLifetimePatch_const_initial L (fun _ => 0) (fun n ω => ((hS n).2.2.2.2 ω).1)
    upper_zero := ywLifetimePatch_const_initial U (fun _ => 0) (fun n ω => ((hS n).2.2.2.2 ω).2)
    prefix_data := S
    path_agreement := fun n => Eventually.of_forall fun ω t _ => congrFun (congrFun (hS n).1 t) ω
    lower_agreement := hLp
    upper_agreement := hUp }, rfl, hLa, hUa, ?_⟩
  filter_upwards [ae_all_iff.mpr hLp, ae_all_iff.mpr hUp, ae_all_iff.mpr (fun n => (hS n).2.1)]
    with ω hL hU hRaw t
  obtain ⟨n, hn⟩ := scalarConstantWall_clock_covers (Ω := Ω) hlu M t
  exact ⟨(hL n t (hn ω)).symm.trans (hRaw n t (hn ω)).1,
    (hU n t (hn ω)).symm.trans (hRaw n t (hn ω)).2⟩

end InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily
