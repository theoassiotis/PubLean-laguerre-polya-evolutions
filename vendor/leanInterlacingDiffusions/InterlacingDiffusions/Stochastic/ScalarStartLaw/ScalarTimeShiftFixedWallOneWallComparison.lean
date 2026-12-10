module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallRestart
public import InterlacingDiffusions.Stochastic.CompactScalarOneWallUniqueness
public import InterlacingDiffusions.Stochastic.PrefixCoefficientCongruence

/-! The compact double-wall construction agrees with the original
single-wall equation until the first actual artificial endpoint hit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b σe be : ℝ → ℝ} {hσe : Continuous σe} {isLower : Bool}
  {l u : ℝ} {T : ℝ≥0} {ξ : Ω → ℝ}

/-- Using its actual wall bounds, a one-wall source equation has the
same path as the auxiliary double-wall source through the actual
artificial hit. The two literal capped hit times also agree. -/
theorem compactScalarOneWall_agrees_fixedWallPicardPrefix
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u ξ)
    (Z : FixedWallPicardPrefix P B hB ℱ hBa hind σe be hσe l u T ξ)
    (hξ : ∀ ω, ξ ω ∈ Icc l u) (hlu : l ≤ u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (hσeq : ∀ z ∈ Icc l u, σe z = σ z) (hbeq : ∀ z ∈ Icc l u, be z = b z) :
    ∀ᵐ ω ∂P,
      compactScalarOneWallExit isLower l u (fun t ω => S.path ω t) T ω =
        compactScalarOneWallExit isLower l u Z.solution.path T ω ∧
      ∀ t ≤ compactScalarOneWallExit isLower l u (fun t ω => S.path ω t) T ω,
        S.path ω t = Z.solution.path t ω := by
  let X := fun t ω => S.path ω t
  let right := !isLower
  let c := if isLower then u else l
  let q := halfLineSensor right c X
  let qZ := halfLineSensor right c Z.solution.path
  let κ := compactScalarOneWallExit isLower l u X T
  obtain ⟨Y,hYX,_⟩ := S.prefix_equation T
  have hYmem : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, Y.path t ω ∈ Icc l u := by
    rw [hYX]
    filter_upwards [S.wall_bound] with ω hw t ht
    have h0 : X 0 ω ∈ Icc l u := by simpa only [X,S.initial] using hξ ω
    exact compactScalarOneWallExit_prefix_mem isLower l u (S.path ω).continuous h0 hw ht
  let L : Ω → C(ℝ≥0,ℝ) := fun _ => ContinuousMap.const _ l
  let U : Ω → C(ℝ≥0,ℝ) := fun _ => ContinuousMap.const _ u
  let Y₀ := Y.toTwoWall L U
    (hYmem.mono fun _ h t ht => (h t ht).1)
    (hYmem.mono fun _ h t ht => (h t ht).2)
  have hYL : (if isLower then compactScalarOneWall isLower l u else L) = L := by
    cases isLower <;> rfl
  have hYU : (if isLower then U else compactScalarOneWall isLower l u) = U := by
    cases isLower <;> rfl
  let Y₁ := Y₀.restrictPrefix κ (Eventually.of_forall fun _ => le_rfl) L U
    (Eventually.of_forall fun ω t _ => congrArg (fun w : Ω → C(ℝ≥0,ℝ) => w ω t) hYL)
    (Eventually.of_forall fun ω t _ => congrArg (fun w : Ω → C(ℝ≥0,ℝ) => w ω t) hYU)
  let Z₀ := Z.solution.restrictPrefix κ
    (Eventually.of_forall fun ω => halfLineExitClock_le right c X T ω) L U
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  let Z₁ := Z₀.congrCoefficients σ b (Eventually.of_forall fun ω t _ => hσeq _ (Z.path_mem ω t))
    (Eventually.of_forall fun ω t _ => hbeq _ (Z.path_mem ω t))
  have hY₁ : Y₁.path = X := by
    change Y₀.path = X
    exact (Y.toTwoWall_path L U _ _).trans hYX
  have hZ₁ : Z₁.path = Z.solution.path := rfl
  have hInit : Y₁.path 0 =ᵐ[P] Z₁.path 0 := by
    rw [hY₁,hZ₁]
    exact Eventually.of_forall fun ω => (S.initial ω).trans (Z.initial ω).symm
  have hDom : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, Y₁.path t ω ∈ Icc l u := by
    rw [hY₁]
    simpa only [hYX,X] using hYmem
  have hqc (ω : Ω) : Continuous (fun t => q t ω) :=
    halfLineSensor_continuous right c X ω (S.path ω).continuous
  have hqZ (ω : Ω) : Continuous (fun t => qZ t ω) :=
    halfLineSensor_continuous right c Z.solution.path ω (Z.continuous_path ω)
  have he := Y₁.pathwise_unique_of_cutoff_eq Z₁ q T rfl
    (halfLineSensor_stronglyAdapted S.adapted right c) (Eventually.of_forall hqc)
    (scalarLinearYWModulus.testFamilyOn σ (Icc l u) (Lσ^2*(u-l).toNNReal)
      (fun x hx y hy _ => fixedWall_noise_linearModulus hlu Lσ hσ x hx y hy))
    hDom (Eventually.of_forall fun ω t _ => Z.path_mem ω t) Lb hb hInit
  rw [hY₁,hZ₁] at he
  filter_upwards [he] with ω hω
  refine ⟨?_, hω⟩
  apply scalar_closedExit_eq_of_shared_prefix q qZ T ω (hqc ω) (hqZ ω)
  intro t ht
  have hp := hω t (ht.trans (min_le_left _ _))
  change halfLineSensor right c X t ω = halfLineSensor right c Z.solution.path t ω
  simp only [halfLineSensor,hp]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
