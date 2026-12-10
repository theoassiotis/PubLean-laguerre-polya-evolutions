module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscount
import Mathlib.Tactic

/-! Actual discounted Poisson occupation at the genuine compact exit.
The terminal residual at the supplied cap is explicit and is not discarded. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

section Geometry
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)

/-- If the actual capped exit occurs before the cap, its actual terminal
state is one of the compact interval's endpoints. -/
theorem exit_endpoint_of_lt_cap (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ω : Ω) (hlt : scalarInteriorExit S.path l u T ω < T) :
    S.path (scalarInteriorExit S.path l u T ω) ω = l ∨
      S.path (scalarInteriorExit S.path l u T ω) ω = u := by
  have hb := S.prefix_bounds hT hlx hxu ω le_rfl
  have hh := boundedClosedExitTime_touch (scalarInteriorSensor S.path l u) T ω
    (scalarInteriorSensor_continuous S.path l u ω (S.continuous_path ω)) hlt
  change min (S.path (scalarInteriorExit S.path l u T ω) ω-l)
    (u-S.path (scalarInteriorExit S.path l u T ω) ω) ≤ 0 at hh
  rcases min_le_iff.mp hh with hL | hU
  · exact Or.inl (le_antisymm (sub_nonpos.mp hL) hb.1)
  · exact Or.inr (le_antisymm hb.2 (sub_nonpos.mp hU))

/-- The exact surviving-cap residual, including the discount at physical T. -/
def discountCapResidual (rate : ℝ) (v : ℝ → ℝ) (ω : Ω) : ℝ :=
  if scalarInteriorExit S.path l u T ω = T then Real.exp (-rate*(T : ℝ))*v (S.path T ω) else 0

/-- Actual Dirichlet traces remove the spatial-exit terminal term only.
The residual at the original supplied horizon is retained exactly. -/
theorem discount_terminal_eq_cap_residual (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (rate : ℝ) (v : ℝ → ℝ) (hvl : v l = 0) (hvu : v u = 0) (ω : Ω) :
    Real.exp (-rate*(scalarInteriorExit S.path l u T ω : ℝ))*v (S.path (scalarInteriorExit S.path l u T ω) ω) =
      S.discountCapResidual rate v ω := by
  by_cases he : scalarInteriorExit S.path l u T ω = T
  · simp only [discountCapResidual,he,ite_true]
  · have hlt : scalarInteriorExit S.path l u T ω < T :=
      lt_of_le_of_ne (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω) he
    rcases S.exit_endpoint_of_lt_cap hT hlx hxu ω hlt with hL | hU
    · simp only [discountCapResidual,ite_eq_right he,hL,hvl,mul_zero]
    · simp only [discountCapResidual,ite_eq_right he,hU,hvu,mul_zero]
end Geometry

section Poisson
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- Actual discounted Poisson occupation, with the original terminal residual. -/
def ExitDiscountPoissonIdentity (rate : ℝ) (v f : ℝ → ℝ) : Prop :=
  Integrable (fun ω => Real.exp (-rate*(scalarInteriorExit S.path l u T ω : ℝ)) *
    v (S.path (scalarInteriorExit S.path l u T ω) ω)) P ∧
  Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
    Real.exp (-rate*r)*f (S.path r.toNNReal ω)) P ∧
  (∫ ω, (∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
    Real.exp (-rate*r)*f (S.path r.toNNReal ω)) ∂P) = v x -
  ∫ ω, Real.exp (-rate*(scalarInteriorExit S.path l u T ω : ℝ)) *
    v (S.path (scalarInteriorExit S.path l u T ω) ω) ∂P

/-- Actual killed discounted occupation with its exact surviving-cap residual. -/
def ExitDiscountKilledIdentity (rate : ℝ) (v f : ℝ → ℝ) : Prop :=
  Integrable (S.discountCapResidual rate v) P ∧
  Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
    Real.exp (-rate*r)*f (S.path r.toNNReal ω)) P ∧
  (∫ ω, (∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
    Real.exp (-rate*r)*f (S.path r.toNNReal ω)) ∂P) = v x - ∫ ω, S.discountCapResidual rate v ω ∂P

/-- The actual discounted occupation identity follows from a genuine C²
solution of the source Poisson equation, using the proved C¹,² Dynkin formula. -/
theorem exit_discount_poisson (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z) (rate : ℝ)
    {U : Set ℝ} (hU : IsOpen U) (v f : ℝ → ℝ) (hv : ContDiffOn ℝ 2 v U)
    (hseg : Icc l u ⊆ U)
    (hODE : ∀ z ∈ Icc l u, rate*v z-scalarDiffusionGenerator a b v z = f z) :
    S.ExitDiscountPoissonIdentity rate v f := by
  have hd := S.exit_discount_dynkin_local C hC hT hlx hxu ha rate hU v hv hseg
  have heq : (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      Real.exp (-rate*r)*(scalarDiffusionGenerator a b v (S.path r.toNNReal ω)-rate*v (S.path r.toNNReal ω))) =
      (fun ω => -(∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
        Real.exp (-rate*r)*f (S.path r.toNNReal ω))) := by
    funext ω
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have ho := hODE _ (S.prefix_bounds hT hlx hxu ω (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    have hh : scalarDiffusionGenerator a b v (S.path r.toNNReal ω)-rate*v (S.path r.toNNReal ω) =
        -f (S.path r.toNNReal ω) := by linarith only [ho]
    dsimp only
    rw [hh,mul_neg]
  change Integrable _ P ∧ Integrable _ P ∧ _ at hd
  rw [heq] at hd
  have hi : Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      Real.exp (-rate*r)*f (S.path r.toNNReal ω)) P :=
    hd.2.1.neg.congr (Eventually.of_forall fun ω => neg_neg _)
  refine ⟨hd.1,hi,?_⟩
  have hh := hd.2.2
  rw [integral_neg] at hh
  linarith only [hh]

/-- Genuine Dirichlet traces remove the spatial boundary residual; the exact
cap-survival term remains explicit until a separate limit theorem is proved. -/
theorem exit_discount_poisson_killed (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z) (rate : ℝ)
    {U : Set ℝ} (hU : IsOpen U) (v f : ℝ → ℝ) (hv : ContDiffOn ℝ 2 v U)
    (hseg : Icc l u ⊆ U)
    (hODE : ∀ z ∈ Icc l u, rate*v z-scalarDiffusionGenerator a b v z = f z)
    (hvl : v l = 0) (hvu : v u = 0) : S.ExitDiscountKilledIdentity rate v f := by
  have hd := S.exit_discount_poisson C hC hT hlx hxu ha rate hU v f hv hseg hODE
  have heq : (fun ω => Real.exp (-rate*(scalarInteriorExit S.path l u T ω : ℝ))*
      v (S.path (scalarInteriorExit S.path l u T ω) ω)) = S.discountCapResidual rate v :=
    funext (S.discount_terminal_eq_cap_residual hT hlx hxu rate v hvl hvu)
  change Integrable _ P ∧ Integrable _ P ∧ _ at hd
  rw [heq] at hd
  exact hd

end Poisson
end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
