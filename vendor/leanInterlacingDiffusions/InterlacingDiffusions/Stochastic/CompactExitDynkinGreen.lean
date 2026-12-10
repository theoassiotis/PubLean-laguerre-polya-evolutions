module

public import InterlacingDiffusions.Stochastic.CompactExitDynkin
public import InterlacingDiffusions.Analysis.ScalarDirichletGreen
import Mathlib.Tactic

/-! Actual source Poisson occupation at compact exits. The potential is the
proved speed/scale Green integral, rather than an assumed stochastic resolvent. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open LaguerreGeneral.Internal
namespace InterlacingDiffusions

/-- Positivity of the actual Dirichlet potential follows from its actual
nonnegative Green representation, including the compact boundary points. -/
theorem ScalarDiffusionRegularOn.dirichletPotential_nonneg
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) (hfn : ∀ y ∈ I, 0 ≤ f y)
    {c k l r z : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hr : r ∈ I)
    (hlr : l < r) (hz : z ∈ Icc l r) :
    0 ≤ scalarDirichletPotential a b c k l r f z := by
  rw [R.dirichletPotential_eq_integral_green hf hc hk hl hr hlr hz]
  apply intervalIntegral.integral_nonneg hlr.le
  intro y hy
  have hyI := R.ordConnected.out hl hr hy
  exact mul_nonneg (R.dirichletGreen_nonneg hc hk hl hr hlr hz hy)
    (mul_nonneg (R.speedDensity_pos hk hyI).le (hfn y hyI))

namespace Stochastic.ScalarStoppedPrefixSDE
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- Actual Green-potential terminal and occupation integrability, with the
Poisson occupation expectation at the original capped scalar exit. -/
def ExitGreenIdentity (c k : ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable (fun ω => scalarDirichletPotential a b c k l u f
    (S.path (scalarInteriorExit S.path l u T ω) ω)) P ∧
  Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
    f (S.path r.toNNReal ω)) P ∧
  (∫ ω, (∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
    f (S.path r.toNNReal ω)) ∂P) = scalarDirichletPotential a b c k l u f x -
    ∫ ω, scalarDirichletPotential a b c k l u f
      (S.path (scalarInteriorExit S.path l u T ω) ω) ∂P

/-- The actual speed/scale Green potential gives actual expected occupation
up to the genuine capped exit. No occupation-law conclusion is assumed. -/
theorem exit_green_occupation (R : ScalarDiffusionRegularOn a b I)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    Integrable (fun ω => scalarDirichletPotential a b c k l u f
      (S.path (scalarInteriorExit S.path l u T ω) ω)) P ∧
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      f (S.path r.toNNReal ω)) P ∧
    (∫ ω, (∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      f (S.path r.toNNReal ω)) ∂P) = scalarDirichletPotential a b c k l u f x -
      ∫ ω, scalarDirichletPotential a b c k l u f
        (S.path (scalarInteriorExit S.path l u T ω) ω) ∂P := by
  let v := scalarDirichletPotential a b c k l u f
  have hseg : Icc l u ⊆ I := R.ordConnected.out hl hu
  have hd := S.exit_dynkin_local C hC hT hlx hxu (fun z hz => (R.positive z (hseg hz)).le)
    R.isOpen v (R.dirichletPotential_contDiffOn hf hc hk hl) hseg
  have heq : (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      scalarDiffusionGenerator a b v (S.path r.toNNReal ω)) =
      (fun ω => -(∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ), f (S.path r.toNNReal ω))) := by
    funext ω
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact R.dirichletPotential_generator hf hc hk hl
      (hseg (S.prefix_bounds hT hlx hxu ω (Real.toNNReal_le_iff_le_coe.mpr hr.2)))
  change Integrable _ P ∧ Integrable _ P ∧ _ at hd
  rw [heq] at hd
  have hi : Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      f (S.path r.toNNReal ω)) P :=
    hd.2.1.neg.congr (Eventually.of_forall fun ω => neg_neg _)
  refine ⟨hd.1,hi,?_⟩
  have he := hd.2.2
  rw [integral_neg] at he
  linarith only [he]

/-- The actual expected capped exit time is bounded by the nonnegative actual
Dirichlet Green potential. No passage beyond the supplied source cap occurs. -/
theorem expected_exit_le_green_potential (R : ScalarDiffusionRegularOn a b I)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    Integrable (fun ω => (scalarInteriorExit S.path l u T ω : ℝ)) P ∧
      (∫ ω, (scalarInteriorExit S.path l u T ω : ℝ) ∂P) ≤
        scalarDirichletPotential a b c k l u (fun _ => 1) x := by
  obtain ⟨hv,hi,he⟩ := S.exit_green_occupation R C hC hT hlx hxu hc hk hl hu
    (fun _ => 1) continuousOn_const
  have htime (ω : Ω) : (∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ), (1 : ℝ)) =
      (scalarInteriorExit S.path l u T ω : ℝ) := by
    rw [setIntegral_one_eq_measureReal,measureReal_def,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal (scalarInteriorExit S.path l u T ω).coe_nonneg]
  simp only [htime] at hi he
  refine ⟨hi,?_⟩
  have hn : 0 ≤ ∫ ω, scalarDirichletPotential a b c k l u (fun _ => 1)
      (S.path (scalarInteriorExit S.path l u T ω) ω) ∂P := by
    apply integral_nonneg
    intro ω
    exact R.dirichletPotential_nonneg continuousOn_const (fun _ _ => by norm_num)
      hc hk hl hu (hlx.trans hxu) (S.prefix_bounds hT hlx hxu ω le_rfl)
  linarith only [he,hn]

end Stochastic.ScalarStoppedPrefixSDE
end InterlacingDiffusions
