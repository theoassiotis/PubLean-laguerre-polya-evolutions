module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountIto
import Mathlib.Tactic

/-! Actual positive-discount compact-exit Dynkin by the genuine C¹,² theorem
and actual compact time-space jet extension. The cap residual is retained. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- Actual discounted terminal and generator occupation integrability, with
its expectation identity at the genuine capped interior exit. -/
def ExitDiscountDynkinIdentity (rate : ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable (fun ω => Real.exp (-rate*(scalarInteriorExit S.path l u T ω : ℝ)) *
    f (S.path (scalarInteriorExit S.path l u T ω) ω)) P ∧
  Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
    Real.exp (-rate*r) * (scalarDiffusionGenerator a b f (S.path r.toNNReal ω)-rate*f (S.path r.toNNReal ω))) P ∧
  (∫ ω, Real.exp (-rate*(scalarInteriorExit S.path l u T ω : ℝ)) *
    f (S.path (scalarInteriorExit S.path l u T ω) ω) ∂P) - f x =
  ∫ ω, (∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
    Real.exp (-rate*r) * (scalarDiffusionGenerator a b f (S.path r.toNNReal ω)-rate*f (S.path r.toNNReal ω))) ∂P

/-- The actual finite-horizon discounted identity holds for every local C²
test. Its global spatial and time-space jet cutoffs are both constructed. -/
theorem exit_discount_dynkin_local (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z) (rate : ℝ)
    {U : Set ℝ} (hU : IsOpen U) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f U)
    (hseg : Icc l u ⊆ U) : S.ExitDiscountDynkinIdentity rate f := by
  obtain ⟨g,hgc,_hgs,_hgb,hge⟩ :=
    exists_scalar_C2_segment_extension hU hf (hlx.trans hxu).le hseg
  let J := discountedScalarJets rate g hgc
  obtain ⟨E⟩ := (J.on univ).exists_extension isOpen_univ (scalarTimeSpaceCarrier_compact l u T) (subset_univ _)
  obtain ⟨C₁,C₂,h₁,h₂⟩ := E.bounded_partials
  have hd := S.exit_c12_dynkin_bounded C hC hT hlx hxu ha E.jets C₁ C₂ h₁ h₂
  have he (t y : ℝ) (hm : (t,fun _ : Unit => y) ∈ scalarTimeSpaceCarrier l u T) :
      E.jets.time t (fun _ => y) = J.time t (fun _ => y) ∧
      E.jets.partial () t (fun _ => y) = J.partial () t (fun _ => y) ∧
      E.jets.secondPartial () () t (fun _ => y) = J.secondPartial () () t (fun _ => y) := by
    have hp := E.subset_neighborhood hm
    refine ⟨E.eqOn_time hp,?_,?_⟩
    · exact congrArg (fun L : (Unit → ℝ) →L[ℝ] ℝ => L (Pi.single () 1)) (E.eqOn_space hp)
    · exact congrArg (fun L : (Unit → ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) =>
        L (Pi.single () 1) (Pi.single () 1)) (E.eqOn_hessian hp)
  have hgen (t y : ℝ) (hm : (t,fun _ : Unit => y) ∈ scalarTimeSpaceCarrier l u T) (hy : y ∈ Icc l u) :
      scalarC12Generator E.jets a b t y =
        Real.exp (-rate*t) * (scalarDiffusionGenerator a b f y-rate*f y) := by
    obtain ⟨h0,h1,h2⟩ := he t y hm
    have hj : scalarC12Generator E.jets a b t y = scalarC12Generator J a b t y := by
      unfold scalarC12Generator
      rw [h0,h1,h2]
    rw [hj,discountedScalarJets_generator]
    simp only [scalarDiffusionGenerator,(hge y hy).self_of_nhds,
      (hge y hy).deriv_eq,(hge y hy).deriv.deriv_eq]
  have hterm : (fun ω => E.value (scalarInteriorExit S.path l u T ω)
      (fun _ => S.path (scalarInteriorExit S.path l u T ω) ω)) =
      (fun ω => Real.exp (-rate*(scalarInteriorExit S.path l u T ω : ℝ)) *
      f (S.path (scalarInteriorExit S.path l u T ω) ω)) := by
    funext ω
    have hb := S.prefix_bounds hT hlx hxu ω le_rfl
    have hm := mem_scalarTimeSpaceCarrier l u _ T _
      (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω) hb
    have hv := E.eqOn_value (E.subset_neighborhood hm)
    change E.value (scalarInteriorExit S.path l u T ω)
      (fun _ => S.path (scalarInteriorExit S.path l u T ω) ω) =
      Real.exp (-rate*(scalarInteriorExit S.path l u T ω : ℝ))*g (S.path (scalarInteriorExit S.path l u T ω) ω) at hv
    exact hv.trans (congrArg (fun y => Real.exp (-rate*(scalarInteriorExit S.path l u T ω : ℝ))*y)
      (hge _ hb).self_of_nhds)
  have hinit : E.value 0 (fun _ => x) = f x := by
    have hm := mem_scalarTimeSpaceCarrier l u x T 0 (bot_le) ⟨hlx.le,hxu.le⟩
    have hv := E.eqOn_value (E.subset_neighborhood hm)
    simpa only [Function.uncurry,NNReal.coe_zero,discountedScalarTest,mul_zero,neg_zero,Real.exp_zero,one_mul,
      (hge x ⟨hlx.le,hxu.le⟩).self_of_nhds] using hv
  have hint : (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      scalarC12Generator E.jets a b r.toNNReal (S.path r.toNNReal ω)) =
      (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
        Real.exp (-rate*r) * (scalarDiffusionGenerator a b f (S.path r.toNNReal ω)-rate*f (S.path r.toNNReal ω))) := by
    funext ω
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrs : r.toNNReal ≤ scalarInteriorExit S.path l u T ω := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hb := S.prefix_bounds hT hlx hxu ω hrs
    have hm := mem_scalarTimeSpaceCarrier l u _ T _
      (hrs.trans (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω)) hb
    simpa only [Real.coe_toNNReal _ hr.1.le] using hgen r.toNNReal _ hm hb
  rw [hterm,hinit,hint] at hd
  exact hd

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
