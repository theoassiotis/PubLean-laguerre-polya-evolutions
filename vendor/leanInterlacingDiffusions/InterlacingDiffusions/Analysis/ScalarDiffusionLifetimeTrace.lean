module

public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeRepresentation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-! Measurable finite-lifetime traces of actual bounded cutoff tests. The
state-noise/generator test data remain explicit; these statements alone do not
classify which physical interval endpoint is reached. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

theorem path_joint_measurable : Measurable (fun p : ℝ≥0 × Ω => F.path p.1 p.2) := by
  apply Measurable.limsup
  intro n
  exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (F.prefix_data n).continuous_path
    (fun t => ((F.prefix_data n).adapted t).mono (ℱ.le t))).measurable

theorem lifetimeCutoff_joint_measurable (G : ℝ → ℝ) (hG : Continuous G) :
    Measurable (fun p : ℝ≥0 × Ω => scalarLifetimeCutoff F.lifetime F.path G p.1 p.2) := by
  apply Measurable.ite
  · exact measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_fst)
      (F.lifetime_isStoppingTime.measurable'.comp measurable_snd)
  · exact hG.measurable.comp F.path_joint_measurable
  · exact measurable_const

theorem lifetimeCutoff_time_measurable (G : ℝ → ℝ) (hG : Continuous G) (ω : Ω) :
    Measurable (fun t => scalarLifetimeCutoff F.lifetime F.path G t ω) :=
  (F.lifetimeCutoff_joint_measurable G hG).comp (measurable_id.prodMk measurable_const)

theorem lifetimeCutoff_primitive_continuous (G : ℝ → ℝ) (hG : Continuous G)
    (C : ℝ≥0) (hGb : ∀ y, ‖G y‖ ≤ (C : ℝ)) (ω : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ r in Ioc (0 : ℝ) (t : ℝ),
      scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) := by
  have hm := (F.lifetimeCutoff_time_measurable G hG ω).comp measurable_real_toNNReal
  have hi (p q : ℝ) : IntervalIntegrable
      (fun r => scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) volume p q := by
    apply IntegrableOn.intervalIntegrable
    have hconst : IntegrableOn (fun _ : ℝ => (C : ℝ)) (uIcc p q) volume := integrableOn_const (isCompact_uIcc.measure_ne_top)
    exact hconst.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun r => F.lifetimeCutoff_bound G C hGb ω r.toNNReal)
  have hc := (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
  convert hc using 1
  funext t
  exact (intervalIntegral.integral_of_le t.coe_nonneg).symm

theorem lifetimeCutoff_primitive_joint_measurable (G : ℝ → ℝ) (hG : Continuous G) :
    Measurable (fun p : ℝ≥0 × Ω => ∫ r in Ioc (0 : ℝ) (p.1 : ℝ),
      scalarLifetimeCutoff F.lifetime F.path G r.toNNReal p.2) := by
  let K := fun p : (ℝ≥0 × Ω) × ℝ =>
    if 0 < p.2 ∧ p.2 ≤ (p.1.1 : ℝ) then
      scalarLifetimeCutoff F.lifetime F.path G p.2.toNNReal p.1.2 else 0
  have hK : Measurable K := by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp
          (measurable_fst.comp measurable_fst)))
    · exact (F.lifetimeCutoff_joint_measurable G hG).comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))
    · exact measurable_const
  have h := (hK.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  simpa only [K,←integral_indicator measurableSet_Ioc,indicator_apply,mem_Ioc] using h

theorem exists_measurable_finite_lifetime_test_trace (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ z, ‖deriv f z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖iteratedDeriv 2 f z‖ ≤ (C₂ : ℝ))
    (H G : ℝ → ℝ) (hH : Continuous H) (hG : Continuous G) (CH CG : ℝ≥0)
    (hHb : ∀ y, ‖H y‖ ≤ (CH : ℝ)) (hGb : ∀ y, ‖G y‖ ≤ (CG : ℝ))
    (hHe : ∀ y ∈ I, H y=deriv f y * Real.sqrt (2*a y))
    (hGe : ∀ y ∈ I, G y=scalarDiffusionGenerator a b f y) (T : ℝ≥0) :
    ∃ trace : Ω → ℝ, Measurable trace ∧ ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
      L ≤ T → F.lifetime ω=(L : WithTop ℝ≥0) →
      Tendsto (fun t => f (F.path t ω)) (𝓝[<] L) (𝓝 (trace ω)) := by
  obtain ⟨M,hMa,hMm,hMc,hM2,hMH,hrep⟩ := F.exists_lifetime_test_representation R f hf C₁ C₂
    h₁ h₂ H G hH hG CH CG hHb hGb hHe hGe T
  have hM0 : M 0 =ᵐ[P] fun _ => 0 := by
    filter_upwards [hrep] with ω he
    have hh := he 0 (zero_le) (F.lifetime_pos ω)
    simp only [F.path_initial,NNReal.coe_zero,Ioc_self,Measure.restrict_empty,integral_zero_measure] at hh
    linarith only [hh]
  obtain ⟨z,hza,hz0,hzM⟩ := exists_continuous_adapted_initial_repair ℱ hnull (fun _ => (0 : ℝ))
    stronglyMeasurable_const M hMa hMc hM0
  let Y := fun (t : ℝ≥0) ω => f x + (∫ r in Ioc (0 : ℝ) (t : ℝ),
    scalarLifetimeCutoff F.lifetime F.path G r.toNNReal ω) + z ω t
  have hYc (ω) : Continuous (fun t => Y t ω) :=
    (continuous_const.add (F.lifetimeCutoff_primitive_continuous G hG CG hGb ω)).add (z ω).continuous
  have hYm : Measurable (fun p : ℝ≥0 × Ω => Y p.1 p.2) :=
    (measurable_const.add (F.lifetimeCutoff_primitive_joint_measurable G hG)).add
      (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun ω => (z ω).continuous) (fun t => (hza t).mono (ℱ.le t))).measurable
  let τr := fun ω => (F.lifetime ω).untopD (0 : ℝ≥0)
  have hτr : Measurable τr := F.lifetime_isStoppingTime.measurable'.untopD 0
  refine ⟨(fun ω => Y (τr ω) ω),hYm.comp (hτr.prodMk measurable_id),?_⟩
  filter_upwards [hrep,hzM] with ω he hz L hLT hL
  have hτ : τr ω=L := by simp only [τr,hL,WithTop.untopD_coe]
  rw [hτ]
  have hlim : Tendsto (fun t => Y t ω) (𝓝[<] L) (𝓝 (Y L ω)) :=
    (hYc ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htL : (t : WithTop ℝ≥0) < F.lifetime ω := by rw [hL];exact WithTop.coe_lt_coe.mpr ht
  have hh := he t (ht.le.trans hLT) htL
  dsimp only [Y]
  rw [hz t]
  exact hh.symm

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
