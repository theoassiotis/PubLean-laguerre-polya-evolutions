module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinRegular
public import InterlacingDiffusions.Stochastic.C12ReflectedPrefix
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Actual separate jets for the discounted scalar test. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- The one-coordinate representation keeps the genuine physical time. -/
def discountedScalarTest (rate : ℝ) (f : ℝ → ℝ) (t : ℝ) (z : Unit → ℝ) : ℝ :=
  Real.exp (-rate*t) * f (z ())

/-- Explicit genuine C¹,² jets; no second or mixed time derivative is used. -/
def discountedScalarJets (rate : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    Analysis.C12Jets (discountedScalarTest rate f) := by
  let e : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hdc : Continuous (deriv f) := hd.continuous
  have hddc : Continuous (deriv (deriv f)) := hd.continuous_deriv (by norm_num)
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hddf : Differentiable ℝ (deriv f) := hd.differentiable (by norm_num)
  have he : Continuous (fun p : ℝ × (Unit → ℝ) => Real.exp (-rate*p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hx : Continuous (fun p : ℝ × (Unit → ℝ) => p.2 ()) := (continuous_apply ()).comp continuous_snd
  refine {
    time := fun t z => (-rate) * Real.exp (-rate*t) * f (z ())
    space := fun t z => (Real.exp (-rate*t) * deriv f (z ())) • e
    hessian := fun t z => (Real.exp (-rate*t) * deriv (deriv f) (z ())) • e.smulRight e
    continuous_value := he.mul (hf.continuous.comp hx)
    continuous_time := (continuous_const.mul he).mul (hf.continuous.comp hx)
    continuous_space := (he.mul (hdc.comp hx)).smul continuous_const
    continuous_hessian := (he.mul (hddc.comp hx)).smul continuous_const
    hasDerivAt_time := ?_
    hasFDerivAt_space := ?_
    hasFDerivAt_hessian := ?_ }
  · intro t z
    simpa only [discountedScalarTest,Function.id_def,mul_one,mul_assoc,mul_comm,mul_left_comm] using
      ((((hasDerivAt_id t).const_mul (-rate)).exp).mul_const (f (z ())))
  · intro t z
    have h := ((hdf (z ())).hasDerivAt.hasFDerivAt.comp z e.hasFDerivAt).const_mul (Real.exp (-rate*t))
    convert h using 1
    · rfl
    · ext v
      change (Real.exp (-rate*t) * deriv f (z ())) * v () =
        Real.exp (-rate*t) * (v () * deriv f (z ()))
      ring
  · intro t z
    have h := (((hddf (z ())).hasDerivAt.hasFDerivAt.comp z e.hasFDerivAt).const_mul
      (Real.exp (-rate*t))).smul_const e
    convert h using 1
    · rfl
    · ext v w
      change (Real.exp (-rate*t) * deriv (deriv f) (z ())) * (v () * w ()) =
        (Real.exp (-rate*t) * (v () * deriv (deriv f) (z ()))) * w ()
      ring

lemma discountedScalarJets_partial (rate : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (t : ℝ) (z : Unit → ℝ) :
    (discountedScalarJets rate f hf).partial () t z = Real.exp (-rate*t) * deriv f (z ()) := by
  simp [Analysis.C12Jets.partial,discountedScalarJets]

lemma discountedScalarJets_secondPartial (rate : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (t : ℝ) (z : Unit → ℝ) :
    (discountedScalarJets rate f hf).secondPartial () () t z =
      Real.exp (-rate*t) * deriv (deriv f) (z ()) := by
  simp [Analysis.C12Jets.secondPartial,discountedScalarJets]

/-- A scalar path represented in the singleton finite coordinate space. -/
def scalarVectorPath {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → Unit → ℝ :=
  fun t ω _ => X t ω

lemma scalarVectorPath_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (scalarVectorPath X) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun _ => (hX t).measurable).stronglyMeasurable

/-- The exact deterministic compact time-space carrier of a scalar exit prefix. -/
def scalarTimeSpaceCarrier (l u : ℝ) (T : ℝ≥0) : Set (ℝ × (Unit → ℝ)) :=
  (fun p : ℝ × ℝ => (p.1,fun _ : Unit => p.2)) '' (Icc (0 : ℝ) T ×ˢ Icc l u)

lemma scalarTimeSpaceCarrier_compact (l u : ℝ) (T : ℝ≥0) :
    IsCompact (scalarTimeSpaceCarrier l u T) :=
  (isCompact_Icc.prod isCompact_Icc).image
    (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))

lemma mem_scalarTimeSpaceCarrier (l u y : ℝ) (T s : ℝ≥0)
    (hs : s ≤ T) (hy : y ∈ Icc l u) :
    ((s : ℝ),fun _ : Unit => y) ∈ scalarTimeSpaceCarrier l u T :=
  ⟨((s : ℝ),y),⟨⟨s.coe_nonneg,by exact_mod_cast hs⟩,hy⟩,rfl⟩

/-- The singleton-coordinate time-space generator in the source normalization. -/
def scalarC12Generator {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12Jets F)
    (a b : ℝ → ℝ) (t y : ℝ) : ℝ :=
  J.time t (fun _ => y) + J.partial () t (fun _ => y) * b y +
    J.secondPartial () () t (fun _ => y) * a y

lemma discountedScalarJets_generator (rate : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (a b : ℝ → ℝ) (t y : ℝ) :
    scalarC12Generator (discountedScalarJets rate f hf) a b t y =
      Real.exp (-rate*t) * (scalarDiffusionGenerator a b f y-rate*f y) := by
  rw [scalarC12Generator,discountedScalarJets_partial,discountedScalarJets_secondPartial]
  change (-rate)*Real.exp (-rate*t)*f y +
    Real.exp (-rate*t)*deriv f y*b y + Real.exp (-rate*t)*deriv (deriv f) y*a y = _
  unfold scalarDiffusionGenerator
  ring

namespace ScalarStoppedPrefixSDE
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)

/-- Every continuous actual time-space test is integrable at the genuine
compact exit, using the actual deterministic compact time-space carrier. -/
theorem integrable_exit_c12_test (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12Jets F) :
    Integrable (fun ω => F (scalarInteriorExit S.path l u T ω)
      (fun _ => S.path (scalarInteriorExit S.path l u T ω) ω)) P := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => F t (scalarVectorPath S.path t ω)
  have hYa : StronglyAdapted ℱ Y := fun t => J.continuous_value.comp_stronglyMeasurable
    (timeSpacePair_stronglyAdapted ℱ _ (scalarVectorPath_adapted ℱ S.path S.adapted) t)
  have hYc (ω) : Continuous (fun t => Y t ω) := J.continuous_value.comp
    (NNReal.continuous_coe.prodMk (continuous_pi fun _ => S.continuous_path ω))
  have hstop := hYa.stoppedProcess hYc S.exit_isStoppingTime
  have heq : (fun ω => stoppedProcess Y
      (fun ω => (scalarInteriorExit S.path l u T ω : WithTop ℝ≥0)) T ω) =
      (fun ω => F (scalarInteriorExit S.path l u T ω)
        (fun _ => S.path (scalarInteriorExit S.path l u T ω) ω)) := by
    funext ω
    have hle : (scalarInteriorExit S.path l u T ω : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω)
    simp only [stoppedProcess,min_eq_right hle,WithTop.untopA,WithTop.untopD_coe]
    rfl
  have hm : StronglyMeasurable (fun ω => F (scalarInteriorExit S.path l u T ω)
      (fun _ => S.path (scalarInteriorExit S.path l u T ω) ω)) := by
    rw [← heq]
    exact (hstop T).mono (ℱ.le T)
  obtain ⟨D,hD⟩ := (scalarTimeSpaceCarrier_compact l u T).exists_bound_of_continuousOn J.continuous_value.continuousOn
  exact Integrable.of_bound hm.aestronglyMeasurable D (Eventually.of_forall fun ω =>
    hD _ (mem_scalarTimeSpaceCarrier l u _ T _
      (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T ω)
      (S.prefix_bounds hT hlx hxu ω le_rfl)))
end ScalarStoppedPrefixSDE
end InterlacingDiffusions.Stochastic
