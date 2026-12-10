module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftUncappedClock
public import InterlacingDiffusions.Stochastic.OneWallHalfLineData
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall

/-! Actual restart for one-wall and freely evolving scalar equations. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

open ScalarStartLaw

/-- The artificial endpoint clock on a half line restarts with the
remaining time cap and the same endpoint. -/
theorem halfLineExitClock_stoppingShift {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (r : Ω → ℝ≥0) (ω : Ω) (hc : Continuous (fun t => X t ω))
    (hs : r ω ≤ halfLineExitClock right c X T ω) :
    halfLineExitClock right c (stoppedShiftIntegrand X r) (T-r ω) ω =
      halfLineExitClock right c X T ω-r ω := by
  cases right <;> exact boundedClosedExitTime_timeShift (halfLineSensor _ c X) T (r ω) ω
    (halfLineSensor_continuous _ c X ω hc) hs

/-- The exact same rebasing holds for the true possibly infinite
half-line hitting lifetime. -/
theorem halfLineLifetime_stoppingShift {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (r : Ω → ℝ≥0) (ω : Ω)
    (hs : (r ω : WithTop ℝ≥0) ≤ halfLineLifetime right c X ω) :
    (r ω : WithTop ℝ≥0) + halfLineLifetime right c (stoppedShiftIntegrand X r) ω =
      halfLineLifetime right c X ω := by
  cases right <;> exact firstHitInf_timeShift {t | halfLineSensor _ c X t ω ≤ 0} (r ω) hs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {wall : Ω → C(ℝ≥0,ℝ)} {isLower : Bool} {cutoff r : Ω → ℝ≥0}

/-- The literal one-wall prefix restarts at the stopped state and
retains its actual reflected contact measure, with the same orientation. -/
def OneWallPrefixEquation.stoppingShift
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall cutoff)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hrCut : ∀ᵐ ω ∂P, r ω ≤ cutoff ω) :
    OneWallPrefixEquation P (fun t ω => brownianFuture B r ω t)
      (brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr) (stoppedShiftFiltration ℱ r hr)
      (brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr)
      (fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr hst)
      σ b isLower (fun ω => restartContinuous (wall ω) (r ω))
      (fun ω => cutoff ω-r ω) := by
  let X := stoppedShiftIntegrand S.path r
  let K := stoppedShiftIntegrand S.noise r
  let D := stoppedShiftIntegrand S.drift r
  let R := fun ω => restartRegulator (S.push ω) (r ω)
  let F := fun t ω => S.push ω t
  have hBefore (ω : Ω) (hs : r ω ≤ cutoff ω) (t : ℝ≥0) (ht : t ≤ cutoff ω-r ω) :
      r ω+t ≤ cutoff ω :=
    (add_le_add_right ht (r ω)).trans_eq (add_tsub_cancel_of_le hs)
  have hP := stoppedShiftIntegrand_adapted F S.push_adapted S.continuous_push hNull hr
  have hRP : StronglyAdapted (stoppedShiftFiltration ℱ r hr) (fun t ω => R ω t) := by
    intro t
    have h0 := (hP 0).mono ((stoppedShiftFiltration ℱ r hr).mono (zero_le : 0 ≤ t))
    convert (hP t).sub h0 using 1
    funext ω
    simp only [R,F,stoppedShiftIntegrand,restartRegulator_apply,Pi.sub_apply,add_zero]
  refine {
    path := X
    noise := K
    drift := D
    push := R
    adapted := stoppedShiftIntegrand_adapted S.path S.adapted S.continuous_path hNull hr
    continuous_path := stoppedShiftIntegrand_continuous S.path S.continuous_path r
    continuous_push := S.continuous_push.mono fun ω h => continuous_restartRegulator _ h (r ω)
    push_zero := Eventually.of_forall fun ω => by simp [R]
    push_adapted := hRP
    wall_bound := ?_
    contact := ?_
    noise_adapted := stoppedShiftIntegrand_adapted S.noise S.noise_adapted S.noise_continuous hNull hr
    noise_continuous := stoppedShiftIntegrand_continuous S.noise S.noise_continuous r
    drift_adapted := stoppedShiftIntegrand_adapted S.drift S.drift_adapted S.drift_continuous hNull hr
    drift_continuous := stoppedShiftIntegrand_continuous S.drift S.drift_continuous r
    drift_integrable := ?_
    noise_prefix := ?_
    drift_prefix := ?_
    integral_equation := ?_ }
  · filter_upwards [S.wall_bound,hrCut] with ω h hs t ht
    exact h (r ω+t) (hBefore ω hs t ht)
  · filter_upwards [S.contact,S.continuous_push,S.continuous_path,hrCut] with ω h hR hc hs
    exact restartRegulator_contact_on_prefix (S.push ω) hR (fun t => S.path t ω)
      (wall ω) hc (wall ω).continuous (r ω) (cutoff ω) hs h
  · filter_upwards [stoppedShiftIntegrand_continuous S.drift S.drift_continuous r] with ω hc s t
    exact (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  · filter_upwards [S.noise_prefix,hrCut] with ω h hs t ht
    exact h (r ω+t) (hBefore ω hs t ht)
  · filter_upwards [S.drift_prefix,hrCut] with ω h hs t ht
    exact h (r ω+t) (hBefore ω hs t ht)
  · have hshift := continuousLocalIto_stoppingShift hB hBa hind hNull
        S.noise S.noise_adapted S.noise_continuous hr
    filter_upwards [S.integral_equation,S.drift_continuous,hshift,hrCut] with ω hEq hc hShift hs t ht
    have h0 := hEq (r ω) hs
    have h1 := hEq (r ω+t) (hBefore ω hs t ht)
    have hd := scalarDriftIntegral_timeShift (fun z => S.drift z ω) hc (r ω) t
    simp only [X,D,R,stoppedShiftIntegrand,restartRegulator_apply,add_zero]
    change S.path (r ω+t) ω - S.path (r ω) ω -
      (∫ z in Ioc (0 : ℝ) (t : ℝ), S.drift (r ω+z.toNNReal) ω) -
      (if isLower then S.push ω (r ω+t)-S.push ω (r ω)
        else -(S.push ω (r ω+t)-S.push ω (r ω))) =
      stoppedShiftLocalIto hB hBa hind hNull S.noise S.noise_adapted S.noise_continuous hr t ω
    cases isLower <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h0 h1 ⊢ <;>
      linarith only [h0,h1,hd,hShift t]

@[simp] theorem OneWallPrefixEquation.stoppingShift_path
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall cutoff)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hrCut : ∀ᵐ ω ∂P, r ω ≤ cutoff ω) (t : ℝ≥0) (ω : Ω) :
    (S.stoppingShift hNull hr hrCut).path t ω = S.path (r ω+t) ω := rfl

@[simp] theorem OneWallPrefixEquation.stoppingShift_push
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall cutoff)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hrCut : ∀ᵐ ω ∂P, r ω ≤ cutoff ω) (t : ℝ≥0) (ω : Ω) :
    (S.stoppingShift hNull hr hrCut).push ω t = S.push ω (r ω+t)-S.push ω (r ω) := rfl

/-- Restart an actual unreflected SDE on its remaining genuine prefix. -/
def UnreflectedPrefixEquation.stoppingShift
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hrCut : ∀ᵐ ω ∂P, r ω ≤ cutoff ω) :
    UnreflectedPrefixEquation P (fun t ω => brownianFuture B r ω t)
      (brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr) (stoppedShiftFiltration ℱ r hr)
      (brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr)
      (fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr hst)
      σ b (fun ω => cutoff ω-r ω) := by
  let X := stoppedShiftIntegrand S.path r
  let K := stoppedShiftIntegrand S.noise r
  let D := stoppedShiftIntegrand S.drift r
  have hBefore (ω : Ω) (hs : r ω ≤ cutoff ω) (t : ℝ≥0) (ht : t ≤ cutoff ω-r ω) :
      r ω+t ≤ cutoff ω :=
    (add_le_add_right ht (r ω)).trans_eq (add_tsub_cancel_of_le hs)
  refine {
    path := X
    noise := K
    drift := D
    adapted := stoppedShiftIntegrand_adapted S.path S.adapted S.continuous_path hNull hr
    continuous_path := stoppedShiftIntegrand_continuous S.path S.continuous_path r
    noise_adapted := stoppedShiftIntegrand_adapted S.noise S.noise_adapted S.noise_continuous hNull hr
    noise_continuous := stoppedShiftIntegrand_continuous S.noise S.noise_continuous r
    drift_adapted := stoppedShiftIntegrand_adapted S.drift S.drift_adapted S.drift_continuous hNull hr
    drift_continuous := stoppedShiftIntegrand_continuous S.drift S.drift_continuous r
    drift_integrable := ?_
    noise_prefix := ?_
    drift_prefix := ?_
    integral_equation := ?_ }
  · filter_upwards [stoppedShiftIntegrand_continuous S.drift S.drift_continuous r] with ω hc s t
    exact (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  · filter_upwards [S.noise_prefix,hrCut] with ω h hs t ht
    exact h (r ω+t) (hBefore ω hs t ht)
  · filter_upwards [S.drift_prefix,hrCut] with ω h hs t ht
    exact h (r ω+t) (hBefore ω hs t ht)
  · have hshift := continuousLocalIto_stoppingShift hB hBa hind hNull
        S.noise S.noise_adapted S.noise_continuous hr
    filter_upwards [S.integral_equation,S.drift_continuous,hshift,hrCut] with ω hEq hc hShift hs t ht
    have h0 := hEq (r ω) hs
    have h1 := hEq (r ω+t) (hBefore ω hs t ht)
    have hd := scalarDriftIntegral_timeShift (fun z => S.drift z ω) hc (r ω) t
    simp only [X,D,stoppedShiftIntegrand,add_zero]
    change S.path (r ω+t) ω - S.path (r ω) ω -
      (∫ z in Ioc (0 : ℝ) (t : ℝ), S.drift (r ω+z.toNNReal) ω) =
      stoppedShiftLocalIto hB hBa hind hNull S.noise S.noise_adapted S.noise_continuous hr t ω
    linarith only [h0,h1,hd,hShift t]

@[simp] theorem UnreflectedPrefixEquation.stoppingShift_path
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hrCut : ∀ᵐ ω ∂P, r ω ≤ cutoff ω) (t : ℝ≥0) (ω : Ω) :
    (S.stoppingShift hNull hr hrCut).path t ω = S.path (r ω+t) ω := rfl

end InterlacingDiffusions.Stochastic
