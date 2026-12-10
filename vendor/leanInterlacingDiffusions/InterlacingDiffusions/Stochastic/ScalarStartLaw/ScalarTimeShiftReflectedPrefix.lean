module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftMovingWalls
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension

/-! The actual moving-wall reflected SDE restarts through its remaining
cutoff, with genuine increments of its original contact regulators. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : Ω → C(ℝ≥0,ℝ)} {cutoff r : Ω → ℝ≥0}

/-- Rebase a genuine reflected prefix at a finite stopping time before
its cutoff. The restarted path, walls, diffusion/noise, drift and both
regulators are the original ones translated at the actual clock. -/
def ReflectedPrefixEquation.stoppingShift
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u cutoff)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hrCut : ∀ᵐ ω ∂P, r ω ≤ cutoff ω) :
    ReflectedPrefixEquation P (fun t ω => brownianFuture B r ω t)
      (brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr) (stoppedShiftFiltration ℱ r hr)
      (brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr)
      (fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr hst)
      σ b (fun ω => restartContinuous (l ω) (r ω)) (fun ω => restartContinuous (u ω) (r ω))
      (fun ω => cutoff ω-r ω) := by
  let X := stoppedShiftIntegrand S.path r
  let K := stoppedShiftIntegrand S.noise r
  let D := stoppedShiftIntegrand S.drift r
  let L := fun ω => restartRegulator (S.lowerPush ω) (r ω)
  let U := fun ω => restartRegulator (S.upperPush ω) (r ω)
  let F := fun t ω => S.lowerPush ω t - S.upperPush ω t
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω) :=
    (S.continuous_lower.and S.continuous_upper).mono fun _ h => h.1.sub h.2
  have hFs := stoppedShiftIntegrand_adapted F S.regulator_adapted hFc hNull hr
  have hNet : StronglyAdapted (stoppedShiftFiltration ℱ r hr) (fun t ω => L ω t - U ω t) := by
    intro t
    have h0 := (hFs 0).mono ((stoppedShiftFiltration ℱ r hr).mono (zero_le : 0 ≤ t))
    convert (hFs t).sub h0 using 1
    funext ω
    simp only [L, U, F, stoppedShiftIntegrand, restartRegulator_apply, Pi.sub_apply, add_zero]
    ring
  have hBefore (ω : Ω) (hs : r ω ≤ cutoff ω) (t : ℝ≥0) (ht : t ≤ cutoff ω-r ω) :
      r ω+t ≤ cutoff ω :=
    (add_le_add_right ht (r ω)).trans_eq (add_tsub_cancel_of_le hs)
  refine {
    path := X
    noise := K
    drift := D
    lowerPush := L
    upperPush := U
    adapted := stoppedShiftIntegrand_adapted S.path S.adapted S.continuous_path hNull hr
    continuous_path := stoppedShiftIntegrand_continuous S.path S.continuous_path r
    continuous_lower := S.continuous_lower.mono fun ω h => continuous_restartRegulator _ h (r ω)
    continuous_upper := S.continuous_upper.mono fun ω h => continuous_restartRegulator _ h (r ω)
    lower_zero := Eventually.of_forall fun ω => by simp [L]
    upper_zero := Eventually.of_forall fun ω => by simp [U]
    regulator_adapted := hNet
    lower_bound := ?_
    upper_bound := ?_
    lower_contact := ?_
    upper_contact := ?_
    noise_adapted := stoppedShiftIntegrand_adapted S.noise S.noise_adapted S.noise_continuous hNull hr
    noise_continuous := stoppedShiftIntegrand_continuous S.noise S.noise_continuous r
    drift_adapted := stoppedShiftIntegrand_adapted S.drift S.drift_adapted S.drift_continuous hNull hr
    drift_continuous := stoppedShiftIntegrand_continuous S.drift S.drift_continuous r
    drift_integrable := ?_
    noise_prefix := ?_
    drift_prefix := ?_
    integral_equation := ?_ }
  · filter_upwards [S.lower_bound,hrCut] with ω h hs t ht
    exact h (r ω+t) (hBefore ω hs t ht)
  · filter_upwards [S.upper_bound,hrCut] with ω h hs t ht
    exact h (r ω+t) (hBefore ω hs t ht)
  · filter_upwards [S.lower_contact,S.continuous_lower,S.continuous_path,hrCut] with ω h hL hc hs
    exact restartRegulator_contact_on_prefix (S.lowerPush ω) hL (fun t => S.path t ω)
      (l ω) hc (l ω).continuous (r ω) (cutoff ω) hs h
  · filter_upwards [S.upper_contact,S.continuous_upper,S.continuous_path,hrCut] with ω h hU hc hs
    exact restartRegulator_contact_on_prefix (S.upperPush ω) hU (fun t => S.path t ω)
      (u ω) hc (u ω).continuous (r ω) (cutoff ω) hs h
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
    simp only [X,D,L,U,stoppedShiftIntegrand,restartRegulator_apply,add_zero]
    change S.path (r ω+t) ω - S.path (r ω) ω -
      (∫ z in Ioc (0 : ℝ) (t : ℝ), S.drift (r ω+z.toNNReal) ω) -
      ((S.lowerPush ω (r ω+t)-S.lowerPush ω (r ω)) -
        (S.upperPush ω (r ω+t)-S.upperPush ω (r ω))) =
      stoppedShiftLocalIto hB hBa hind hNull S.noise S.noise_adapted S.noise_continuous hr t ω
    linarith only [h0,h1,hd,hShift t]

@[simp] theorem ReflectedPrefixEquation.stoppingShift_path
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u cutoff)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hrCut : ∀ᵐ ω ∂P, r ω ≤ cutoff ω) (t : ℝ≥0) (ω : Ω) :
    (S.stoppingShift hNull hr hrCut).path t ω = S.path (r ω+t) ω := rfl

@[simp] theorem ReflectedPrefixEquation.stoppingShift_lowerPush
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u cutoff)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hrCut : ∀ᵐ ω ∂P, r ω ≤ cutoff ω) (t : ℝ≥0) (ω : Ω) :
    (S.stoppingShift hNull hr hrCut).lowerPush ω t =
      S.lowerPush ω (r ω+t) - S.lowerPush ω (r ω) := rfl

@[simp] theorem ReflectedPrefixEquation.stoppingShift_upperPush
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u cutoff)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hrCut : ∀ᵐ ω ∂P, r ω ≤ cutoff ω) (t : ℝ≥0) (ω : Ω) :
    (S.stoppingShift hNull hr hrCut).upperPush ω t =
      S.upperPush ω (r ω+t) - S.upperPush ω (r ω) := rfl

end InterlacingDiffusions.Stochastic
