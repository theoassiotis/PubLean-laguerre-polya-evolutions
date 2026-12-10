module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStoppingBounded
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftRandomInitial
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftPrefix

/-! Restart of the local Itô integral and actual scalar equations at a
finite stopping time. Locality removes the amplitude bound on integrands. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  {r : Ω → ℝ≥0}

/-- The actual continuous local Itô integral at a finite stopping time
restarts with the literal shifted integrand and the recentered Brownian
path, simultaneously at all later times on one full-measure event. -/
theorem continuousLocalIto_stoppingShift
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hB ℱ hBa hind K hKa hKc (r ω+t) ω -
      continuousLocalIto hB ℱ hBa hind K hKa hKc (r ω) ω =
        stoppedShiftLocalIto hB hBa hind hNull K hKa hKc hr t ω := by
  let Kn := fun n t ω => realAmplitudeClip n (K t ω)
  have hna (n : ℕ) : StronglyAdapted ℱ (Kn n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t)
  have hnc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hnb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω)
  have hBounded n := bounded_continuousLocalIto_stoppingShift hB hBa hind hNull
    (Kn n) (hna n) (hnc n) n (hnb n) hr
  have hUnshifted n := continuousLocalIto_prefix_locality hB ℱ hBa hind K (Kn n)
    hKa (hna n) hKc (hnc n)
  have hShifted n := continuousLocalIto_prefix_locality
    (brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr)
    (stoppedShiftFiltration ℱ r hr)
    (brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr)
    (fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr hst)
    (stoppedShiftIntegrand K r) (stoppedShiftIntegrand (Kn n) r)
    (stoppedShiftIntegrand_adapted K hKa hKc hNull hr)
    (stoppedShiftIntegrand_adapted (Kn n) (hna n) (hnc n) hNull hr)
    (stoppedShiftIntegrand_continuous K hKc r) (stoppedShiftIntegrand_continuous (Kn n) (hnc n) r)
  filter_upwards [hKc, ae_all_iff.mpr hBounded, ae_all_iff.mpr hUnshifted,
    ae_all_iff.mpr hShifted] with ω hc hBounded hOld hNew t
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (r ω+t))).exists_bound_of_continuousOn
    hc.continuousOn
  let n : ℕ := ⌈D⌉₊
  have hclip (s : ℝ≥0) (hs : s ≤ r ω+t) : K s ω = Kn n s ω := by
    have hb := (hD s ⟨bot_le,hs⟩).trans (Nat.le_ceil D)
    exact (realAmplitudeClip_eq_of_bound n _ hb).symm
  have hclipShift (s : ℝ≥0) (hs : s ≤ t) :
      stoppedShiftIntegrand K r s ω = stoppedShiftIntegrand (Kn n) r s ω :=
    hclip (r ω+s) (add_le_add_right hs (r ω))
  have hOldTop := hOld n (r ω+t) hclip (r ω+t) le_rfl
  have hOldBase := hOld n (r ω+t) hclip (r ω) le_self_add
  have hNewT := hNew n t hclipShift t le_rfl
  change stoppedShiftLocalIto hB hBa hind hNull K hKa hKc hr t ω =
    stoppedShiftLocalIto hB hBa hind hNull (Kn n) (hna n) (hnc n) hr t ω at hNewT
  exact (congrArg₂ (· - ·) hOldTop hOldBase).trans ((hBounded n t).trans hNewT.symm)

variable {hB hBa hind}

/-- The actual global scalar SDE restarted after a finite stopping time
has the original stopped value as its random initial state. -/
def globalScalarSolution_stoppedShiftedRandomInitial
    {σ : ℝ → ℝ} {hσc : Continuous σ} {x : ℝ}
    (Z : GlobalScalarSolution P B hB ℱ hBa hind σ hσc x)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    RandomInitialScalarSolution P (fun t ω => brownianFuture B r ω t)
      (brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr) (stoppedShiftFiltration ℱ r hr)
      (brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr)
      (fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr hst)
      σ hσc (fun ω => Z.path (r ω) ω) where
  path := stoppedShiftIntegrand Z.path r
  adapted := stoppedShiftIntegrand_adapted_of_progressive Z.path
    (Z.adapted.isStronglyProgressive_of_continuous Z.continuous_path) hr
  continuous_path ω := (Z.continuous_path ω).comp (continuous_const.add continuous_id)
  initial ω := congrArg (fun t => Z.path t ω) (add_zero (r ω))
  equation := by
    let K := fun t ω => σ (Z.path t ω)
    have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (Z.adapted t)
    have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
      Eventually.of_forall fun ω => hσc.comp (Z.continuous_path ω)
    filter_upwards [Z.equation, continuousLocalIto_stoppingShift hB hBa hind hNull K hKa hKc hr]
      with ω hEq hShift t
    have hd := hShift t
    change Z.path (r ω+t) ω = Z.path (r ω) ω +
      stoppedShiftLocalIto hB hBa hind hNull K hKa hKc hr t ω
    linarith only [hEq (r ω+t), hEq (r ω), hd]

/-- Literal restart of an actual compact prefix on its survival event,
using the residual exit with its actual remaining cap. -/
theorem scalarStoppedPrefixSDE_stoppingShift
    {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, r ω ≤ scalarInteriorExit S.path l u T ω → ∀ t,
      t ≤ scalarInteriorExit (stoppedShiftIntegrand S.path r) l u (T-r ω) ω →
      S.noise (r ω+t) ω = σ (S.path (r ω+t) ω) ∧
      S.path (r ω+t) ω = S.path (r ω) ω +
        (∫ s in Ioc (0 : ℝ) (t : ℝ), b (S.path (r ω+s.toNNReal) ω)) +
        stoppedShiftLocalIto hB hBa hind hNull S.noise S.noise_adapted S.noise_continuous hr t ω := by
  have hshift := continuousLocalIto_stoppingShift hB hBa hind hNull
    S.noise S.noise_adapted S.noise_continuous hr
  filter_upwards [S.equation, S.noise_prefix, S.drift_prefix, S.drift_continuous,
    scalarStoppedPrefixSDE_canonicalIntegral S, hshift] with ω hEq hNoise hDrift hc hcan hShift
  intro hs t ht
  have hcap := scalarInteriorExit_timeShift S.path l u T (r ω) ω (S.continuous_path ω) hs
  change t ≤ scalarInteriorExit (fun s z => S.path (r ω+s) z) l u (T-r ω) ω at ht
  rw [hcap] at ht
  have hu : r ω+t ≤ scalarInteriorExit S.path l u T ω := by
    calc
      r ω+t ≤ r ω+(scalarInteriorExit S.path l u T ω-r ω) := add_le_add_right ht (r ω)
      _ = _ := add_tsub_cancel_of_le hs
  refine ⟨hNoise (r ω+t) hu, ?_⟩
  have h1 := hEq (r ω+t) hu
  have h0 := hEq (r ω) hs
  rw [hcan (r ω+t)] at h1
  rw [hcan (r ω)] at h0
  have hf := scalarDriftIntegral_timeShift (fun s => S.drift s ω) hc (r ω) t
  have hd :
      (∫ s in Ioc (0 : ℝ) (t : ℝ), S.drift (r ω+s.toNNReal) ω) =
        ∫ s in Ioc (0 : ℝ) (t : ℝ), b (S.path (r ω+s.toNNReal) ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact hDrift (r ω+s.toNNReal) ((add_le_add_right
      (Real.toNNReal_le_iff_le_coe.mpr hs.2) (r ω)).trans hu)
  rw [hd] at hf
  linarith only [h0,h1,hf,hShift t]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
