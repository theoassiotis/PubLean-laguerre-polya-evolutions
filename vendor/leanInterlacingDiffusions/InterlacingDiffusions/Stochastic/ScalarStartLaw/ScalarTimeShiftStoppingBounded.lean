module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStoppingEnergy
public import LaguerreEvolution.Internal.CountableStoppingApproximation

/-! Bounded-integrand Itô restart at an arbitrary finite stopping clock.
Countable approximations agree with the original integral, and the actual
left-sum energy bound passes to the clock limit by Fatou's lemma. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.InitiallyKnownItoReversal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

private theorem shiftedEval_clock_tendsto {K : ℝ≥0 → Ω → ℝ}
    {q : ℕ → Ω → ℝ≥0} {r : Ω → ℝ≥0} {ω : Ω}
    (hq : Tendsto (fun j => q j ω) atTop (𝓝 (r ω)))
    (hc : Continuous (fun t => K t ω)) (t : ℝ≥0) :
    Tendsto (fun j => stoppedShiftIntegrand K (q j) t ω) atTop
      (𝓝 (stoppedShiftIntegrand K r t ω)) :=
  (hc.tendsto _).comp (hq.add tendsto_const_nhds)

private theorem shiftedLeftSum_clock_tendsto
    (K : ℝ≥0 → Ω → ℝ) {q : ℕ → Ω → ℝ≥0} {r : Ω → ℝ≥0} {ω : Ω}
    (hq : Tendsto (fun j => q j ω) atTop (𝓝 (r ω)))
    (hKc : Continuous (fun t => K t ω)) (hBc : Continuous (fun t => B t ω))
    (T : ℝ≥0) (n : ℕ) :
    Tendsto (fun j => randomLeftSum (fun t ω => brownianFuture B (q j) ω t)
      (stoppedShiftIntegrand K (q j)) T n ω) atTop
      (𝓝 (randomLeftSum (fun t ω => brownianFuture B r ω t) (stoppedShiftIntegrand K r) T n ω)) := by
  have hC (t : ℝ≥0) :
      Tendsto (fun j => brownianFuture B (q j) ω t) atTop (𝓝 (brownianFuture B r ω t)) :=
    (shiftedEval_clock_tendsto hq hBc t).sub ((hBc.tendsto _).comp hq)
  unfold randomLeftSum simpleItoSum
  exact tendsto_finsetSum _ fun i _ =>
    (shiftedEval_clock_tendsto hq hKc _).mul ((hC _).sub (hC _))

private theorem scalarItoMeshError_clock_tendsto
    (K : ℝ≥0 → Ω → ℝ) {q : ℕ → Ω → ℝ≥0} {r : Ω → ℝ≥0} {z : ℝ × Ω}
    (hq : Tendsto (fun j => q j z.2) atTop (𝓝 (r z.2)))
    (hKc : Continuous (fun t => K t z.2)) (T : ℝ≥0) (n : ℕ) :
    Tendsto (fun j => scalarItoMeshError (stoppedShiftIntegrand K (q j)) T n z) atTop
      (𝓝 (scalarItoMeshError (stoppedShiftIntegrand K r) T n z)) := by
  unfold scalarItoMeshError
  refine Tendsto.pow (Tendsto.sub ?_ ?_) 2
  · unfold predictableStepFunction
    apply tendsto_finsetSum
    intro i _
    by_cases hz : z.1 ∈ Ioc (uniformItoTime T n i : ℝ) (uniformItoTime T n (i+1) : ℝ)
    · simpa only [indicator_of_mem hz] using shiftedEval_clock_tendsto hq hKc (uniformItoTime T n i)
    · simpa only [indicator_of_notMem hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · unfold horizonIntegrand
    by_cases hz : z ∈ itoTimeWindow T
    · simpa only [indicator_of_mem hz] using shiftedEval_clock_tendsto hq hKc z.1.toNNReal
    · simpa only [indicator_of_notMem hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- At any finite stopping clock the bounded-coefficient stochastic
integral restarts with the actual future Brownian motion and the
literal shifted process. The clock needs no deterministic upper bound. -/
theorem bounded_continuousLocalIto_stoppingShift
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C : ℝ≥0) (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hB ℱ hBa hind K hKa hKc (r ω+t) ω -
      continuousLocalIto hB ℱ hBa hind K hKa hKc (r ω) ω =
        stoppedShiftLocalIto hB hBa hind hNull K hKa hKc hr t ω := by
  let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
  let M := stoppedShiftLocalIto hB hBa hind hNull K hKa hKc hr
  have hJa := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1
  have hJc := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  refine continuous_process_indistinguishable (fun t ω => J (r ω+t) ω - J (r ω) ω)
    M (hJc.mono fun ω h => (h.comp (continuous_const.add continuous_id)).sub continuous_const)
    (stoppedShiftLocalIto_continuous hB hBa hind hNull K hKa hKc hr) ?_
  intro T
  let rj := fun (j : ℕ) ω => upwardTimeGrid j (r ω)
  have hrj j : IsStoppingTime ℱ (fun ω => (rj j ω : WithTop ℝ≥0)) :=
    upwardTimeGrid_isStoppingTime ℱ r hr j
  have hrjCount (j : ℕ) : (range (rj j)).Countable := by
    apply (countable_range (fun k : ℕ => (k : ℝ≥0) / ((j : ℝ≥0)+1))).mono
    rintro _ ⟨ω, rfl⟩
    exact ⟨Nat.ceil (((j : ℝ≥0)+1)*r ω),rfl⟩
  have hrjLim (ω : Ω) : Tendsto (fun j => rj j ω) atTop (𝓝 (r ω)) :=
    upwardTimeGrid_tendsto (r ω)
  let S := fun q => randomLeftSum (fun t ω => brownianFuture B q ω t) (stoppedShiftIntegrand K q) T
  let D := fun (q : Ω → ℝ≥0) ω => J (q ω+T) ω - J (q ω) ω
  let e := fun q n => scalarItoMeshError (stoppedShiftIntegrand K q) T n
  have hSm {q : Ω → ℝ≥0} (hq : IsStoppingTime ℱ (fun ω => (q ω : WithTop ℝ≥0))) n :
      AEStronglyMeasurable (S q n) P :=
    (randomLeftSum_measurable (stoppedShiftFiltration ℱ q hq)
      (brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hq)
      (stoppedShiftIntegrand K q) (stoppedShiftIntegrand_adapted K hKa hKc hNull hq) T n).aestronglyMeasurable
  have hDm {q : Ω → ℝ≥0} (hq : IsStoppingTime ℱ (fun ω => (q ω : WithTop ℝ≥0))) :
      AEStronglyMeasurable (D q) P := by
    have ha := stoppedShiftIntegrand_adapted J hJa hJc hNull hq
    have hm s := ((ha s).mono ((stoppedShiftFiltration ℱ q hq).le s)).aestronglyMeasurable (μ := P)
    simpa only [D, stoppedShiftIntegrand, Pi.sub_def, add_zero] using (hm T).sub (hm 0)
  have hEnergy {q : Ω → ℝ≥0} (hq : IsStoppingTime ℱ (fun ω => (q ω : WithTop ℝ≥0))) n :=
    scalarItoLeftSum_squareError (brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hq)
      (stoppedShiftFiltration ℱ q hq)
      (brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hq)
      (fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hq hst)
      (stoppedShiftIntegrand K q) (stoppedShiftIntegrand_adapted K hKa hKc hNull hq)
      (stoppedShiftIntegrand_continuous K hKc q) C T (hKb.mono fun _ hb t => hb _) n
  have hEj (j n : ℕ) :
      MemLp (fun ω => S (rj j) n ω - D (rj j) ω) 2 P ∧
      (∫ ω, (S (rj j) n ω - D (rj j) ω)^2 ∂P) = ∫ z, e (rj j) n z ∂volume.prod P := by
    have h := hEnergy (hrj j) n
    have he := (continuousLocalIto_stoppingShift_of_countable hB hBa hind hNull
      K hKa hKc (hrj j) (hrjCount j)).mono fun ω h => (h T).symm
    have hdiff := EventuallyEq.rfl.sub he (f := S (rj j) n) (g := S (rj j) n)
    exact ⟨h.1.ae_eq hdiff, (integral_congr_ae
      (hdiff.symm.mono fun _ h => congrArg (· ^ 2) h)).trans h.2.1⟩
  let v := ((itoTimeWindow (Ω := Ω) T).indicator (fun _ => ((C+C : ℝ≥0) : ℝ)))
  have hv : Integrable (fun z => (v z)^2) (volume.prod P) := (horizonBound_memLp_two T (C+C)).integrable_sq
  have hdom (q : Ω → ℝ≥0) (n : ℕ) : ∀ᵐ z ∂volume.prod P, ‖e q n z‖ ≤ (v z)^2 :=
    scalarItoMeshError_dominated (stoppedShiftIntegrand K q) C T n (hKb.mono fun _ hb t => hb _)
  have hELim (n : ℕ) : Tendsto (fun j => ∫ z, e (rj j) n z ∂volume.prod P) atTop
      (𝓝 (∫ z, e r n z ∂volume.prod P)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => (v z)^2)
      (fun j => (hEnergy (hrj j) n).2.2.aestronglyMeasurable) hv
      (fun j => hdom (rj j) n)
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hKc] with z hz
    exact scalarItoMeshError_clock_tendsto K (hrjLim z.2) hz T n
  have hESmall : Tendsto (fun n => ∫ z, e r n z ∂volume.prod P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun z => (v z)^2) (fun n => (hEnergy hr n).2.2.aestronglyMeasurable) hv (hdom r)
      ((predictableStepFunction_tendsto_ae (stoppedShiftIntegrand K r) T
        (stoppedShiftIntegrand_continuous K hKc r)).mono fun z hz => by
        let a := horizonIntegrand (stoppedShiftIntegrand K r) T z
        have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
        simpa only [e, scalarItoMeshError, a, sub_self, zero_pow (by decide : 2 ≠ 0)] using
          (hz.sub ha).pow 2)
    simpa only [integral_zero] using h
  have hFatou (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal ((S r n ω-D r ω)^2) ∂P) ≤
        ENNReal.ofReal (∫ z, e r n z ∂volume.prod P) := by
    let f := fun (j : ℕ) ω => ENNReal.ofReal ((S (rj j) n ω-D (rj j) ω)^2)
    have hf j : AEMeasurable (f j) P :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (((hSm (hrj j) n).sub (hDm (hrj j))).pow 2).aemeasurable
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun j => f j ω) atTop
        (𝓝 (ENNReal.ofReal ((S r n ω-D r ω)^2))) := by
      filter_upwards [hB.cont,hKc,hJc] with ω hb hk hj
      have hs := shiftedLeftSum_clock_tendsto K (hrjLim ω) hk hb T n
      have hd := (shiftedEval_clock_tendsto (hrjLim ω) hj T).sub ((hj.tendsto _).comp (hrjLim ω))
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((hs.sub hd).pow 2)
    have heq j : (∫⁻ ω, f j ω ∂P) = ENNReal.ofReal (∫ z, e (rj j) n z ∂volume.prod P) := by
      rw [← (hEj j n).2,
        ofReal_integral_eq_lintegral_ofReal (hEj j n).1.integrable_sq
          (Eventually.of_forall fun ω => sq_nonneg (S (rj j) n ω - D (rj j) ω))]
    calc
      _ = ∫⁻ ω, liminf (fun j => f j ω) atTop ∂P :=
        lintegral_congr_ae (hconv.mono fun _ h => h.liminf_eq.symm)
      _ ≤ liminf (fun j => ∫⁻ ω, f j ω ∂P) atTop := lintegral_liminf_le' hf
      _ = _ := by
        simp only [heq]
        exact ((ENNReal.continuous_ofReal.tendsto _).comp (hELim n)).liminf_eq
  have hInt n : Integrable (fun ω => (S r n ω-D r ω)^2) P := by
    refine ⟨((hSm hr n).sub (hDm hr)).pow 2, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω => sq_nonneg (S r n ω-D r ω))).mpr ?_⟩
    exact (hFatou n).trans_lt ENNReal.ofReal_lt_top
  have hLe n : (∫ ω, (S r n ω-D r ω)^2 ∂P) ≤ ∫ z, e r n z ∂volume.prod P := by
    have h := hFatou n
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt n)
      (Eventually.of_forall fun ω => sq_nonneg (S r n ω-D r ω))] at h
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp h
  have hS : TendstoInMeasure P (S r) atTop (D r) := by
    apply real_tendstoInMeasure_of_mean_square_tendsto
    · intro n
      exact (memLp_two_iff_integrable_sq ((hSm hr n).sub (hDm hr))).mpr (hInt n)
    · exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hLe hESmall
  exact tendstoInMeasure_ae_unique hS
    (stoppedShiftLocalIto_leftSum_tendstoInMeasure hB hBa hind hNull K hKa hKc hr T)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
