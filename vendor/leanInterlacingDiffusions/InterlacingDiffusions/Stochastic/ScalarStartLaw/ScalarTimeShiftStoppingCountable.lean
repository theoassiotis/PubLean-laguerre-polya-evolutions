module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartFiltration
public import MatrixBougerol.CanonicalItoLeftSum
public import MatrixBougerol.CanonicalItoTimeShift

/-! Deterministic time-shift identities extend to countable stopping clocks
by agreement of their literal left sums on each clock-value event. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift
open MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.InitiallyKnownItoReversal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {r : Ω → ℝ≥0}

/-- The literal shifted process at a finite stopping clock. -/
def stoppedShiftIntegrand (K : ℝ≥0 → Ω → ℝ) (r : Ω → ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t ω => K (r ω+t) ω

/-- Evaluation of a progressive process at the finite shifted clock is
adapted to the actual stopped filtration. -/
theorem stoppedShiftIntegrand_adapted_of_progressive
    (K : ℝ≥0 → Ω → ℝ) (hK : IsStronglyProgressive ℱ K)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    StronglyAdapted (stoppedShiftFiltration ℱ r hr) (stoppedShiftIntegrand K r) := by
  intro t
  have hrt := isStoppingTime_nnreal_add_const hr t
  refine Measurable.stronglyMeasurable ?_
  change Measurable[hrt.measurableSpace] _
  convert measurable_stoppedValue hK hrt using 1
  funext ω
  simp only [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
    stoppedShiftIntegrand]

/-- On a complete initial sigma algebra, literal evaluation of an adapted,
almost surely continuous process is adapted on the shifted filtration. -/
theorem stoppedShiftIntegrand_adapted
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    StronglyAdapted (stoppedShiftFiltration ℱ r hr) (stoppedShiftIntegrand K r) := by
  classical
  let G : Set Ω := {ω | Continuous (fun t => K t ω)}
  have hN : P Gᶜ = 0 := ae_iff.mp hKc
  have hG : MeasurableSet[ℱ 0] G := (hNull _ hN).of_compl
  let F (t : ℝ≥0) := G.piecewise (K t) 0
  have hFa : StronglyAdapted ℱ F := fun t =>
    (hKa t).piecewise (ℱ.mono (zero_le : 0 ≤ t) _ hG) stronglyMeasurable_const
  have hFc (ω : Ω) : Continuous (fun t => F t ω) := by
    by_cases hω : ω ∈ G
    · change Continuous (fun t => K t ω) at hω
      simpa only [F, piecewise_eq_of_mem G _ _ hω] using hω
    · simp only [F, piecewise_eq_of_notMem G _ _ hω, Pi.zero_apply, continuous_const]
  have hshift := stoppedShiftIntegrand_adapted_of_progressive F
    (hFa.isStronglyProgressive_of_continuous hFc) hr
  intro t
  apply Measurable.stronglyMeasurable
  intro S hS
  have hSplit : stoppedShiftIntegrand K r t ⁻¹' S =
      (stoppedShiftIntegrand F r t ⁻¹' S ∩ G) ∪
      (stoppedShiftIntegrand K r t ⁻¹' S ∩ Gᶜ) := by
    ext ω
    by_cases hω : ω ∈ G <;> simp [hω, stoppedShiftIntegrand, F]
  rw [hSplit]
  exact ((hshift t).measurable hS).inter (le_stoppedShiftFiltration hr t _ hG) |>.union
    (le_stoppedShiftFiltration hr t _ (hNull _ (measure_mono_null inter_subset_right hN)))

theorem stoppedShiftIntegrand_continuous
    (K : ℝ≥0 → Ω → ℝ) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (r : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t => stoppedShiftIntegrand K r t ω) :=
  hKc.mono fun _ h => h.comp (continuous_const.add continuous_id)

variable [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

/-- The canonical integral on the actual Brownian future after a finite
stopping time, with the literal shifted integrand and filtration. -/
def stoppedShiftLocalIto
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (brownianFuture_isBrownianReal_of_stoppingTime hB hBa hind hr)
    (stoppedShiftFiltration ℱ r hr)
    (brownianFuture_stronglyAdapted_stoppedShiftFiltration hBa hB.cont hNull hr)
    (fun _ _ hst => brownianFuture_increment_indep_stoppedShiftFiltration hB hBa hind hr hst)
    (stoppedShiftIntegrand K r) (stoppedShiftIntegrand_adapted K hKa hKc hNull hr)
    (stoppedShiftIntegrand_continuous K hKc r)

theorem stoppedShiftLocalIto_continuous
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, Continuous (fun t => stoppedShiftLocalIto hB hBa hind hNull K hKa hKc hr t ω) :=
  (continuousLocalIto_spec _ _ _ _ _ _ _).2.1

theorem stoppedShiftLocalIto_leftSum_tendstoInMeasure
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (T : ℝ≥0) :
    TendstoInMeasure P
      (randomLeftSum (fun t ω => brownianFuture B r ω t) (stoppedShiftIntegrand K r) T)
      atTop (stoppedShiftLocalIto hB hBa hind hNull K hKa hKc hr T) :=
  continuousLocalIto_leftSum_tendstoInMeasure _ _ _ _ _ _ _ T

/-- The difference of the original canonical integral at a countable-range
stopping time and its later value is the actual restarted canonical integral. -/
theorem continuousLocalIto_stoppingShift_of_countable
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (hCount : (range r).Countable) :
    ∀ᵐ ω ∂P, ∀ t, continuousLocalIto hB ℱ hBa hind K hKa hKc (r ω+t) ω -
      continuousLocalIto hB ℱ hBa hind K hKa hKc (r ω) ω =
        stoppedShiftLocalIto hB hBa hind hNull K hKa hKc hr t ω := by
  let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
  let M := stoppedShiftLocalIto hB hBa hind hNull K hKa hKc hr
  let C := fun t ω => brownianFuture B r ω t
  let F := stoppedShiftIntegrand K r
  have hJc := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  refine continuous_process_indistinguishable (fun t ω => J (r ω+t) ω - J (r ω) ω)
    M (hJc.mono fun ω h => (h.comp (continuous_const.add continuous_id)).sub continuous_const)
    (stoppedShiftLocalIto_continuous hB hBa hind hNull K hKa hKc hr) ?_
  intro t
  have hMC := stoppedShiftLocalIto_leftSum_tendstoInMeasure hB hBa hind hNull K hKa hKc hr t
  have hLevel (d : ℝ≥0) (_ : d ∈ range r) :
      ∀ᵐ ω ∂P, r ω = d → J (r ω+t) ω - J (r ω) ω = M t ω := by
    let A := {ω | r ω = d}
    let Cd := shiftedBrownian B d
    let Fd := shiftedIntegrand K d
    let Md := continuousLocalIto (shiftedBrownian_isBrownian hB d) (shiftedFiltration ℱ d)
      (shiftedBrownian_adapted ℱ B hBa d) (shiftedBrownian_increment_indep ℱ B hind d)
      Fd (shiftedIntegrand_adapted ℱ K hKa d) (shiftedIntegrand_continuous K hKc d)
    have hMd := continuousLocalIto_leftSum_tendstoInMeasure (shiftedBrownian_isBrownian hB d)
      (shiftedFiltration ℱ d) (shiftedBrownian_adapted ℱ B hBa d)
      (shiftedBrownian_increment_indep ℱ B hind d) Fd
      (shiftedIntegrand_adapted ℱ K hKa d) (shiftedIntegrand_continuous K hKc d) t
    have hSum n : A.indicator (randomLeftSum C F t n) = A.indicator (randomLeftSum Cd Fd t n) := by
      funext ω
      by_cases hω : ω ∈ A
      · have he : r ω = d := hω
        simp only [indicator_of_mem hω, randomLeftSum, simpleItoSum, C, F, Cd, Fd,
          stoppedShiftIntegrand, brownianFuture, shiftedBrownian, shiftedIntegrand, he]
      · simp only [indicator_of_notMem hω]
    have hEq : A.indicator (M t) =ᵐ[P] A.indicator (Md t) := by
      apply tendstoInMeasure_ae_unique (hMC.indicator A)
      exact TendstoInMeasure.congr_left (fun n => EventuallyEq.of_eq (hSum n).symm) (hMd.indicator A)
    have hJd := continuousLocalIto_timeShift hB ℱ hBa hind K hKa hKc d
    filter_upwards [hEq,hJd] with ω hEq hJd hω
    have hmem : ω ∈ A := hω
    rw [indicator_of_mem hmem,indicator_of_mem hmem] at hEq
    rw [hω]
    exact (hJd t).trans hEq.symm
  filter_upwards [(ae_ball_iff hCount).2 hLevel] with ω hω
  exact hω (r ω) (mem_range_self ω) rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
