module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShift
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftClock
public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorSDE
public import MatrixBougerol.ContinuousPredictableL2

/-! The shifted SDE on a surviving compact prefix uses the actual starting
state, Brownian shift, coefficient continuations and remaining clock. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift
open MatrixBougerol.ContinuousPredictableL2

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Rebase the Lebesgue drift integral at the deterministic shift time. -/
theorem scalarDriftIntegral_timeShift (K : ℝ≥0 → ℝ) (hK : Continuous K) (s t : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) ((s+t : ℝ≥0) : ℝ), K r.toNNReal) -
      (∫ r in Ioc (0 : ℝ) (s : ℝ), K r.toNNReal) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), K (s+r.toNNReal) := by
  let f := fun r : ℝ => K r.toNNReal
  have hc : Continuous f := hK.comp continuous_real_toNNReal
  calc
    _ = (∫ r in (0 : ℝ)..((s+t : ℝ≥0) : ℝ), f r) - ∫ r in (0 : ℝ)..(s : ℝ), f r := by
      rw [intervalIntegral.integral_of_le (s+t).coe_nonneg,
        intervalIntegral.integral_of_le s.coe_nonneg]
    _ = ∫ r in (s : ℝ)..((s+t : ℝ≥0) : ℝ), f r :=
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    _ = ∫ r in (0 : ℝ)..(t : ℝ), f ((s : ℝ)+r) := by
      simpa only [zero_add, add_zero, NNReal.coe_add] using
        (intervalIntegral.integral_comp_add_left f (s : ℝ) (a := (0 : ℝ)) (b := (t : ℝ))).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have h : ((s : ℝ)+r).toNNReal = s+r.toNNReal := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hr.1.le),
          NNReal.coe_add, Real.coe_toNNReal _ hr.1.le]
      exact congrArg K h

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}

/-- The real stochastic integral of a compact stopped source solution equals
the canonical integral of its noise, using the actual terminal L² classes. -/
theorem scalarStoppedPrefixSDE_canonicalIntegral
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T) :
    ∀ᵐ ω ∂P, ∀ t, S.integral t ω = continuousLocalIto hB ℱ hBa hind S.noise
        S.noise_adapted S.noise_continuous t ω := by
  let J := continuousLocalIto hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous
  have hJc := (continuousLocalIto_spec hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous).2.1
  refine continuous_process_indistinguishable S.integral J S.integral_continuous hJc ?_
  intro t
  obtain ⟨H,hH,hI⟩ := S.integral_terminal t
  have hp : MemLp (horizonIntegrand S.noise t) 2 (volume.prod P) := (Lp.memLp H.val).ae_eq hH
  let G := continuousPredictableL2Input ℱ S.noise S.noise_adapted S.noise_continuous t hp
  have hHG : H = G := Subtype.ext (Lp.ext (hH.trans
    (continuousPredictableL2Input_coeFn ℱ S.noise S.noise_adapted S.noise_continuous t hp).symm))
  rw [hHG] at hI
  exact hI.trans (continuousLocalIto_terminal_of_memLp hB ℱ hBa hind S.noise
    S.noise_adapted S.noise_continuous t hp).symm

/-- The original compact solution restarts on the actual remaining path.
The canonical integral uses the shifted noise, which equals the original
coefficient on the restarted prefix. -/
theorem scalarStoppedPrefixSDE_timeShift
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, s ≤ scalarInteriorExit S.path l u T ω → ∀ t,
      t ≤ scalarInteriorExit (fun r ω => S.path (s+r) ω) l u (T-s) ω →
      S.noise (s+t) ω = σ (S.path (s+t) ω) ∧
      S.path (s+t) ω = S.path s ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), b (S.path (s+r.toNNReal) ω)) +
        continuousLocalIto (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
          (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s)
          (shiftedIntegrand S.noise s) (shiftedIntegrand_adapted ℱ S.noise S.noise_adapted s)
          (shiftedIntegrand_continuous S.noise S.noise_continuous s) t ω := by
  have hshift := continuousLocalIto_timeShift hB ℱ hBa hind S.noise S.noise_adapted
    S.noise_continuous s
  filter_upwards [S.equation, S.noise_prefix, S.drift_prefix, S.drift_continuous,
    scalarStoppedPrefixSDE_canonicalIntegral S, hshift] with ω hEq hNoise hDrift hc hcan hShift
  intro hs t ht
  have hcap := scalarInteriorExit_timeShift S.path l u T s ω (S.continuous_path ω) hs
  rw [hcap] at ht
  have hu : s+t ≤ scalarInteriorExit S.path l u T ω := by
    calc
      s+t ≤ s+(scalarInteriorExit S.path l u T ω-s) := add_le_add_right ht s
      _ = _ := add_tsub_cancel_of_le hs
  refine ⟨hNoise (s+t) hu, ?_⟩
  have h1 := hEq (s+t) hu
  have h0 := hEq s hs
  rw [hcan (s+t)] at h1
  rw [hcan s] at h0
  have hf := scalarDriftIntegral_timeShift (fun r => S.drift r ω) hc s t
  have hd :
      (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift (s+r.toNNReal) ω) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (S.path (s+r.toNNReal) ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact hDrift (s+r.toNNReal) ((add_le_add_right
      (Real.toNNReal_le_iff_le_coe.mpr hr.2) s).trans hu)
  rw [hd] at hf
  linarith only [h0,h1,hf,hShift t]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
