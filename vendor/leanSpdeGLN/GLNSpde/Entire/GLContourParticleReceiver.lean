import GLNSpde.Entire.GLParticleISDE
import GLNSpde.Entire.GLPositiveTimeMass
import GLNSpde.Entire.GLResidual
import GLNSpde.Stochastic.BoundedLocalMartingale
import InterlacingDiffusions.Stochastic.ContinuousClosedExit

/-! Receive the local martingales obtained from moving contours on positive
entire-function paths into the pinned ISDE Brownian reconstruction. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open LaguerreGeneral.Internal MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde

open Draft

/-- Recover the enhanced particle path from its positive entire-function path. -/
def glEntireToISDEPath : Path LPPlus ≃ₜ Path ISDE.OmegaPlus :=
  positiveCanonicalPathHomeomorph.symm.trans positiveISDEPathHomeomorph

@[simp] theorem glEntireToISDEPath_apply (p : Path LPPlus) (t : Time) :
    glEntireToISDEPath p t = positiveISDEOmega (positiveCanonicalHomeomorph.symm (p t)) := rfl

/-- The homeomorphism recovers the enhanced past from the entire-function past. -/
theorem comap_glEntireToISDEPath_past (t : Time) :
    (ISDE.pathFiltration t).comap glEntireToISDEPath ≤ pathFiltration (S := LPPlus) t := by
  rw [ISDE.pathFiltration, Filtration.natural_eq_comap, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro r
  exact ((positiveISDEOmegaHomeomorph.continuous.measurable.comp
    (positiveCanonicalHomeomorph.symm.continuous.measurable.comp
      (pathFiltration_measurable_eval r.val t r.property))).comap_le)

/-- The two canonical laws are images of the same enhanced GL law. -/
theorem map_glEntireToISDEPath (μ : PathLaw UpsilonPlus) :
    (positiveCanonicalPathLaw μ).toMeasure.map glEntireToISDEPath =
      (positiveISDEPathLaw μ).toMeasure := by
  rw [positiveCanonicalPathLaw, positiveISDEPathLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map glEntireToISDEPath.measurable
      positiveCanonicalPathHomeomorph.measurable]
  congr 1
  funext p
  simp [glEntireToISDEPath]

local notation "μE[" θ "," v "]" =>
  (positiveCanonicalPathLaw (glBoundaryPathFamily θ v) : Measure (Path LPPlus))

local notation "FE[" θ "," v "]" => relativeFiltration (μE[θ,v]) pathFiltration

set_option maxHeartbeats 1000000 in
/-- Continuous contour versions of the particle residual and bracket yield
exactly the raw finite-prefix stopped tests used in the pinned Brownian
reconstruction. The localization controls the residual and enhanced trace
simultaneously. -/
theorem glBoundaryISDELaw_hasLocalResidualMartingales_of_entireLocalResiduals
    (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1)
    (J : ℕ → Path LPPlus → Path ℝ) (A : ℕ → ℕ → Path LPPlus → Path ℝ)
    (hJa : ∀ i, StronglyAdapted FE[θ,v] (fun t p => J i p t))
    (hAa : ∀ i j, StronglyAdapted FE[θ,v] (fun t p => A i j p t))
    (hJ : ∀ᵐ p ∂μE[θ,v], ∀ i t,
      J i p t = ISDE.enhancedParticleResidual (-θ) i t (glEntireToISDEPath p))
    (hA : ∀ᵐ p ∂μE[θ,v], ∀ i j t,
      A i j p t = ISDE.enhancedParticleBracket i j t (glEntireToISDEPath p))
    (hLoc : ∀ i, isLocalMartingale μE[θ,v] FE[θ,v] (fun t p => J i p t))
    (hComp : ∀ i j, isLocalMartingale μE[θ,v] FE[θ,v]
      (fun t p => J i p t * J j p t - A i j p t)) (K : ℕ) :
    ISDE.HasLocalResidualMartingales (-θ) K
      (positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure := by
  let Q := glEntireToISDEPath
  let μ := (positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure
  let F := FE[θ,v]
  let Y := ISDE.enhancedParticleResidual (-θ)
  let a := positiveISDEOmega v
  let R (m : ℕ) := (ISDE.gamma a : ℝ) + m + 1
  let q (m : ℕ) := ISDE.residualTraceSensor K Y (R m)
  let τ (m : ℕ) := boundedClosedExitTime (q m) (m : Time)
  have hLaw : μE[θ,v].map Q = μ := map_glEntireToISDEPath _
  have hPull {G : ISDE.Path ISDE.OmegaPlus → Prop} (hG : ∀ᵐ p ∂μ, G p) :
      ∀ᵐ p ∂μE[θ,v], G (Q p) := ae_of_ae_map Q.measurable.aemeasurable (hLaw.symm ▸ hG)
  have hQF (t : Time) : (ISDE.pathFiltration t).comap Q ≤ F t :=
    (comap_glEntireToISDEPath_past t).trans (le_relativeFiltration _ _ t)
  have hInit : ∀ᵐ p ∂μ, p 0 = a := ae_glBoundaryISDELaw_initial θ v
  have hStrict := ae_glBoundaryISDELaw_strict θ v hv
  have hYa : ∀ i, StronglyAdapted ISDE.pathFiltration (Y i) :=
    ISDE.stronglyAdapted_enhancedParticleResidual (-θ)
  have hYc : ∀ᵐ p ∂μ, ∀ i, Continuous (fun t => Y i t p) :=
    hStrict.mono fun p hp i => ISDE.continuous_enhancedParticleResidual_along_strict (-θ) i p hp
  have hqa (m : ℕ) := ISDE.stronglyAdapted_residualTraceSensor K Y hYa (R m)
  have hqc (m : ℕ) : ∀ᵐ p ∂μ, Continuous (fun t => q m t p) :=
    hYc.mono fun p hp => ISDE.continuous_residualTraceSensor K Y p (fun i _ => hp i) (R m)
  have hRinit (m : ℕ) : (ISDE.gamma a : ℝ) ≤ R m := by
    dsimp [R]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hRnonneg (m : ℕ) : 0 ≤ R m := (ISDE.gamma a).coe_nonneg.trans (hRinit m)
  have hRmono : StrictMono R := by
    intro m n hmn
    dsimp [R]
    gcongr
  have hRinf : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun m : ℕ => (m : ℝ)) _ tendsto_natCast_atTop_atTop
    intro m
    dsimp [R]
    linarith [(ISDE.gamma a).coe_nonneg]
  obtain ⟨S, hSm, hS⟩ := ISDE.exists_residualTraceSizeVersion (μ := μ) K Y hYa
    (hYc.mono fun p hp i _ => hp i)
  let qE (m : ℕ) (t : Time) (p : Path LPPlus) := R m - S (Q p) t
  let τE (m : ℕ) := boundedClosedExitTime (qE m) (m : Time)
  have hqEa (m : ℕ) : StronglyAdapted F (qE m) := by
    apply stronglyAdapted_of_measurable_modifications _ pathFiltration
    · intro t
      exact measurable_const.sub ((ContinuousMap.measurable_eval t).comp (hSm.comp Q.measurable))
    · intro t
      refine ⟨fun p => q m t (Q p), (hqa m t).comp_measurable
        (measurable_iff_comap_le.mpr (comap_glEntireToISDEPath_past t)), ?_⟩
      exact (hPull hS).mono fun p hp => congrArg (R m - ·) (hp t)
  have hτEa (m : ℕ) : IsStoppingTime F (fun p => (τE m p : WithTop Time)) :=
    InterlacingDiffusions.Stochastic.boundedClosedExitTime_isStoppingTime_of_continuous
      F (qE m) (hqEa m) (fun p => continuous_const.sub (S (Q p)).continuous) (m : Time)
  have hτEq (m : ℕ) : ∀ᵐ p ∂μE[θ,v], τE m p = τ m (Q p) := by
    filter_upwards [hPull hS] with p hp
    have he (t : Time) : qE m t p = q m t (Q p) := congrArg (R m - ·) (hp t)
    unfold τE τ boundedClosedExitTime
    congr 1
    ext t
    change (t ≤ (m : Time) ∧ qE m t p ≤ 0) ∨ t = (m : Time) ↔
      (t ≤ (m : Time) ∧ q m t (Q p) ≤ 0) ∨ t = (m : Time)
    rw [he]
  have hB (m : ℕ) : ∀ᵐ p ∂μE[θ,v], ∀ t ≤ τE m p,
      (∀ i < K, ‖Y i t (Q p)‖ ≤ R m) ∧ (ISDE.gamma (Q p t) : ℝ) ≤ R m := by
    filter_upwards [hPull hYc, hPull hInit, hτEq m] with p hp h0 he t ht
    have htime : t ≤ τ m (Q p) := he ▸ ht
    exact ISDE.residualTraceSize_bounds K Y (Q p) (fun i _ => hp i)
      (fun i _ => ISDE.enhancedParticleResidual_zero (-θ) i (Q p))
      (h0.symm ▸ hRinit m) (m : Time) t htime
  have hSend (m : ℕ) (N : Process (Path LPPlus) ℝ) (M : Process (ISDE.Path ISDE.OmegaPlus) ℝ)
      (hNa : StronglyAdapted F N) (hNc : ∀ p, Continuous (fun t => N t p))
      (hN : isLocalMartingale μE[θ,v] F N)
      (hMa : StronglyAdapted ISDE.pathFiltration M)
      (hMc : ∀ᵐ p ∂μ, Continuous (fun t => M t p))
      (hEq : ∀ᵐ p ∂μE[θ,v], ∀ t, N t p = M t (Q p))
      (C : ℝ) (hC : ∀ᵐ p ∂μE[θ,v], ∀ t ≤ τE m p, ‖N t p‖ ≤ C) :
      Martingale (ISDE.Finite.closedExitStopped (q m) (m : Time) M) ISDE.pathFiltration μ := by
    rw [← hLaw]
    have hZa := ISDE.Finite.stronglyAdapted_closedExitStopped ISDE.pathFiltration (q m) (hqa m)
      (m : Time) M hMa
    apply martingale_of_map Q.measurable hQF hZa
    have hm := martingale_stoppedLocal_of_ae_uniformBound hNa hNc hN (hτEa m) C
      (hC.mono fun p hp t ht => hp t (WithTop.coe_le_coe.mp ht))
    apply hm.congr (fun t => (hZa t).comp_measurable (measurable_iff_comap_le.mpr (hQF t)))
    intro t
    filter_upwards [hEq, hτEq m,
      hPull (ISDE.Finite.ae_closedExitStopped_eq (q m) (m : Time) (hqc m) M hMc)] with p hp he hStop
    rw [ISDE.stoppedProcess_coeTime_apply, hp, he]
    exact (hStop t).symm
  refine ⟨R, hRmono, hRinf, ?_, ?_, ?_⟩
  · filter_upwards [hInit, hS] with p h0 hp
    refine ⟨fun m => h0.symm ▸ hRinit m, ?_⟩
    exact (ISDE.tendsto_atTop_cappedUpwardHitTime (S p) hRinf
      tendsto_natCast_atTop_atTop).congr (fun m =>
        (ISDE.rawResidualClock_eq_cappedUpwardHitTime K Y p (S p) hp (m : Time) (R m)).symm)
  · intro m i hi
    exact hSend m (fun t p => J i p t) (Y i) (hJa i) (fun p => (J i p).continuous)
      (hLoc i) (hYa i) (hYc.mono fun _ hp => hp i) (hJ.mono fun _ hp => hp i) (R m)
      (by
        filter_upwards [hJ, hB m] with p hp hb t ht
        rw [hp]
        exact (hb t ht).1 i hi)
  · intro m i j hi hj
    let M := ISDE.compensatedResidualProduct Y i j
    let N (t : Time) (p : Path LPPlus) := J i p t * J j p t - A i j p t
    have he : ∀ᵐ p ∂μE[θ,v], ∀ t, N t p = M t (Q p) := by
      filter_upwards [hJ, hA] with p hp ha t
      simp only [M, N, Y, Q, ISDE.compensatedResidualProduct, hp i t, hp j t, ha i j t]
    apply hSend m N M (((hJa i).mul (hJa j)).sub (hAa i j))
      (fun p => (((J i p).continuous).mul (J j p).continuous).sub (A i j p).continuous)
      (hComp i j) (ISDE.stronglyAdapted_compensatedResidualProduct Y hYa i j)
      (hYc.mono fun p hp => ISDE.continuous_compensatedResidualProduct Y i j p (hp i) (hp j)) he
      (R m ^ 2 + R m ^ 2 * (m : ℝ))
    filter_upwards [he, hB m, hτEq m] with p hp hb hτ t ht
    have hbt := (hb t ht).1
    have htCap : t ≤ (m : Time) :=
      (hτ ▸ ht).trans (boundedClosedExitTime_le _ _ _)
    have hProd : ‖Y i t (Q p) * Y j t (Q p)‖ ≤ R m ^ 2 := by
      rw [norm_mul, pow_two]
      exact mul_le_mul (hbt i hi) (hbt j hj) (norm_nonneg _) (hRnonneg m)
    have hBracket := ISDE.norm_enhancedParticleBracket_le_of_trace_bound i j (Q p) t
      (fun u hu => (hb u (hu.trans ht)).2)
    rw [hp]
    exact (norm_sub_le _ _).trans (add_le_add hProd
      (hBracket.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast htCap) (sq_nonneg _))))

/-- Brownian reconstruction on the actual GL law from the moving-contour
particle characteristics. The exact positive-time mass is already checked. -/
theorem glParticleISDE_of_entireLocalResiduals (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1)
    (J : ℕ → Path LPPlus → Path ℝ) (A : ℕ → ℕ → Path LPPlus → Path ℝ)
    (hJa : ∀ i, StronglyAdapted FE[θ,v] (fun t p => J i p t))
    (hAa : ∀ i j, StronglyAdapted FE[θ,v] (fun t p => A i j p t))
    (hJ : ∀ᵐ p ∂μE[θ,v], ∀ i t,
      J i p t = ISDE.enhancedParticleResidual (-θ) i t (glEntireToISDEPath p))
    (hA : ∀ᵐ p ∂μE[θ,v], ∀ i j t,
      A i j p t = ISDE.enhancedParticleBracket i j t (glEntireToISDEPath p))
    (hLoc : ∀ i, isLocalMartingale μE[θ,v] FE[θ,v] (fun t p => J i p t))
    (hComp : ∀ i j, isLocalMartingale μE[θ,v] FE[θ,v]
      (fun t p => J i p t * J j p t - A i j p t)) :
    solvesSDE (glBoundaryPathFamily θ v) (fun u => u.val.1) (fun u => u.val.1)
      (glParticleDrift θ) :=
  glParticleISDE_of_localResiduals_and_exactMass θ v hv
    (glBoundaryISDELaw_hasLocalResidualMartingales_of_entireLocalResiduals θ v hv
      J A hJa hAa hJ hA hLoc hComp)
    (glBoundaryPathLaw_ae_exactMass_positive θ v)

end GLNSpde
