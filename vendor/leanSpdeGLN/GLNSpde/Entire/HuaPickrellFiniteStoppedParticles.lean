import GLNSpde.Entire.HuaPickrellISDEFinite
import GLNSpde.Entire.RiderValkoISDESDE
import GLNSpde.Entire.GLResidual
import GLNSpde.Finite.HPPolynomialIto
import GLNSpde.Stochastic.StoppedPathTests
import ISDE.Characteristic.FiniteDriverStoppedCovariation

/-! The first and compensated-product martingale tests of the actual
finite Cauchy particles, using a measurable pathwise bounded exit. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open LaguerreGeneral.Internal ISDE.Finite

namespace GLNSpde
open Draft

variable {N : ℕ}

/-- Raw finite-coordinate residual. Division by the rank transports
this to the enhanced law used in the paper. -/
def hpFiniteParticleResidual (s : ℂ) (i : Fin N) (t : Time) (p : Path (W N)) : ℝ :=
  (p t).val i - (p 0).val i - timeIntegral (fun r => hpFiniteDrift s (p r).val i) t

/-- The finite Brownian coordinate bracket has independent drivers. -/
def hpFiniteParticleBracket (i j : Fin N) (t : Time) (p : Path (W N)) : ℝ :=
  timeIntegral (fun r => if i = j then hpFiniteDiffusion (p r).val i * hpFiniteDiffusion (p r).val j else 0) t

private theorem measurable_hpFiniteDrift (s : ℂ) (i : Fin N) :
    Measurable (fun x : Fin N → ℝ => hpFiniteDrift s x i) := by
  unfold hpFiniteDrift finiteInteraction
  fun_prop

private theorem measurable_uncurry_hpFiniteParticleCoordinate (i : Fin N) :
    Measurable (fun z : Path (W N) × Time => (z.1 z.2).val i) := by
  have h : Continuous (fun z : Path (W N) × Time => z.1 z.2) := continuous_eval
  exact ((continuous_apply i).comp (continuous_subtype_val.comp h)).measurable

theorem measurable_uncurry_hpFiniteParticleResidual (s : ℂ) (i : Fin N) :
    Measurable (Function.uncurry (hpFiniteParticleResidual s i)) := by
  change Measurable (fun z : Time × Path (W N) => (z.2 z.1).val i - (z.2 0).val i - _)
  have h1 : Measurable (fun z : Time × Path (W N) => (z.2 z.1).val i) :=
    (measurable_uncurry_hpFiniteParticleCoordinate i).comp (measurable_snd.prodMk measurable_fst)
  have h0 : Measurable (fun z : Time × Path (W N) => (z.2 0).val i) :=
    (measurable_uncurry_hpFiniteParticleCoordinate i).comp (measurable_snd.prodMk measurable_const)
  refine (h1.sub h0).sub (measurable_uncurry_timePrimitive
    (fun (p : Path (W N)) r => hpFiniteDrift s (p r.toNNReal).val i) ?_)
  have hEval : Continuous (fun z : Path (W N) × Time => z.1 z.2) := continuous_eval
  exact (measurable_hpFiniteDrift s i).comp
    (measurable_subtype_coe.comp (hEval.measurable.comp
      (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))))

theorem measurable_uncurry_hpFiniteParticleBracket (i j : Fin N) :
    Measurable (Function.uncurry (hpFiniteParticleBracket i j)) := by
  have hc : Continuous (fun x : W N => if i = j then
      hpFiniteDiffusion x.val i * hpFiniteDiffusion x.val j else 0) := by
    split
    · exact (((continuous_apply i).comp continuous_hpFiniteDiffusion).comp continuous_subtype_val).mul
        (((continuous_apply j).comp continuous_hpFiniteDiffusion).comp continuous_subtype_val)
    · exact continuous_const
  exact ((continuous_path_timeIntegral hc).comp (continuous_snd.prodMk continuous_fst)).measurable

set_option maxHeartbeats 1600000 in
/-- Exact stopped canonical first and compensated-product tests on a
finite Cauchy law. The localization bounds the actual diffusion
coefficients and the statement holds even for tied initial rows. -/
theorem huaPickrellISDEFinitePointLaw_stoppedParticles (s : ℂ) (n : ℕ) (a : W (n+1))
    (q : Time → Path (W (n+1)) → ℝ) (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂(huaPickrellISDEFinitePointLaw s n a).toMeasure, Continuous (fun t => q t p))
    (T C : Time) (hBound : ∀ᵐ p ∂(huaPickrellISDEFinitePointLaw s n a).toMeasure,
      ∀ r ≤ boundedClosedExitTime q T p, ∀ k, ‖hpFiniteDiffusion (p r).val k‖ ≤ (C : ℝ))
    (i j : Fin (n+1)) :
    let μ := (huaPickrellISDEFinitePointLaw s n a).toMeasure
    let τ := boundedClosedExitTime q T
    let U (t : Time) (p : Path (W (n+1))) := hpFiniteParticleResidual s i (min t (τ p)) p
    let V (t : Time) (p : Path (W (n+1))) := U t p * hpFiniteParticleResidual s j (min t (τ p)) p -
      hpFiniteParticleBracket i j (min t (τ p)) p
    ((∀ t, Integrable (U t) μ) ∧
      ∀ p t, p ≤ t → ∀ A : Set (Path (W (n+1))), MeasurableSet[pathFiltration p] A →
        (∫ x in A, U t x ∂μ) = ∫ x in A, U p x ∂μ) ∧
    ((∀ t, Integrable (V t) μ) ∧
      ∀ p t, p ≤ t → ∀ A : Set (Path (W (n+1))), MeasurableSet[pathFiltration p] A →
        (∫ x in A, V t x ∂μ) = ∫ x in A, V p x ∂μ) := by
  let μ := (huaPickrellISDEFinitePointLaw s n a).toMeasure
  obtain ⟨Ω, mΩ, P, F, X, B, hX, hXlaw, hXa, _, hB, hInt, hEq⟩ :=
    (huaPickrellISDEFinitePointLaw_solvesSDE s n a).2
  let D := riderValkoSourceBasis hB
  let K (k : Fin (n+1)) (t : Time) (w : Ω) := hpFiniteDiffusion (X w t).val k
  have hXa' (t : Time) : Measurable[F t] (fun w => X w t) := by
    rw [BorelSpace.measurable_eq (α := W (n+1))]
    exact hXa t
  have hKa (k : Fin (n+1)) : StronglyAdapted F (K k) := fun t =>
    (((continuous_apply k).comp continuous_hpFiniteDiffusion).comp continuous_subtype_val).comp_stronglyMeasurable
      (hXa' t).stronglyMeasurable
  have hKc (k : Fin (n+1)) : ∀ᵐ w ∂P.toMeasure, Continuous (fun t => K k t w) := ae_of_all _ fun w =>
    (((continuous_apply k).comp continuous_hpFiniteDiffusion).comp continuous_subtype_val).comp (X w).continuous
  let J := diagonalCoordinateIto D K hKa hKc
  have hRep (k : Fin (n+1)) : ∀ᵐ w ∂P.toMeasure, ∀ t, hpFiniteParticleResidual s k t (X w) = J k t w := by
    have hAt (t : Time) : (fun w => hpFiniteParticleResidual s k t (X w)) =ᵐ[P.toMeasure] J k t :=
      dyadicItoSum_ae_eq_continuousLocalIto (D.brownian k) F (D.adapted k) (D.independent k)
        (K k) (hKa k) (hKc k) t (hEq k t)
    have hJ := (continuousLocalIto_spec (D.brownian k) F (D.adapted k) (D.independent k)
      (K k) (hKa k) (hKc k)).2.1
    let d := TopologicalSpace.denseSeq Time
    filter_upwards [hJ, hInt, ae_all_iff.mpr (fun m => hAt (d m))] with w hw hI hE
    have hI' (p t : ℝ) : IntervalIntegrable (fun r : ℝ => hpFiniteDrift s (X w r.toNNReal).val k) volume p t :=
      (hI k p).symm.trans (hI k t)
    have hIc := (intervalIntegral.continuous_primitive hI' 0).comp NNReal.continuous_coe
    have hCc := (continuous_apply k).comp (continuous_subtype_val.comp (X w).continuous)
    have hC : Continuous (fun t => hpFiniteParticleResidual s k t (X w)) := (hCc.sub continuous_const).sub hIc
    exact congrFun ((TopologicalSpace.denseRange_denseSeq Time).equalizer hC hw (funext hE))
  have hYa (t : Time) : @Measurable Ω (Path (W (n+1))) (F t) (pathFiltration t) X :=
    measurable_iff_comap_le.mpr (pathFiltration_comap_le F X hXa' t)
  let Q : Time → Ω → ℝ := fun t w => q t (X w)
  have hQa : StronglyAdapted F Q := fun t => ((hqa t).measurable.comp (hYa t)).stronglyMeasurable
  have hQc : ∀ᵐ w ∂P.toMeasure, Continuous (fun t => Q t w) := ae_of_ae_map hX.aemeasurable (hXlaw.symm ▸ hqc)
  have hQB : ∀ᵐ w ∂P.toMeasure, ∀ r ≤ boundedClosedExitTime Q T w, ∀ k, ‖K k r w‖ ≤ (C : ℝ) :=
    ae_of_ae_map hX.aemeasurable (hXlaw.symm ▸ hBound)
  let τ := boundedClosedExitTime q T
  let σ := boundedClosedExitTime Q T
  let U (t : Time) (p : Path (W (n+1))) := hpFiniteParticleResidual s i (min t (τ p)) p
  let V (t : Time) (p : Path (W (n+1))) := U t p * hpFiniteParticleResidual s j (min t (τ p)) p -
    hpFiniteParticleBracket i j (min t (τ p)) p
  let u (t : Time) (w : Ω) := J i (min t (σ w)) w
  let v (t : Time) (w : Ω) := u t w * J j (min t (σ w)) w - diagonalCoordinateBracket K i j (min t (σ w)) w
  have hτ : AEMeasurable τ μ := aemeasurable_boundedClosedExitTime pathFiltration q hqa hqc T
  have htime (t : Time) : AEMeasurable (fun p => (min t (τ p), p)) μ :=
    (aemeasurable_const.min hτ).prodMk measurable_id.aemeasurable
  have hUm (t : Time) : AEMeasurable (U t) μ :=
    (measurable_uncurry_hpFiniteParticleResidual s i).comp_aemeasurable (htime t)
  have hVm (t : Time) : AEMeasurable (V t) μ :=
    ((hUm t).mul ((measurable_uncurry_hpFiniteParticleResidual s j).comp_aemeasurable (htime t))).sub
      ((measurable_uncurry_hpFiniteParticleBracket i j).comp_aemeasurable (htime t))
  have hU (t : Time) : U t ∘ X =ᵐ[P.toMeasure] u t :=
    (hRep i).mono fun w hw => hw (min t (σ w))
  have hV (t : Time) : V t ∘ X =ᵐ[P.toMeasure] v t := by
    filter_upwards [hRep i, hRep j] with w hwi hwj
    let r := min t (σ w)
    change hpFiniteParticleResidual s i r (X w) * hpFiniteParticleResidual s j r (X w) -
      hpFiniteParticleBracket i j r (X w) = J i r w * J j r w - diagonalCoordinateBracket K i j r w
    rw [hwi r, hwj r]
    rfl
  obtain ⟨⟨huInt, huEq⟩, ⟨hvInt, hvEq⟩⟩ :=
    diagonalCoordinateIto_stopped_compensated_setIntegral_eq D K hKa hKc Q hQa hQc T C hQB i j
  have hTestsU := stoppedPathTests_map P.toMeasure F pathFiltration X hX hYa U
    (fun t => hXlaw.symm ▸ hUm t) u hU huInt huEq
  have hTestsV := stoppedPathTests_map P.toMeasure F pathFiltration X hX hYa V
    (fun t => hXlaw.symm ▸ hVm t) v hV hvInt hvEq
  rw [hXlaw] at hTestsU hTestsV
  exact ⟨hTestsU, hTestsV⟩

end GLNSpde
