import GLNSpde.Entire.GLFiniteEmbeddedResidual
import GLNSpde.Finite.ClosedGLStrictSupport
import GLNSpde.Finite.ClosedGLUniqueness
import GLNSpde.Stochastic.StoppedPathTests

/-! The exact bounded-exit martingale and covariation identities of the
finite scaled GL particles on the native enhanced path space. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open LaguerreGeneral.Internal ISDE.Finite

namespace GLNSpde
open Draft

private theorem measurable_embedUnscaledPath_past {N : ℕ} {Ω : Type}
    {mΩ : MeasurableSpace Ω} (F : Filtration Time mΩ) (X : Ω → Path (WPlus N))
    (hX : ∀ t, @Measurable Ω (WPlus N) (F t) (borel (WPlus N)) (fun ω => X ω t)) (s : Time) :
    @Measurable Ω (Path ISDE.OmegaPlus) (F s) (ISDE.pathFiltration s)
      (ISDE.embedUnscaledPath ∘ X) := by
  rw [measurable_iff_comap_le, ISDE.pathFiltration, Filtration.natural_eq_comap,
    MeasurableSpace.comap_comp]
  change MeasurableSpace.comap (fun (w : Ω) (r : Iic s) => ISDE.embedUnscaled (X w r)) inferInstance ≤ F s
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro r
  have h : Measurable[F r] (fun w => X w r) := by
    rw [BorelSpace.measurable_eq (α := WPlus N)]
    exact hX r
  exact (ISDE.continuous_embedUnscaled.measurable.comp (h.mono (F.mono r.property) le_rfl)).comap_le

set_option maxHeartbeats 2500000 in
/-- The two finite stopped identities, with the exact GL coordinate
residuals and the exact enhanced particle bracket. Only the original
coordinates on the stopped prefix need the bound. -/
theorem glFiniteEnhancedISDELaw_stoppedResiduals_setIntegral_eq (θ : ℝ) (n : ℕ)
    (x : StrictWPlus (n+1)) (q : Time → Path ISDE.OmegaPlus → ℝ)
    (hqa : StronglyAdapted ISDE.pathFiltration q)
    (hqc : ∀ᵐ p ∂(glFiniteEnhancedISDELaw θ x.val).toMeasure, Continuous (fun t => q t p))
    (T C : Time) (hBound : ∀ᵐ p ∂(glFiniteEnhancedISDELaw θ x.val).toMeasure,
      ∀ r ≤ boundedClosedExitTime q T p, ∀ k < n+1, ‖(ISDE.particles (p r)).val k‖ ≤ (C : ℝ))
    (i j : ℕ) (hi : i < n+1) (hj : j < n+1) :
    let μ := (glFiniteEnhancedISDELaw θ x.val).toMeasure
    let τ := boundedClosedExitTime q T
    let U (t : Time) (p : Path ISDE.OmegaPlus) := glFiniteEmbeddedResidual θ n i (min t (τ p)) p
    let V (t : Time) (p : Path ISDE.OmegaPlus) := U t p *
      glFiniteEmbeddedResidual θ n j (min t (τ p)) p - ISDE.enhancedParticleBracket i j (min t (τ p)) p
    ((∀ t, Integrable (U t) μ) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path ISDE.OmegaPlus), MeasurableSet[ISDE.pathFiltration s] A →
        (∫ p in A, U t p ∂μ) = ∫ p in A, U s p ∂μ) ∧
    ((∀ t, Integrable (V t) μ) ∧
      ∀ s t, s ≤ t → ∀ A : Set (Path ISDE.OmegaPlus), MeasurableSet[ISDE.pathFiltration s] A →
        (∫ p in A, V t p ∂μ) = ∫ p in A, V s p ∂μ) := by
  let ν := closedGLFiniteLaw θ x.val
  let μ := (glFiniteEnhancedISDELaw θ x.val).toMeasure
  have hSol : solvesSDE ν (fun p => p.val) (fun p => p.val) (fun p => glFiniteDrift θ p.val) :=
    ((closedGLFiniteFamily_specifiesFiniteLaws θ n x.val ν).mpr rfl).2
  obtain ⟨Ω, mΩ, P, F, X, B, hX, hXlaw, hXa, _, hB, hInt, hEq⟩ := hSol
  let Y : Ω → Path ISDE.OmegaPlus := ISDE.embedUnscaledPath ∘ X
  have hY : Measurable Y := ISDE.measurable_embedUnscaledPath.comp hX
  have hYlaw : P.toMeasure.map Y = μ := by
    change P.toMeasure.map Y = (ν.map ISDE.embedUnscaledPath).toMeasure
    rw [ProbabilityMeasure.toMeasure_map, ← hXlaw,
      Measure.map_map ISDE.measurable_embedUnscaledPath hX]
  have hYa := measurable_embedUnscaledPath_past F X hXa
  let D := riderValkoSourceBasis hB
  let K (k : Fin (n+1)) (t : Time) (w : Ω) := scaledRow (X w t).val k
  have hKa (k : Fin (n+1)) : StronglyAdapted F (K k) := fun t =>
    (continuous_apply k).comp_stronglyMeasurable (stronglyAdapted_scaledRow X hXa t)
  have hKc (k : Fin (n+1)) : ∀ᵐ w ∂P.toMeasure, Continuous (fun t => K k t w) :=
    ae_of_all _ fun w => (continuous_apply k).comp (continuous_scaledRow_path X w)
  let J := diagonalCoordinateIto D K hKa hKc
  have hStrict : ∀ᵐ w ∂P.toMeasure, ∀ t, StrictAnti (X w t).val := by
    apply (ae_of_ae_map hX.aemeasurable (hXlaw.symm ▸
      closedGLFiniteLaw_strict_positive_everywhere θ x)).mono
    exact fun w hw t => (hw t).1
  have hActual (k : Fin (n+1)) : ∀ᵐ w ∂P.toMeasure, ∀ t,
      glFiniteEmbeddedResidual θ n k.val t (Y w) = J k t w := by
    have hAt (t : Time) : (fun w => glFiniteEmbeddedResidual θ n k.val t (Y w)) =ᵐ[P.toMeasure]
        J k t := by
      filter_upwards [scaledGLSDE_diagonal_residual θ X hB hXa hEq k t, hInt] with w hw hIw
      have hIk : IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (scaledRow (X w r.toNNReal).val) k)
          volume 0 (t : ℝ) := by
        simpa only [glFiniteDrift_scaledRow] using (hIw k t).const_mul ((↑(n+1 : ℕ) : ℝ)⁻¹)
      rw [show Y w = ISDE.embedUnscaledPath (X w) from rfl,
        glFiniteEmbeddedResidual_embedUnscaledPath θ n k (X w) t hIk]
      exact hw
    have hJc : ∀ᵐ w ∂P.toMeasure, Continuous (fun t => J k t w) :=
      (continuousLocalIto_spec (D.brownian k) D.filtration (D.adapted k) (D.independent k)
        (K k) (hKa k) (hKc k)).2.1
    let d := TopologicalSpace.denseSeq Time
    filter_upwards [hJc, hStrict, ae_all_iff.mpr (fun m => hAt (d m))] with w hJw hSw hDw
    have hC := continuous_glFiniteEmbeddedResidual_of_strict θ n k.val (Y w) (fun t => by
      change StrictAnti (ISDE.takeFinitePath (n+1) (ISDE.embedUnscaledPath (X w)) t).val
      rw [takeFinitePath_embedUnscaledPath]
      exact fun i j hij => div_lt_div_of_pos_right (hSw t hij) (by positivity))
    exact congrFun ((TopologicalSpace.denseRange_denseSeq Time).equalizer hC hJw (funext hDw))
  let Q (t : Time) (w : Ω) := q t (Y w)
  have hQa : StronglyAdapted F Q := fun t => ((hqa t).measurable.comp (hYa t)).stronglyMeasurable
  change (∀ᵐ p ∂μ, Continuous (fun t => q t p)) at hqc
  change (∀ᵐ p ∂μ, ∀ r ≤ boundedClosedExitTime q T p,
    ∀ k < n+1, ‖(ISDE.particles (p r)).val k‖ ≤ (C : ℝ)) at hBound
  have hQc : ∀ᵐ w ∂P.toMeasure, Continuous (fun t => Q t w) :=
    ae_of_ae_map hY.aemeasurable (hYlaw.symm ▸ hqc)
  have hParticle (k : Fin (n+1)) (r : Time) (w : Ω) :
      (ISDE.particles (Y w r)).val k.val = K k r w :=
    ISDE.particle_embedUnscaled (X w r) k
  have hQB : ∀ᵐ w ∂P.toMeasure, ∀ r ≤ boundedClosedExitTime Q T w, ∀ k, ‖K k r w‖ ≤ (C : ℝ) := by
    filter_upwards [ae_of_ae_map hY.aemeasurable (hYlaw.symm ▸ hBound)] with w hw r hr k
    exact (hParticle k r w) ▸ hw r hr k.val k.isLt
  let fi : Fin (n+1) := ⟨i, hi⟩
  let fj : Fin (n+1) := ⟨j, hj⟩
  let τ := boundedClosedExitTime q T
  let σ := boundedClosedExitTime Q T
  let U (t : Time) (p : Path ISDE.OmegaPlus) := glFiniteEmbeddedResidual θ n i (min t (τ p)) p
  let V (t : Time) (p : Path ISDE.OmegaPlus) := U t p *
    glFiniteEmbeddedResidual θ n j (min t (τ p)) p - ISDE.enhancedParticleBracket i j (min t (τ p)) p
  let u (t : Time) (w : Ω) := J fi (min t (σ w)) w
  let v (t : Time) (w : Ω) := u t w * J fj (min t (σ w)) w -
    diagonalCoordinateBracket K fi fj (min t (σ w)) w
  have hτ : AEMeasurable τ μ := aemeasurable_boundedClosedExitTime ISDE.pathFiltration q hqa hqc T
  have htime (t : Time) : AEMeasurable (fun p => (min t (τ p), p)) μ :=
    (aemeasurable_const.min hτ).prodMk measurable_id.aemeasurable
  have hUm (t : Time) : AEMeasurable (U t) μ :=
    (measurable_uncurry_glFiniteEmbeddedResidual θ n i).comp_aemeasurable (htime t)
  have hVm (t : Time) : AEMeasurable (V t) μ :=
    ((hUm t).mul ((measurable_uncurry_glFiniteEmbeddedResidual θ n j).comp_aemeasurable (htime t))).sub
      ((ISDE.measurable_uncurry_enhancedParticleBracket i j).comp_aemeasurable (htime t))
  have hU (t : Time) : U t ∘ Y =ᵐ[P.toMeasure] u t :=
    (hActual fi).mono fun w hw => hw (min t (σ w))
  have hV (t : Time) : V t ∘ Y =ᵐ[P.toMeasure] v t := by
    filter_upwards [hActual fi, hActual fj] with w hwi hwj
    let r := min t (σ w)
    have hBracket : ISDE.enhancedParticleBracket i j r (Y w) = diagonalCoordinateBracket K fi fj r w := by
      unfold ISDE.enhancedParticleBracket diagonalCoordinateBracket
      apply intervalIntegral.integral_congr
      intro s _
      have hij : fi = fj ↔ i = j := by
        constructor
        · exact congrArg Fin.val
        · intro he
          apply Fin.ext
          exact he
      by_cases he : i = j
      · simp only [ite_eq_left he, ite_eq_left (hij.mpr he)]
        exact congrArg₂ (· * ·) (hParticle fi s.toNNReal w) (hParticle fj s.toNNReal w)
      · simp only [ite_eq_right he, ite_eq_right (he ∘ hij.mp)]
    change glFiniteEmbeddedResidual θ n i r (Y w) * glFiniteEmbeddedResidual θ n j r (Y w) -
      ISDE.enhancedParticleBracket i j r (Y w) = J fi r w * J fj r w - diagonalCoordinateBracket K fi fj r w
    rw [hwi r, hwj r, hBracket]
  obtain ⟨⟨huInt, huEq⟩, ⟨hvInt, hvEq⟩⟩ :=
    diagonalCoordinateIto_stopped_compensated_setIntegral_eq D K hKa hKc Q hQa hQc T C hQB fi fj
  have hTestsU := stoppedPathTests_map P.toMeasure F ISDE.pathFiltration Y hY hYa U
    (fun t => hYlaw.symm ▸ hUm t) u hU huInt huEq
  have hTestsV := stoppedPathTests_map P.toMeasure F ISDE.pathFiltration Y hY hYa V
    (fun t => hYlaw.symm ▸ hVm t) v hV hvInt hvEq
  rw [hYlaw] at hTestsU hTestsV
  exact ⟨hTestsU, hTestsV⟩

end GLNSpde
