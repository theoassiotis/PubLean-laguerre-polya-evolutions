import GLNSpde.Entire.ContourReciprocalLocalTests
import GLNSpde.Entire.GLContourParticleReceiver
import GLNSpde.Entire.GLPositiveZeroResidual

/-! Recover the enhanced particle residuals by the reciprocal Itô
step (60) on the continuous zeros obtained from the moving contours. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

private theorem glReciprocalZeroOnPath_inv_eq_particle (p : Path LPPlus) (i : ℕ) (t : Time) :
    (glReciprocalZeroOnPath p i t)⁻¹ = (ISDE.particles (glEntireToISDEPath p t)).val i := by
  rw [glEntireToISDEPath_apply, positiveISDEOmega_particles, glReciprocalZeroOnPath, glReciprocalZero, inv_inv]

set_option maxHeartbeats 1600000 in
/-- Inverting the globally glued positive zero martingale tests gives
the enhanced particle martingale tests on the same relative filtration.
The finite coordinate set for each product is `{i,j}`, including a
singleton when both labels are equal. -/
theorem exists_glEnhancedParticleLocalTests_of_zeroLocalTests
    (θ : ℝ) (μ : PathLaw LPPlus)
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1)
    (J : ℕ → Path LPPlus → Path ℝ) (A : ℕ → ℕ → Path LPPlus → Path ℝ)
    (hVersion : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      (∀ i, J i p t = glPositiveZeroResidual θ i t p) ∧
      ∀ i j, A i j p t = glPositiveZeroBracket i j t p)
    (hLocal : ∀ i, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t))
    (hComp : ∀ i j, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t * J j p t - A i j p t)) :
    let F := relativeFiltration μ.toMeasure pathFiltration
    ∃ (Y : ℕ → Path LPPlus → Path ℝ) (B : ℕ → ℕ → Path LPPlus → Path ℝ),
      (∀ i, StronglyAdapted F (fun t p => Y i p t)) ∧
      (∀ i j, StronglyAdapted F (fun t p => B i j p t)) ∧
      (∀ᵐ p ∂μ.toMeasure, ∀ t,
        (∀ i, Y i p t = ISDE.enhancedParticleResidual (-θ) i t (glEntireToISDEPath p)) ∧
        ∀ i j, B i j p t = ISDE.enhancedParticleBracket i j t (glEntireToISDEPath p)) ∧
      (∀ i, isLocalMartingale μ.toMeasure F (fun t p => Y i p t)) ∧
      ∀ i j, isLocalMartingale μ.toMeasure F (fun t p => Y i p t * Y j p t - B i j p t) := by
  classical
  let F := relativeFiltration μ.toMeasure pathFiltration
  obtain ⟨X₀, _, _, hX₀a, _, _, hX₀⟩ := exists_glPositiveZeroProcessVersions θ μ hStrict
  obtain ⟨d₀, hd₀a, hd₀⟩ := exists_glPositiveZeroDriftVersions θ μ hStrict
  have hPull (t : Time) : @Measurable (Path LPPlus) (Path ISDE.OmegaPlus)
      (pathFiltration t) (ISDE.pathFiltration t) glEntireToISDEPath :=
    measurable_iff_comap_le.mpr (comap_glEntireToISDEPath_past t)
  have hRaw (i : ℕ) : StronglyAdapted pathFiltration
      (fun t p => ISDE.enhancedParticleResidual (-θ) i t (glEntireToISDEPath p)) :=
    fun t => (((ISDE.stronglyAdapted_enhancedParticleResidual (-θ) i t).measurable).comp
      (hPull t)).stronglyMeasurable
  have hY' (i : ℕ) := exists_relativeContinuousProcessVersion _ (hRaw i)
    (hStrict.mono fun p hp => ISDE.continuous_enhancedParticleResidual_along_strict (-θ) i
      (glEntireToISDEPath p) (fun t => by
        simpa only [glEntireToISDEPath_apply, ISDE.IsStrict, strictPositive,
          positiveISDEOmega_particles] using hp t))
  choose Y hYa hYe using hY'
  let B (i j : ℕ) (p : Path LPPlus) : Path ℝ :=
    ⟨fun t => ISDE.enhancedParticleBracket i j t (glEntireToISDEPath p),
      ISDE.continuous_enhancedParticleBracket_in_time i j (glEntireToISDEPath p)⟩
  have hBa (i j : ℕ) : StronglyAdapted F (fun t p => B i j p t) :=
    stronglyAdapted_mono μ.toMeasure pathFiltration _ (fun t =>
      (((ISDE.stronglyAdapted_enhancedParticleBracket i j t).measurable).comp (hPull t)).stronglyMeasurable)
  have hPair (i j : ℕ) : isLocalMartingale μ.toMeasure F (fun t p => Y i p t) ∧
      isLocalMartingale μ.toMeasure F (fun t p => Y i p t * Y j p t - B i j p t) := by
    let ι := ↥({i, j} : Finset ℕ)
    let i' : ι := ⟨i, by simp⟩
    let j' : ι := ⟨j, by simp⟩
    let _ : Nonempty ι := ⟨i'⟩
    let label : ι → ℕ := Subtype.val
    let X (t : Time) (p : Path LPPlus) (k : ι) := X₀ (label k) p t
    let d (k : ι) (t : Time) (p : Path LPPlus) := d₀ (label k) p t
    let e (k : ι) (t : Time) (p : Path LPPlus) :=
      ISDE.enhancedParticleDrift (-θ) (label k) (glEntireToISDEPath p t)
    have hXa : StronglyAdapted F X := fun t => by
      let : MeasurableSpace (Path LPPlus) := F t
      exact (Measurable.of_eval (fun k : ι => (hX₀a (label k) t).measurable)).stronglyMeasurable
    have hXc (p : Path LPPlus) : Continuous (fun t => X t p) :=
      continuous_pi fun k => (X₀ (label k) p).continuous
    have hda (k : ι) : StronglyAdapted F (d k) := hd₀a (label k)
    have hdc (k : ι) (p : Path LPPlus) : Continuous (fun t => d k t p) :=
      (d₀ (label k) p).continuous
    have hModel : ∀ᵐ p ∂μ.toMeasure, ∀ t k,
        X t p k = glReciprocalZeroOnPath p (label k) t ∧ d k t p = glPositiveZeroDrift θ (label k) t p := by
      filter_upwards [hX₀, hd₀] with p hx hd t k
      exact ⟨((hx t).1 (label k)).1, hd (label k) t⟩
    have hNonzero : ∀ᵐ p ∂μ.toMeasure, ∀ t k, X t p k ≠ 0 := by
      filter_upwards [hStrict, hModel] with p hp hm t k
      rw [(hm t k).1]
      exact (glReciprocalZero_pos _ (hp t) (label k)).ne'
    have hDrift : ∀ᵐ p ∂μ.toMeasure, ∀ t k,
        -((X t p k)^2)⁻¹ * d k t p + ((1 : Time) : ℝ) * (X t p k)⁻¹ = e k t p := by
      filter_upwards [hStrict, hModel] with p hp hm t k
      rw [(hm t k).1, (hm t k).2]
      let v := positiveCanonicalHomeomorph.symm (p t)
      change -(((v.val.1 (label k))⁻¹)^2)⁻¹ * glContourZeroDrift θ v (label k) +
          ((1 : Time) : ℝ) * ((v.val.1 (label k))⁻¹)⁻¹ = _
      simpa only [e, glEntireToISDEPath_apply, NNReal.coe_one, one_mul, inv_pow, inv_inv] using
        glInverseZeroItoDrift_eq_enhancedParticleDrift θ v (hp t) (label k)
    have hN : ∀ᵐ p ∂μ.toMeasure, ∀ t k,
        J (label k) p t = hpZeroContinuousNoise X d k t p := by
      filter_upwards [hVersion, hModel] with p hv hm t k
      rw [(hv t).1 (label k), glPositiveZeroResidual, hpZeroContinuousNoise, (hm t k).1, (hm 0 k).1]
      simp_rw [(hm _ k).2]
    have hLabel (k l : ι) : label k = label l ↔ k = l := Subtype.val_inj
    have hQ : ∀ᵐ p ∂μ.toMeasure, ∀ t k l,
        A (label k) (label l) p t = diagonalSquareBracket 1 X k l t p := by
      filter_upwards [hVersion, hModel] with p hv hm t k l
      rw [(hv t).2 (label k) (label l), glPositiveZeroBracket, diagonalSquareBracket]
      have hRate (r : Time) : glPositiveZeroBracketDensity (label k) (label l) r p =
          diagonalSquareRate 1 X k l r p := by
        simp only [glPositiveZeroBracketDensity_eq, diagonalSquareRate, NNReal.coe_one, one_mul,
          (hm r k).1, hLabel k l]
      simp_rw [hRate]
    have hNa (k : ι) := stronglyAdapted_hpZeroContinuousNoise hXa hda hdc k
    have hNc (k : ι) := continuous_hpZeroContinuousNoise hXc hdc k
    have hM (k : ι) : isLocalMartingale μ.toMeasure F (hpZeroContinuousNoise X d k) :=
      hp_isLocalMartingale_congr (hLocal (label k)) (hNa k) (hNc k) (hN.mono fun _ hp t => hp t k)
    have hC (k l : ι) : isLocalMartingale μ.toMeasure F (fun t p => hpZeroContinuousNoise X d k t p *
        hpZeroContinuousNoise X d l t p - diagonalSquareBracket 1 X k l t p) := by
      apply hp_isLocalMartingale_congr (hComp (label k) (label l))
        (((hNa k).mul (hNa l)).sub (stronglyAdapted_diagonalSquareBracket 1 hXa hXc k l))
        (fun p => ((hNc k p).mul (hNc l p)).sub (continuous_diagonalSquareBracket 1 hXc k l p))
      filter_upwards [hN, hQ] with p hn hq t
      rw [hn t k, hn t l, hq t k l]
      rfl
    have hYeq : ∀ᵐ p ∂μ.toMeasure, ∀ k t, Y (label k) p t = (X t p k)⁻¹ - (X 0 p k)⁻¹ -
        timeIntegral (fun r => e k r p) t := by
      filter_upwards [ae_all_iff.mpr hYe, hModel] with p hy hm k t
      rw [hy (label k) t, ISDE.enhancedParticleResidual, (hm t k).1, (hm 0 k).1,
        glReciprocalZeroOnPath_inv_eq_particle, glReciprocalZeroOnPath_inv_eq_particle]
      rfl
    have hBeq : ∀ᵐ p ∂μ.toMeasure, ∀ k l t, B (label k) (label l) p t = timeIntegral
        (fun r => if k = l then ((1 : Time) : ℝ) * ((X r p k)⁻¹)^2 else 0) t := by
      filter_upwards [hModel] with p hm k l t
      change ISDE.enhancedParticleBracket (label k) (label l) t (glEntireToISDEPath p) = _
      unfold ISDE.enhancedParticleBracket timeIntegral
      congr 1
      funext r
      by_cases h : k = l
      · subst l
        simp only [ite_true, NNReal.coe_one, one_mul, (hm r.toNNReal k).1,
          glReciprocalZeroOnPath_inv_eq_particle, pow_two]
      · simp only [hLabel k l, h, ite_false]
    have H := local_reciprocalTests_of_continuousZeroModels 1 X d e hXa hXc hda hdc hNonzero
      hDrift hM hC (fun k => Y (label k)) (fun k l t p => B (label k) (label l) p t)
      (fun k => hYa (label k)) (fun k l => hBa (label k) (label l))
      (fun k l p => (B (label k) (label l) p).continuous) hYeq hBeq
    exact ⟨H.1 i', H.2 i' j'⟩
  refine ⟨Y, B, hYa, hBa, ?_, fun i => (hPair i i).1, fun i j => (hPair i j).2⟩
  filter_upwards [ae_all_iff.mpr hYe] with p hp t
  exact ⟨fun i => hp i t, fun _ _ => rfl⟩

end GLNSpde
