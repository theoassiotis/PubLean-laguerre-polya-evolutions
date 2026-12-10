module

public import MatrixBougerol.GeneralL2PicardUniform

/-! A genuine continuous adapted global limit of the nonzero-drift Picard
iterates, obtained from the proved uniform increment control. This analytic
sequence lemma is consumed by the closed source-input SDE producer. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.GeneralL2PicardUniform
open MatrixBougerol.L2PicardMomentProfile

namespace MatrixBougerol.GeneralL2PicardLimit

theorem general_picard_global_limit_spec
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsPreBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (Lb Lσ : ℝ≥0) (hb : ∀ i, LipschitzWith Lb (fun z => b z i))
    (hσ : ∀ i u, LipschitzWith Lσ (fun z => σ z i u))
    (ξ : Ω → Fin n → ℝ) (hξ2 : MemLp ξ 2 P)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (I : ℕ → Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hX0 : X 0 = fun _ => ξ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX2 : ∀ k t, MemLp (X k t) 2 P) (hinit : ∀ k, X k 0 =ᵐ[P] ξ)
    (hIm : ∀ k i u, Martingale (I k i u) ℱ P)
    (hIc : ∀ k i u, ∀ᵐ ω ∂P, Continuous (fun t => I k i u t ω))
    (hI2 : ∀ k i u t, MemLp (I k i u t) 2 P)
    (hIt : ∀ k i u t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (X k s ω) i u) t ∧
      I k i u t =ᵐ[P] itoTerminalIsometry (hB u) ℱ (hBa u) (hind u) H)
    (hrec : ∀ᵐ ω ∂P, ∀ k t i, X (k + 1) t ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X k r.toNNReal ω) i) + ∑ u, I k i u t ω)
    (hgeo : ∀ T, ∃ A : ℝ, 0 ≤ A ∧ ∀ k i t, t ≤ T →
      (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) :
    let Y := vectorPicardGlobalLimit X
    StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ t, MemLp (Y t) 2 P) ∧ (Y 0 =ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
      ∀ T, ∃ C : ℝ, 0 ≤ C ∧
        (∀ i t, t ≤ T →
          Tendsto (fun k => ∫ ω, (X k t ω i - Y t ω i) ^ 2 ∂P) atTop (𝓝 0) ∧
          ∀ k, (∫ ω, (X k t ω i - Y t ω i) ^ 2 ∂P) ≤ C * (1 / 4 : ℝ) ^ k) ∧
        ∀ t, t ≤ T → (∫ ω, ‖Y t ω‖ ^ 2 ∂P) ≤
          2 * (∑ i : Fin n, ∫ ω, ξ ω i ^ 2 ∂P) + 2 * n * C := by
  classical
  dsimp only
  choose A hA hAE using hgeo
  have hinc (T : ℕ) (i : Fin n) := general_picard_coordinate_uniform_increments n m B hB
    ℱ hBa hind (fun z => b z i) (fun z u => σ z i u) Lb Lσ (hb i) (hσ i)
    i (fun ω => ξ ω i) X (fun k => I k i) hXa hXc
    (fun k j t => (hX2 k t).eval j) (fun k u => hIm k i u)
    (fun k u => hIc k i u) (fun k u t => hI2 k i u t) (fun k u t => hIt k i u t)
    (hrec.mono fun _ h k t => h k t i) T (A T) (hA T) (hAE T)
  have hp := vectorPicardGlobalLimit_common_paths n X hXc hinc
  have hm := vectorPicardGlobalLimit_mean_square ℱ n X hXa
    (fun k i t => (hX2 k t).eval i) (hp.mono fun _ h => h.2) A hA hAE
  have hY2 (t) : MemLp (vectorPicardGlobalLimit X t) 2 P :=
    memLp_pi_iff.mpr fun i => (hm t i t le_rfl).1
  refine ⟨vectorPicardGlobalLimit_stronglyAdapted ℱ n X hXa, hp.mono fun _ h => h.1,
    hY2, vectorPicardGlobalLimit_initial n X ξ hinit (hp.mono fun _ h => h.2),
    hp.mono fun _ h => h.2, ?_⟩
  intro T
  refine ⟨4 * A T, mul_nonneg (by norm_num) (hA T), ?_, ?_⟩
  · intro i t ht
    exact (hm T i t ht).2
  · intro t ht
    apply norm_moment_le_of_centered_cap n ξ (vectorPicardGlobalLimit X t) hξ2 (hY2 t) (4 * A T)
    intro i
    have h := (hm T i t ht).2.2 0
    have he : (fun ω => (vectorPicardGlobalLimit X t ω i - ξ ω i) ^ 2) =
        (fun ω => (X 0 t ω i - vectorPicardGlobalLimit X t ω i) ^ 2) := by
      rw [hX0]
      funext ω
      ring
    rw [he]
    simpa only [pow_zero, mul_one] using h

end MatrixBougerol.GeneralL2PicardLimit
