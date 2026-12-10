module

public import MatrixBougerol.GeneralL2PicardLimit
public import MatrixBougerol.ContinuousPredictableL2

/-! Genuine canonical coefficient integrals for the constructed nonzero-drift
Picard limit, using the produced uniform L² tails instead of a martingale
assumption on the state process. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.L2PicardMomentProfile
open MatrixBougerol.L2PicardContraction MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.GeneralL2PicardCoefficientLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Actual canonical integrals of the limiting coefficients, together with
mean-square convergence from the actual Picard coefficient integral classes. -/
theorem exists_canonical_coefficient_limit (n m : ℕ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (L C : ℝ≥0)
    (hσL : ∀ i a, LipschitzWith L (fun z => σ z i a))
    (hσ : ∀ z i a, ‖σ z i a‖ ≤ (C : ℝ) * (1 + ‖z‖))
    (Xk : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXka : ∀ k, StronglyAdapted ℱ (Xk k))
    (hXkc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => Xk k t ω))
    (hXk2 : ∀ k t, MemLp (Xk k t) 2 P)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ C)
    (htail : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ k i s, s ≤ T →
      (∫ ω, (Xk k s ω i - X s ω i) ^ 2 ∂P) ≤ C * (1 / 4 : ℝ) ^ k)
    (Ik : ℕ → Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hIt : ∀ k i a T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (Xk k t ω) i a) T ∧
      Ik k i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H) :
    ∃ J : Fin n → Fin m → ℝ≥0 → Ω → ℝ,
      (∀ i a, StronglyAdapted ℱ (J i a) ∧ Martingale (J i a) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J i a t ω)) ∧ (∀ t, MemLp (J i a t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => σ (X t ω) i a) T ∧
          J i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H)) ∧
      (∀ i a, J i a = continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => σ (X t ω) i a)
        (fun t => (hσL i a).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ h => (hσL i a).continuous.comp h)) ∧
      ∀ i a T, Tendsto (fun k => ∫ ω, (Ik k i a T ω - J i a T ω) ^ 2 ∂P) atTop (𝓝 0) := by
  let K := fun i a t ω => σ (X t ω) i a
  have hKa (i a) : StronglyAdapted ℱ (K i a) :=
    fun t => (hσL i a).continuous.comp_stronglyMeasurable (hXa t)
  have hKc (i a) : ∀ᵐ ω ∂P, Continuous (fun t => K i a t ω) :=
    hXc.mono fun _ h => (hσL i a).continuous.comp h
  have hprod (i a T) : MemLp (horizonIntegrand (K i a) T) 2 (volume.prod P) := by
    obtain ⟨D, _, hD⟩ := hcap T
    exact (linearGrowth_profile_energy ℱ n (fun z => σ z i a) (hσL i a).continuous C
      (fun z => hσ z i a) X hXa hXc hX2 (fun _ => D) continuous_const T hD).1
  let J := fun i a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)
  have hJt (i a T) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K i a) T ∧
      J i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H :=
    ⟨continuousPredictableL2Input ℱ (K i a) (hKa i a) (hKc i a) T (hprod i a T),
      continuousPredictableL2Input_coeFn ℱ (K i a) (hKa i a) (hKc i a) T (hprod i a T),
      continuousLocalIto_terminal_of_memLp (hB a) ℱ (hBa a) (hind a)
        (K i a) (hKa i a) (hKc i a) T (hprod i a T)⟩
  refine ⟨J, ?_, ?_, ?_⟩
  · intro i a
    have hs := continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)
    exact ⟨hs.1, continuousLocalIto_martingale_of_memLp (hB a) ℱ (hBa a) (hind a)
      (K i a) (hKa i a) (hKc i a) (hprod i a), hs.2.1,
      fun T => continuousLocalIto_memLp_of_memLp (hB a) ℱ (hBa a) (hind a)
        (K i a) (hKa i a) (hKc i a) T (hprod i a T), hJt i a⟩
  · intro i a
    rfl
  · intro i a T
    obtain ⟨A, hA, hAT⟩ := htail T
    let w := fun k => A * (1 / 4 : ℝ) ^ k
    have hw : Tendsto w atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).const_mul A
    have hR (k j s) (hs : s ≤ T) :
        (∫ ω, (Xk k s ω j - X s ω j) ^ 2 ∂P) ≤ w k := hAT k j s hs
    have he (k) : (∫ ω, (Ik k i a T ω - J i a T ω) ^ 2 ∂P) ≤
        ((L : ℝ) ^ 2 * (n : ℝ) * T) * w k := by
      obtain ⟨H, hH, hIH⟩ := hIt k i a T
      obtain ⟨G, hG, hJG⟩ := hJt i a T
      rw [ito_terminal_difference_energy_time (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a)
        _ _ T H G hH hG (Ik k i a T) (J i a T) hIH hJG]
      have hp := unbounded_lipschitz_profile_energy ℱ n (fun z => σ z i a) L (hσL i a)
        (Xk k) X (hXka k) hXa (hXkc k) hXc
        (fun j t => (hXk2 k t).eval j) (fun j t => (hX2 t).eval j)
        (fun _ => w k) continuous_const T (hR k)
      rw [← horizon_energy_eq_timeIntegral _ T hp.1]
      apply hp.2.trans_eq
      rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul]
      ring
    apply squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) he
    simpa only [mul_zero] using hw.const_mul ((L : ℝ) ^ 2 * (n : ℝ) * T)


theorem drift_difference_L2_tendsto (n : ℕ)
    (ℱ : Filtration ℝ≥0 mΩ) (b : (Fin n → ℝ) → ℝ) (L : ℝ≥0) (hb : LipschitzWith L b)
    (Xk : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXka : ∀ k, StronglyAdapted ℱ (Xk k))
    (hXkc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => Xk k t ω))
    (hXk2 : ∀ k t, MemLp (Xk k t) 2 P)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (htail : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ k i s, s ≤ T →
      (∫ ω, (Xk k s ω i - X s ω i) ^ 2 ∂P) ≤ C * (1 / 4 : ℝ) ^ k)
    (T : ℝ≥0) :
    (∀ k, MemLp (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      b (Xk k r.toNNReal ω) - b (X r.toNNReal ω)) 2 P) ∧
    Tendsto (fun k => ∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ),
      b (Xk k r.toNNReal ω) - b (X r.toNNReal ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨A, hA, hAT⟩ := htail T
  have hbound k := unbounded_lipschitz_profile_drift_energy ℱ n b L hb (Xk k) X
    (hXka k) hXa (hXkc k) hXc (fun j t => (hXk2 k t).eval j) (fun j t => (hX2 t).eval j)
    (fun _ => A * (1 / 4 : ℝ) ^ k) continuous_const T (fun j s hs => hAT k j s hs)
  have he k : (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ),
      b (Xk k r.toNNReal ω) - b (X r.toNNReal ω)) ^ 2 ∂P) ≤
      ((L : ℝ) ^ 2 * n * (T : ℝ) ^ 2 * A) * (1 / 4 : ℝ) ^ k := by
    apply (hbound k).2.trans_eq
    rw [setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul]
    ring
  refine ⟨fun k => (hbound k).1, ?_⟩
  apply squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) he
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul ((L : ℝ) ^ 2 * n * (T : ℝ) ^ 2 * A)

theorem drift_primitive_memLp (n : ℕ) (ℱ : Filtration ℝ≥0 mΩ)
    (b : (Fin n → ℝ) → ℝ) (hb : Continuous b) (C : ℝ≥0)
    (hbg : ∀ z, ‖b z‖ ≤ (C : ℝ) * (1 + ‖z‖))
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ D : ℝ, 0 ≤ D ∧ ∀ s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ D)
    (T : ℝ≥0) : MemLp (adaptedTimePrimitive (fun t ω => b (X t ω)) T) 2 P := by
  obtain ⟨D, _, hD⟩ := hcap T
  have hp := (linearGrowth_profile_energy ℱ n b hb C hbg X hXa hXc hX2
    (fun _ => D) continuous_const T hD).1
  exact (MatrixBougerol.L2FiniteDriverPicardStep.adaptedTimePrimitive_memLp_of_horizon_memLp
    ℱ (fun t ω => b (X t ω))
    (fun t => hb.comp_stronglyMeasurable (hXa t)) (hXc.mono fun _ h => hb.comp h) T hp).1

end MatrixBougerol.GeneralL2PicardCoefficientLimit
