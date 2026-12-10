module

public import MatrixBougerol.L2MartingaleLimit
public import MatrixBougerol.L2PicardContraction

/-!
# Actual zero-drift Picard limit and coefficient integrals

These analytic sequence lemmas consume actual martingales and their produced
geometric estimates. The closed SDE existence theorem calls the Picard
construction internally in `ZeroDriftSDE`; it does not assume convergence.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.L2MartingaleLimit
open MatrixBougerol.L2PicardMomentProfile MatrixBougerol.L2PicardContraction
open MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.ZeroDriftPicardLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem martingale_energy_mono (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (h2 : ∀ t, MemLp (M t) 2 P)
    {s T : ℝ≥0} (hs : s ≤ T) :
    (∫ ω, M s ω ^ 2 ∂P) ≤ ∫ ω, M T ω ^ 2 ∂P := by
  have he := l2Martingale_increment_energy ℱ M hM h2 s T hs
  have hn : 0 ≤ ∫ ω, (M T ω - M s ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  linarith only [he, hn]

theorem vector_martingale_prefix_moment (n : ℕ) (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hM : ∀ i, Martingale (fun t ω => X t ω i) ℱ P)
    (h2 : ∀ t, MemLp (X t) 2 P) {s T : ℝ≥0} (hs : s ≤ T) :
    (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ ∑ i : Fin n, ∫ ω, X T ω i ^ 2 ∂P := by
  calc
    _ ≤ ∫ ω, ∑ i : Fin n, X s ω i ^ 2 ∂P :=
      integral_mono (h2 s).norm.integrable_sq
        (integrable_finsetSum _ fun i _ => ((h2 s).eval i).integrable_sq)
        (fun ω => finite_pi_norm_sq_le_sum_sq n (X s ω))
    _ = ∑ i : Fin n, ∫ ω, X s ω i ^ 2 ∂P :=
      integral_finsetSum _ fun i _ => ((h2 s).eval i).integrable_sq
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      martingale_energy_mono ℱ (fun t ω => X t ω i) (hM i) (fun t => (h2 t).eval i) hs

theorem exists_coordinate_martingale_limit (n : ℕ) (ℱ : Filtration ℝ≥0 mΩ)
    (Xk : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hM : ∀ k i, Martingale (fun t ω => Xk k t ω i) ℱ P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => Xk k t ω))
    (h2 : ∀ k t, MemLp (Xk k t) 2 P)
    (hE : ∀ T, ∃ A : ℝ, 0 ≤ A ∧ ∀ k i,
      (∫ ω, (Xk (k + 1) T ω i - Xk k T ω i) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) :
    ∃ X : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ t, MemLp (X t) 2 P) ∧ (∀ i, Martingale (fun t ω => X t ω i) ℱ P) ∧
      ∀ i T, Tendsto (fun k => ∫ ω, (Xk k T ω i - X T ω i) ^ 2 ∂P) atTop (𝓝 0) := by
  let X := fun t ω i => l2MartingaleLimit (fun k t ω => Xk k t ω i) t ω
  have hci (i) (k) : ∀ᵐ ω ∂P, Continuous (fun t => Xk k t ω i) :=
    (hc k).mono fun _ h => (continuous_apply i).comp h
  have h2i (i) (k t) : MemLp (fun ω => Xk k t ω i) 2 P := (h2 k t).eval i
  have hEi (i) : ∀ T, ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
      (∫ ω, (Xk (k + 1) T ω i - Xk k T ω i) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k := by
    intro T
    obtain ⟨A, hA, hAT⟩ := hE T
    exact ⟨A, hA, fun k => hAT k i⟩
  have hXa : StronglyAdapted ℱ X := by
    intro t
    have hi (i) : StronglyMeasurable[ℱ t] (fun ω => X t ω i) :=
      l2MartingaleLimit_stronglyAdapted ℱ (fun k t ω => Xk k t ω i) (fun k => hM k i) t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => (hi i).measurable).stronglyMeasurable
  have hpaths (i) := l2MartingaleLimit_common_paths ℱ (fun k t ω => Xk k t ω i)
    (fun k => hM k i) (hci i) (h2i i) (hEi i)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
    filter_upwards [ae_all_iff.mpr hpaths] with ω hω
    exact continuous_pi fun i => (hω i).1
  have hlim (i) := l2MartingaleLimit_mean_square ℱ (fun k t ω => Xk k t ω i)
    (fun k => hM k i) (hci i) (h2i i) (hEi i)
  have hX2 (t) : MemLp (X t) 2 P := memLp_pi_iff.mpr fun i => (hlim i t).1
  refine ⟨X, hXa, hXc, hX2, ?_, fun i T => (hlim i T).2⟩
  intro i
  exact l2MartingaleLimit_martingale ℱ (fun k t ω => Xk k t ω i)
    (fun k => hM k i) (hci i) (h2i i) (hEi i)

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
    (hXkM : ∀ k i, Martingale (fun t ω => Xk k t ω i) ℱ P)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P) (hXM : ∀ i, Martingale (fun t ω => X t ω i) ℱ P)
    (hconv : ∀ i T, Tendsto (fun k => ∫ ω, (Xk k T ω i - X T ω i) ^ 2 ∂P) atTop (𝓝 0))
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
  have hprod (i a T) : MemLp (horizonIntegrand (K i a) T) 2 (volume.prod P) :=
    (linearGrowth_profile_energy ℱ n (fun z => σ z i a) (hσL i a).continuous C
      (fun z => hσ z i a) X hXa hXc hX2
      (fun _ => ∑ j : Fin n, ∫ ω, X T ω j ^ 2 ∂P) continuous_const T
      (fun s hs => vector_martingale_prefix_moment n ℱ X hXM hX2 hs)).1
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
    let w := fun k => ∑ j : Fin n, ∫ ω, (Xk k T ω j - X T ω j) ^ 2 ∂P
    have hw : Tendsto w atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hconv j T)
    have hR (k j s) (hs : s ≤ T) :
        (∫ ω, (Xk k s ω j - X s ω j) ^ 2 ∂P) ≤ w k := by
      apply (martingale_energy_mono ℱ (fun t ω => Xk k t ω j - X t ω j)
        ((hXkM k j).sub (hXM j)) (fun t => ((hXk2 k t).eval j).sub ((hX2 t).eval j)) hs).trans
      exact Finset.single_le_sum
        (f := fun l : Fin n => ∫ ω, (Xk k T ω l - X T ω l) ^ 2 ∂P)
        (fun l _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ j)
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

end MatrixBougerol.ZeroDriftPicardLimit
