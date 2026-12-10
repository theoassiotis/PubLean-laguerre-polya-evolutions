module

public import MatrixBougerol.L2PicardContraction
public import MatrixBougerol.ContinuousPredictableL2

/-!
Pathwise uniqueness for genuine finite-driver canonical SDEs with nonzero
Lipschitz drift, in the explicit uniform finite-prefix expected-L² state class.
States are not assumed to be martingales. No amplitude bound is imposed.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.L2FiniteDriverPicardStep MatrixBougerol.L2PicardMomentProfile
open MatrixBougerol.L2PicardContraction MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.GeneralL2SDEUniqueness

set_option backward.isDefEq.respectTransparency false in
lemma lipschitz_linearGrowth_bound (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (z : Fin n → ℝ) :
    ‖f z‖ ≤ ((‖f 0‖₊ + L : ℝ≥0) : ℝ) * (1 + ‖z‖) := by
  have hh : ‖f z‖ ≤ (L : ℝ) * ‖z‖ + ‖f 0‖ := by
    calc
      _ = ‖(f z - f 0) + f 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_add_le _ _
      _ ≤ _ := by
        have hd : ‖f z - f 0‖ ≤ (L : ℝ) * ‖z‖ := by
          simpa only [sub_zero] using hf.norm_sub_le z 0
        linarith only [hd]
  simp only [NNReal.coe_add, coe_nnnorm]
  nlinarith only [hh, mul_nonneg (norm_nonneg (f 0)) (norm_nonneg z), L.coe_nonneg]

/-- A genuine uniform finite-prefix expected state moment produces the actual
coefficient horizon class by linear growth; the Lipschitz coefficient is unbounded. -/
theorem lipschitz_state_horizon_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ (A : ℝ))
    (T : ℝ≥0) : MemLp (horizonIntegrand (fun t ω => f (X t ω)) T) 2 (volume.prod P) := by
  obtain ⟨A, hA⟩ := hcap T
  exact (linearGrowth_profile_energy ℱ n f hf.continuous (‖f 0‖₊ + L)
    (lipschitz_linearGrowth_bound n f L hf) X hXa hXc hX2 (fun _ => (A : ℝ)) continuous_const T hA).1

/-- The explicit uniform-moment state class in the main theorem also gives
actual state horizon-L² membership, rather than a pathwise amplitude cap. -/
theorem uniform_state_horizon_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ (A : ℝ))
    (i : Fin n) (T : ℝ≥0) :
    MemLp (horizonIntegrand (fun t ω => X t ω i) T) 2 (volume.prod P) :=
  lipschitz_state_horizon_memLp ℱ n (fun z => z i) 1 (LipschitzWith.eval i)
    X hXa hXc hX2 hcap T

set_option backward.isDefEq.respectTransparency false in
/-- General nonzero-drift pathwise uniqueness in the genuine uniform
finite-prefix expected-L² state class. All diffusion horizon classes are
constructed internally from state moments and Lipschitz linear growth. -/
theorem globally_lipschitz_pathwise_unique_in_uniformL2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (Lb Lσ : ℝ≥0) (hb : ∀ i, LipschitzWith Lb (fun z => b z i))
    (hσ : ∀ i a, LipschitzWith Lσ (fun z => σ z i a))
    (ξ : Ω → Fin n → ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 P)
    (hXcap : ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ (A : ℝ))
    (hYcap : ∀ T, ∃ A : ℝ≥0, ∀ s, s ≤ T → (∫ ω, ‖Y s ω‖ ^ 2 ∂P) ≤ (A : ℝ))
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (X t ω) i a)
        (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (hσ i a).continuous.comp hc) T ω)
    (hYeq : ∀ i T, (fun ω => Y T ω i) =ᵐ[P] fun ω => ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (Y t ω) i a)
        (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hYa t))
        (hYc.mono fun _ hc => (hσ i a).continuous.comp hc) T ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  let I := fun i a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (X t ω) i a)
    (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hc => (hσ i a).continuous.comp hc)
  let J := fun i a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (Y t ω) i a)
    (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hYa t))
    (hYc.mono fun _ hc => (hσ i a).continuous.comp hc)
  have hIt i a T : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X t ω) i a) T ∧
      I i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H := by
    have hp := lipschitz_state_horizon_memLp ℱ n _ Lσ (hσ i a) X hXa hXc hX2 hXcap T
    exact ⟨continuousPredictableL2Input ℱ _ _ _ T hp,
      continuousPredictableL2Input_coeFn ℱ _ _ _ T hp,
      continuousLocalIto_terminal_of_memLp (hB a) ℱ (hBa a) (hind a) _ _ _ T hp⟩
  have hJt i a T : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i a) T ∧
      J i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H := by
    have hp := lipschitz_state_horizon_memLp ℱ n _ Lσ (hσ i a) Y hYa hYc hY2 hYcap T
    exact ⟨continuousPredictableL2Input ℱ _ _ _ T hp,
      continuousPredictableL2Input_coeFn ℱ _ _ _ T hp,
      continuousLocalIto_terminal_of_memLp (hB a) ℱ (hBa a) (hind a) _ _ _ T hp⟩
  have hfixed (i : Fin n) (T : ℝ≥0) : (fun ω => X T ω i) =ᵐ[P] (fun ω => Y T ω i) := by
    obtain ⟨AX, hAX⟩ := hXcap T
    obtain ⟨AY, hAY⟩ := hYcap T
    let A : ℝ := 2 * AX + 2 * AY
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hbase j s (hs : s ≤ T) : (∫ ω, (X s ω j - Y s ω j) ^ 2 ∂P) ≤ A := by
      have hsq (Z : Ω → Fin n → ℝ) (hZ : MemLp Z 2 P) :
          (∫ ω, Z ω j ^ 2 ∂P) ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
        apply integral_mono (hZ.eval j).integrable_sq hZ.norm.integrable_sq
        intro ω
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (Z ω) j) 2
      calc
        _ ≤ ∫ ω, 2 * X s ω j ^ 2 + 2 * Y s ω j ^ 2 ∂P := by
          apply integral_mono ((hX2 s).eval j |>.sub ((hY2 s).eval j)).integrable_sq
            ((((hX2 s).eval j).integrable_sq.const_mul 2).add (((hY2 s).eval j).integrable_sq.const_mul 2))
          intro ω
          change (X s ω j - Y s ω j) ^ 2 ≤ 2 * X s ω j ^ 2 + 2 * Y s ω j ^ 2
          nlinarith only [sq_nonneg (X s ω j + Y s ω j)]
        _ = 2 * (∫ ω, X s ω j ^ 2 ∂P) + 2 * (∫ ω, Y s ω j ^ 2 ∂P) := by
          rw [integral_add (((hX2 s).eval j).integrable_sq.const_mul 2)
            (((hY2 s).eval j).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
        _ ≤ A := by
          have hx := (hsq (X s) (hX2 s)).trans (hAX s hs)
          have hy := (hsq (Y s) (hY2 s)).trans (hAY s hs)
          dsimp only [A]
          linarith only [hx, hy]
    let ρ := finiteDriverPicardRate n m 0 0 Lb Lσ T
    have hρ : 0 < ρ := finiteDriverPicardRate_pos n m 0 0 Lb Lσ T
    have hgeo : ∀ k j t, t ≤ T → (∫ ω, (X t ω j - Y t ω j) ^ 2 ∂P) ≤
        A * Real.exp (ρ * t) * (1 / 4 : ℝ) ^ k := by
      intro k
      induction k with
      | zero =>
        intro j t ht
        simp only [pow_zero, mul_one]
        apply (hbase j t ht).trans
        have he : 1 ≤ Real.exp (ρ * t) := Real.one_le_exp_iff.mpr (by positivity)
        nlinarith only [hA, he]
      | succ k ih =>
        intro j t ht
        choose H hH hIH using (fun a => hIt j a t)
        choose G hG hJG using (fun a => hJt j a t)
        have hc := finite_driver_successor_profile_bound n m B (fun a => (hB a).toIsPreBrownianReal)
          ℱ hBa hind (fun z => b z j) (fun z a => σ z j a) Lb Lσ (hb j) (hσ j)
          X Y hXa hYa hXc hYc (fun i t => (hX2 t).eval i) (fun i t => (hY2 t).eval i)
          (fun s => A * Real.exp (ρ * s) * (1 / 4 : ℝ) ^ k)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul NNReal.continuous_coe))).mul continuous_const) t
          (fun l s hs => ih l s (hs.trans ht)) (fun ω => ξ ω j)
          (fun ω => X t ω j) (fun ω => Y t ω j) ((hX2 t).eval j) ((hY2 t).eval j)
          (fun a => I j a t) (fun a => J j a t) H G hH hG hIH hJG (hXeq j t) (hYeq j t)
        exact hc.trans (finite_driver_exponential_profile_step n m 0 0 Lb Lσ T A hA k t ht)
    have hz : (∫ ω, (X T ω i - Y T ω i) ^ 2 ∂P) = 0 := by
      apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
      have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (A * Real.exp (ρ * T))
      rw [mul_zero] at hl
      exact ge_of_tendsto' hl (fun k => hgeo k i T le_rfl)
    have he := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X T ω i - Y T ω i))
      (((hX2 T).eval i).sub ((hY2 T).eval i)).integrable_sq).mp hz
    filter_upwards [he] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hci i := continuous_process_indistinguishable (fun t ω => X t ω i)
    (fun t ω => Y t ω i)
    (hXc.mono fun _ h => (continuous_apply i).comp h)
    (hYc.mono fun _ h => (continuous_apply i).comp h) (hfixed i)
  filter_upwards [ae_all_iff.mpr hci] with ω hω t
  exact funext fun i => hω i t

end MatrixBougerol.GeneralL2SDEUniqueness
