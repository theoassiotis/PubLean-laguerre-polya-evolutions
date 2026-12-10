module

public import MatrixBougerol.ZeroDriftPicardLimit
import Mathlib.Tactic

/-! # Pathwise uniqueness for unbounded Lipschitz zero-drift finite-driver SDEs

The solution class uses genuine square-integrable horizon integral classes.
No independence between distinct drivers and no amplitude bound is required.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.ZeroDriftPicardLimit
open MatrixBougerol.L2PicardMomentProfile MatrixBougerol.L2PicardContraction
open MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.ZeroDriftSDEUniqueness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem zero_drift_martingale_pathwise_unique (n m : ℕ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsPreBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (L : ℝ≥0)
    (hσ : ∀ i a, LipschitzWith L (fun z => σ z i a))
    (ξ : Ω → Fin n → ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXM : ∀ i, Martingale (fun t ω => X t ω i) ℱ P)
    (hYM : ∀ i, Martingale (fun t ω => Y t ω i) ℱ P)
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P)
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P)
    (I J : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hIt : ∀ i a T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (X t ω) i a) T ∧
      I i a T =ᵐ[P] itoTerminalIsometry (hB a) ℱ (hBa a) (hind a) H)
    (hJt : ∀ i a T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (Y t ω) i a) T ∧
      J i a T =ᵐ[P] itoTerminalIsometry (hB a) ℱ (hBa a) (hind a) H)
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => ξ ω i + ∑ a, I i a T ω)
    (hYeq : ∀ i T, (fun ω => Y T ω i) =ᵐ[P] fun ω => ξ ω i + ∑ a, J i a T ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  have hfixed (i : Fin n) (T : ℝ≥0) : (fun ω => X T ω i) =ᵐ[P] (fun ω => Y T ω i) := by
    let A := ∑ j : Fin n, ∫ ω, (X T ω j - Y T ω j) ^ 2 ∂P
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hbase (j s) (hs : s ≤ T) : (∫ ω, (X s ω j - Y s ω j) ^ 2 ∂P) ≤ A := by
      apply (martingale_energy_mono ℱ (fun t ω => X t ω j - Y t ω j)
        ((hXM j).sub (hYM j)) (fun t => (hX2 j t).sub (hY2 j t)) hs).trans
      exact Finset.single_le_sum (f := fun l : Fin n => ∫ ω, (X T ω l - Y T ω l) ^ 2 ∂P)
        (fun l _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
    let ρ := finiteDriverPicardRate n m 0 0 0 L T
    have hρ : 0 < ρ := finiteDriverPicardRate_pos n m 0 0 0 L T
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
        have hu : (fun ω => X t ω j) =ᵐ[P] (fun ω => ξ ω j +
            (∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) + ∑ a, I j a t ω) := by
          simpa using hXeq j t
        have hv : (fun ω => Y t ω j) =ᵐ[P] (fun ω => ξ ω j +
            (∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) + ∑ a, J j a t ω) := by
          simpa using hYeq j t
        have hc := finite_driver_successor_profile_bound n m B hB ℱ hBa hind
          (fun _ => 0) (fun z a => σ z j a) 0 L (LipschitzWith.const 0) (hσ j)
          X Y hXa hYa hXc hYc hX2 hY2
          (fun s => A * Real.exp (ρ * s) * (1 / 4 : ℝ) ^ k)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul NNReal.continuous_coe))).mul continuous_const) t
          (fun l s hs => ih l s (hs.trans ht)) (fun ω => ξ ω j)
          (fun ω => X t ω j) (fun ω => Y t ω j) (hX2 j t) (hY2 j t)
          (fun a => I j a t) (fun a => J j a t) H G hH hG hIH hJG hu hv
        exact hc.trans (finite_driver_exponential_profile_step n m 0 0 0 L T A hA k t ht)
    have hz : (∫ ω, (X T ω i - Y T ω i) ^ 2 ∂P) = 0 := by
      apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
      have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (A * Real.exp (ρ * T))
      rw [mul_zero] at hl
      exact ge_of_tendsto' hl (fun k => hgeo k i T le_rfl)
    have he := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X T ω i - Y T ω i))
      ((hX2 i T).sub (hY2 i T)).integrable_sq).mp hz
    filter_upwards [he] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hci (i) := continuous_process_indistinguishable (fun t ω => X t ω i)
    (fun t ω => Y t ω i)
    (hXc.mono fun _ h => (continuous_apply i).comp h)
    (hYc.mono fun _ h => (continuous_apply i).comp h) (hfixed i)
  filter_upwards [ae_all_iff.mpr hci] with ω hω t
  exact funext fun i => hω i t

/-- Genuine horizon integral classes and the zero-drift equation themselves
force square-integrability and the true martingale property of the state. -/
theorem zero_drift_solution_martingale (n m : ℕ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hσ : ∀ i a, Continuous (fun z => σ z i a))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (I : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hIt : ∀ i a T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (X t ω) i a) T ∧
      I i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H)
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => ξ ω i + ∑ a, I i a T ω) :
    (∀ i, Martingale (fun t ω => X t ω i) ℱ P) ∧ (∀ t, MemLp (X t) 2 P) := by
  let K := fun i a t ω => σ (X t ω) i a
  have hKa (i a) : StronglyAdapted ℱ (K i a) :=
    fun t => (hσ i a).comp_stronglyMeasurable (hXa t)
  have hKc (i a) : ∀ᵐ ω ∂P, Continuous (fun t => K i a t ω) :=
    hXc.mono fun _ h => (hσ i a).comp h
  have hp (i a T) : MemLp (horizonIntegrand (K i a) T) 2 (volume.prod P) := by
    obtain ⟨H, hH, _⟩ := hIt i a T
    exact (Lp.memLp H.val).ae_eq hH
  let J := fun i a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)
  have hJM (i a) : Martingale (J i a) ℱ P :=
    continuousLocalIto_martingale_of_memLp (hB a) ℱ (hBa a) (hind a) _ (hKa i a) (hKc i a) (hp i a)
  have hJ2 (i a t) : MemLp (J i a t) 2 P :=
    continuousLocalIto_memLp_of_memLp (hB a) ℱ (hBa a) (hind a) _ (hKa i a) (hKc i a) t (hp i a t)
  have hIJ (i a t) : I i a t =ᵐ[P] J i a t := by
    obtain ⟨H, hH, hI⟩ := hIt i a t
    let G := continuousPredictableL2Input ℱ (K i a) (hKa i a) (hKc i a) t (hp i a t)
    have hG := continuousPredictableL2Input_coeFn ℱ (K i a) (hKa i a) (hKc i a) t (hp i a t)
    have hHG : H = G := Subtype.ext (Lp.ext (hH.trans hG.symm))
    have hJ := continuousLocalIto_terminal_of_memLp (hB a) ℱ (hBa a) (hind a)
      (K i a) (hKa i a) (hKc i a) t (hp i a t)
    rw [hHG] at hI
    exact hI.trans hJ.symm
  have heq (i t) : (fun ω => X t ω i) =ᵐ[P] fun ω => ξ ω i + ∑ a, J i a t ω := by
    filter_upwards [hXeq i t, ae_all_iff.mpr (fun a => hIJ i a t)] with ω hx hi
    simpa only [hi] using hx
  have hsum (i) : Martingale (fun t ω => ∑ a, J i a t ω) ℱ P := by
    have hs (s : Finset (Fin m)) : Martingale (fun t ω => ∑ a ∈ s, J i a t ω) ℱ P := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using martingale_const ℱ P (0 : ℝ)
      | @insert a s ha ih =>
          have h := (hJM i a).add ih
          change Martingale (fun t ω => J i a t ω + ∑ a ∈ s, J i a t ω) ℱ P at h
          simpa only [Finset.sum_insert ha] using h
    exact hs Finset.univ
  constructor
  · intro i
    have hξM : Martingale (fun _ : ℝ≥0 => fun ω => ξ ω i) ℱ P :=
      martingale_const_fun ℱ P ((continuous_apply i).comp_stronglyMeasurable hξa)
        ((hξ2.eval i).integrable (by norm_num))
    apply (hξM.add (hsum i)).congr
      (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    exact fun t => (heq i t).symm
  · intro t
    exact MemLp.of_eval fun i =>
      ((hξ2.eval i).add (memLp_finsetSum _ fun a _ => hJ2 i a t)).ae_eq (heq i t).symm

/-- Unbounded globally Lipschitz pathwise uniqueness in the actual
square-integrable-horizon Itô solution class. State moments and true
martingales are derived internally, rather than assumed. -/
theorem zero_drift_lipschitz_pathwise_unique (n m : ℕ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (L : ℝ≥0)
    (hσ : ∀ i a, LipschitzWith L (fun z => σ z i a))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (I J : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hIt : ∀ i a T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (X t ω) i a) T ∧
      I i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H)
    (hJt : ∀ i a T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (Y t ω) i a) T ∧
      J i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H)
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => ξ ω i + ∑ a, I i a T ω)
    (hYeq : ∀ i T, (fun ω => Y T ω i) =ᵐ[P] fun ω => ξ ω i + ∑ a, J i a T ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨hXM, hX2⟩ := zero_drift_solution_martingale n m B hB ℱ hBa hind σ
    (fun i a => (hσ i a).continuous) ξ hξa hξ2 X hXa hXc I hIt hXeq
  obtain ⟨hYM, hY2⟩ := zero_drift_solution_martingale n m B hB ℱ hBa hind σ
    (fun i a => (hσ i a).continuous) ξ hξa hξ2 Y hYa hYc J hJt hYeq
  exact zero_drift_martingale_pathwise_unique n m B (fun a => (hB a).toIsPreBrownianReal)
    ℱ hBa hind σ L hσ ξ X Y hXa hYa hXc hYc hXM hYM
    (fun i t => (hX2 t).eval i) (fun i t => (hY2 t).eval i) I J hIt hJt hXeq hYeq

end MatrixBougerol.ZeroDriftSDEUniqueness
