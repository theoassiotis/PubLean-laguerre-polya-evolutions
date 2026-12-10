module

public import HuaPickrell.VectorEulerTilt
public import HuaPickrell.EulerPathTests
public import HuaPickrell.AdditiveCutoff
public import HuaPickrell.ScalarGaugeFixedEuler
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic

/-! Exact correspondence between the finite Gaussian history and continuous additive path tests. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace HuaPickrell.EulerHistoryLaw

open AdditiveEuler EulerPathTests VectorEulerTilt

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def drivingField (D : BrownianBasis n Ω μ) (ω : Ω) : Field n :=
  fun t i => Real.sqrt 2 * D.B i t ω

/-- The current record in the Gaussian history is the exact Euler iterator. -/
theorem historyChain_current_eq_iterate (b : AdditiveEuler.Row n → AdditiveEuler.Row n) (D : BrownianBasis n Ω μ)
    (h : Time) (x : AdditiveEuler.Row n) (k : ℕ) (ω : Ω) :
    historyChain b D h x k ω 0 = iterate b h x (drivingField D ω) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [historyChain_current_succ, iterate_succ, ih]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vectorNoise,
      drivingField, Nat.cast_succ, add_mul, one_mul]
    ring

/-- A continuous compact-survival endpoint test on the literal recorded finite history. -/
noncomputable def historyPayoff (ε R a : ℝ) (f : AdditiveEuler.Row n →ᵇ ℝ) (m : ℕ) (H : History n) : ℝ :=
  historyCutoff ε R a
    ((Finset.range (m + 2)).sup' (by simp) (fun j => ‖H (m + 1 - j)‖),
      fun i j => (Finset.range (m + 2)).inf' (by simp) (fun l => pairGap i j (H (m + 1 - l)))) *
    f (H 0)

theorem continuous_historyPayoff (ε R a : ℝ) (f : AdditiveEuler.Row n →ᵇ ℝ) (m : ℕ) :
    Continuous (historyPayoff ε R a f m) := by
  unfold historyPayoff
  apply Continuous.mul _ (f.continuous.comp (continuous_apply 0))
  apply (continuous_historyCutoff ε R a).comp
  apply Continuous.prodMk
  · apply Continuous.finset_sup'_apply
    exact fun j _ => (continuous_apply (m + 1 - j)).norm
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply Continuous.finset_inf'_apply
    exact fun l _ => (pairGap_lipschitz i j).continuous.comp (continuous_apply (m + 1 - l))

theorem historyPayoff_abs_le (ε R a : ℝ) (f : AdditiveEuler.Row n →ᵇ ℝ) (m : ℕ) (H : History n) :
    |historyPayoff ε R a f m H| ≤ ‖f‖ := by
  unfold historyPayoff
  rw [abs_mul, abs_of_nonneg (historyCutoff_mem_Icc _ _ _ _).1]
  calc
    _ ≤ 1 * |f (H 0)| :=
      mul_le_mul_of_nonneg_right (historyCutoff_mem_Icc _ _ _ _).2 (abs_nonneg _)
    _ ≤ ‖f‖ := by
      rw [one_mul, ← Real.norm_eq_abs]
      exact f.norm_coe_le_norm _

theorem historyPayoff_chain_eq_grid (b : AdditiveEuler.Row n → AdditiveEuler.Row n) (D : BrownianBasis n Ω μ)
    (T : Time) (m : ℕ) (x : AdditiveEuler.Row n) (ω : Ω) (ε R a : ℝ) (f : AdditiveEuler.Row n →ᵇ ℝ) :
    historyPayoff ε R a f m (historyChain b D (uniformStep T m) x (m + 1) ω) =
      historyCutoff ε R a (gridSummary b x (drivingField D ω) T m) *
        f (gridPath b x (drivingField D ω) T m (m + 1)) := by
  have hOb (j : ℕ) (hj : j ∈ Finset.range (m + 2)) :
      historyChain b D (uniformStep T m) x (m + 1) ω (m + 1 - j) =
        gridPath b x (drivingField D ω) T m j := by
    rw [historyChain_observation _ _ _ _ _ _ (Nat.sub_le ..),
      Nat.sub_sub_self (by exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
      historyChain_current_eq_iterate]
    rfl
  have hmax :
      (Finset.range (m + 2)).sup' (by simp) (fun j =>
        ‖historyChain b D (uniformStep T m) x (m + 1) ω (m + 1 - j)‖) =
      gridMaximum (fun z => ‖z‖) b x (drivingField D ω) T m := by
    unfold gridMaximum
    exact Finset.sup'_congr (by simp) rfl (fun j hj => congrArg norm (hOb j hj))
  have hmin (i j : Fin n) :
      (Finset.range (m + 2)).inf' (by simp) (fun l =>
        pairGap i j (historyChain b D (uniformStep T m) x (m + 1) ω (m + 1 - l))) =
      gridMinimum (pairGap i j) b x (drivingField D ω) T m := by
    unfold gridMinimum
    exact Finset.inf'_congr (by simp) rfl (fun l hl => congrArg (pairGap i j) (hOb l hl))
  unfold historyPayoff gridSummary
  rw [hmax, funext (fun i => funext (hmin i)), historyChain_current_eq_iterate]
  rfl

/-- Fixed-horizon row-valued integral equation for a supplied ambient solution. -/
theorem ae_isSolutionOn_of_ambient (D : BrownianBasis n Ω μ)
    (b : AdditiveEuler.Row n → AdditiveEuler.Row n) {L : ℝ≥0} (hb : LipschitzWith L b)
    (x : AdditiveEuler.Row n) (X : Time → Ω → AdditiveEuler.Row n)
    (hX : IsAmbientAdditiveSolution D (fun i z => b z i) x X) (T : Time) :
    ∀ᵐ ω ∂μ, IsSolutionOn b x (drivingField D ω) (fun t => X t ω) T := by
  filter_upwards [hX.continuous, hX.equation] with ω hc he
  refine ⟨hc, fun t _ => ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  have hF : Continuous (fun r : ℝ => b (X r.toNNReal ω)) :=
    hb.continuous.comp (hc.comp continuous_real_toNNReal)
  have hp := (ContinuousLinearMap.proj i : AdditiveEuler.Row n →L[ℝ] ℝ).intervalIntegral_comp_comm
    (hF.intervalIntegrable (μ := volume) 0 (t : ℝ))
  change (∫ r in (0 : ℝ)..(t : ℝ), b (X r.toNNReal ω) i) =
    (∫ r in (0 : ℝ)..(t : ℝ), b (X r.toNNReal ω)) i at hp
  rw [← hp, intervalIntegral.integral_of_le t.coe_nonneg]
  simpa only [drivingField, ← mul_sub] using he t i

/-- The exact recorded payoff converges to the path payoff for any Lipschitz additive solution. -/
theorem ae_historyPayoff_tendsto (D : BrownianBasis n Ω μ) (b : AdditiveEuler.Row n → AdditiveEuler.Row n)
    {L : ℝ≥0} (hb : LipschitzWith L b) (x : AdditiveEuler.Row n) (X : Time → Ω → AdditiveEuler.Row n)
    (hX : IsAmbientAdditiveSolution D (fun i z => b z i) x X)
    (T : Time) (ε R a : ℝ) (f : AdditiveEuler.Row n →ᵇ ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => historyPayoff ε R a f m
      (historyChain b D (uniformStep T m) x (m + 1) ω)) atTop
      (𝓝 (historyCutoff ε R a (pathSummary (fun t => X t ω) T) * f (X T ω))) := by
  filter_upwards [ae_isSolutionOn_of_ambient D b hb x X hX T] with ω hw
  have h := historyCutoff_tendsto hw hb ε R a
  have he : Tendsto (fun m : ℕ => f (gridPath b x (drivingField D ω) T m (m + 1)))
      atTop (𝓝 (f (X T ω))) :=
    (f.continuous.tendsto (X T ω)).comp (ScalarGauge.tendsto_exactEuler hw hb)
  apply (h.mul he).congr'
  exact Eventually.of_forall fun m => (historyPayoff_chain_eq_grid b D T m x ω ε R a f).symm

end HuaPickrell.EulerHistoryLaw
