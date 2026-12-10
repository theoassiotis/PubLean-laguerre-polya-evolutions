module

public import InterlacingDiffusions.Stochastic.OneWallGrowthMoment
import Mathlib.Tactic

/-! Gronwall closure of the actual reflected linear-growth estimate. These
bounds are uniform in the bounded-localization level and artificial upper wall.
They are estimates for supplied processes, not an existence theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem one_wall_bounded_prefix_second_moment_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Cb Cσ K A : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (Z L : Ω → C(ℝ≥0, ℝ)) (R : ℝ)
    (S : ∀ ω, Reflection.TwoWallSolution (Z ω) (L ω) (ContinuousMap.const ℝ≥0 R))
    (X I : ℝ≥0 → Ω → ℝ) (hX : ∀ t ω, X t ω = (S ω).path t)
    (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXb : ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ≤ (K : ℝ))
    (hIm : Martingale I ℱ P) (hI2 : ∀ t, MemLp (I t) 2 P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω))
    (T : ℝ≥0)
    (hH : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (X s ω)) t ∧
      I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hZ : ∀ᵐ ω ∂P, ∀ t, t ≤ T → (Z ω) t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) + I t ω)
    (hAR : (A : ℝ) ≤ R)
    (hcap : ∀ᵐ ω ∂P, (L ω) 0 ≤ ξ ω ∧ |ξ ω| ≤ (A : ℝ) ∧
      ∀ t ≤ T, |(L ω) t| ≤ (A : ℝ)) :
    let k := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
    ∀ t ≤ T, (∫ ω, (X t ω)^2 ∂P) ≤
      (2 * (A : ℝ)^2 + k * T) * Real.exp (k * t) := by
  dsimp only
  let k : ℝ := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
  let m : ℝ → ℝ := fun r => ∫ ω, (X r.toNNReal ω)^2 ∂P
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hX2 (t) : MemLp (X t) 2 P := by
    apply (memLp_const (K : ℝ)).of_le (((hXa t).mono (ℱ.le t)).aestronglyMeasurable)
    filter_upwards [hXb] with ω hω
    simpa only [Real.norm_of_nonneg K.coe_nonneg] using hω t
  have hsqm (t) : AEStronglyMeasurable (fun ω => (X t ω)^2) P :=
    (((hXa t).mono (ℱ.le t)).aestronglyMeasurable).pow 2
  have hsqc : ∀ᵐ ω ∂P, Continuous (fun t => (X t ω)^2) := hXc.mono fun _ h => h.pow 2
  have hsqb : ∀ᵐ ω ∂P, ∀ t, ‖(X t ω)^2‖ ≤ ((K^2 : ℝ≥0) : ℝ) := by
    filter_upwards [hXb] with ω hω t
    simpa only [norm_pow, NNReal.coe_pow] using pow_le_pow_left₀ (norm_nonneg _) (hω t) 2
  have hmc : Continuous m :=
    (bounded_process_expectation_continuous (fun t ω => (X t ω)^2) hsqm hsqc _ hsqb).comp continuous_real_toNNReal
  have hmnon (r : ℝ) : 0 ≤ m r := integral_nonneg fun _ => sq_nonneg _
  have hvolterra : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), m r ≤
      (2 * (A : ℝ)^2 + k * T) + k * (∫ s in (0 : ℝ)..r, m s) := by
    intro r hr
    let t := r.toNNReal
    have ht : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have htr : (t : ℝ) = r := Real.coe_toNNReal _ hr.1
    have hcap' : ∀ᵐ ω ∂P, (L ω) 0 ≤ ξ ω ∧ |ξ ω| ≤ (A : ℝ) ∧
        ∀ s ≤ t, |(L ω) s| ≤ (A : ℝ) := by
      filter_upwards [hcap] with ω hω
      exact ⟨hω.1, hω.2.1, fun s hs => hω.2.2 s (hs.trans ht)⟩
    obtain ⟨U, hU2, hUp, hUe⟩ := one_wall_bounded_prefix_L2_envelope
      hB ℱ hBa hind b σ Cb Cσ K A hb hσ hbg hσg ξ Z L R S X I hX
      hXa hXc hXb hIm hI2 hIc t (fun s hs => hH s (hs.trans ht))
      (hZ.mono fun ω hω s hs => hω s (hs.trans ht)) hAR hcap'
    have hmU : m r ≤ ∫ ω, (U ω)^2 ∂P := by
      apply integral_mono_ae (hX2 t).integrable_sq hU2.integrable_sq
      filter_upwards [hUp] with ω hω
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hω.2 t le_rfl) 2
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hkr : 32 * (Cb : ℝ)^2 * t + 128 * (Cσ : ℝ)^2 ≤ k := by
      dsimp [k]
      have hh := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity : (0 : ℝ) ≤ 32 * (Cb : ℝ)^2)
      linarith only [hh]
    have hJ : 0 ≤ ∫ s in Ioc (0 : ℝ) (t : ℝ), m s := integral_nonneg fun s => hmnon s
    have hscale : (32 * (Cb : ℝ)^2 * t + 128 * (Cσ : ℝ)^2) *
        ((t : ℝ) + ∫ s in Ioc (0 : ℝ) (t : ℝ), m s) ≤
        k * ((T : ℝ) + ∫ s in Ioc (0 : ℝ) (t : ℝ), m s) := by
      exact mul_le_mul hkr (by linarith [NNReal.coe_le_coe.mpr ht])
        (add_nonneg t.coe_nonneg hJ) hk
    have hmain : m r ≤ 2 * (A : ℝ)^2 + k * ((T : ℝ) + ∫ s in Ioc (0 : ℝ) (t : ℝ), m s) := by
      change (∫ ω, (U ω)^2 ∂P) ≤ 2 * (A : ℝ)^2 +
        (32 * (Cb : ℝ)^2 * t + 128 * (Cσ : ℝ)^2) *
        ((t : ℝ) + ∫ s in Ioc (0 : ℝ) (t : ℝ), m s) at hUe
      linarith only [hmU, hUe, hscale]
    rw [htr, ← intervalIntegral.integral_of_le hr.1] at hmain
    linarith only [hmain]
  have hgr := continuous_volterra_le_exp m hmc (2 * (A : ℝ)^2 + k * T) k T
    (by positivity) hk (fun r _ => hmnon r) hvolterra
  intro t ht
  have he := hgr t ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa only [m, Real.toNNReal_coe] using he

/-- A common-prefix square-moment bound with no state moment on the right.
The explicit constant depends only on the coefficient growth, cap and horizon. -/
theorem one_wall_bounded_prefix_uniform_L2_envelope {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Cb Cσ K A : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (Z L : Ω → C(ℝ≥0, ℝ)) (R : ℝ)
    (S : ∀ ω, Reflection.TwoWallSolution (Z ω) (L ω) (ContinuousMap.const ℝ≥0 R))
    (X I : ℝ≥0 → Ω → ℝ) (hX : ∀ t ω, X t ω = (S ω).path t)
    (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXb : ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ≤ (K : ℝ))
    (hIm : Martingale I ℱ P) (hI2 : ∀ t, MemLp (I t) 2 P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω))
    (T : ℝ≥0)
    (hH : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (X s ω)) t ∧
      I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hZ : ∀ᵐ ω ∂P, ∀ t, t ≤ T → (Z ω) t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) + I t ω)
    (hAR : (A : ℝ) ≤ R)
    (hcap : ∀ᵐ ω ∂P, (L ω) 0 ≤ ξ ω ∧ |ξ ω| ≤ (A : ℝ) ∧
      ∀ t ≤ T, |(L ω) t| ≤ (A : ℝ)) :
    let k := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
    ∃ U : Ω → ℝ, MemLp U 2 P ∧
      (∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ t ≤ T, ‖X t ω‖ ≤ U ω) ∧
      (∫ ω, (U ω)^2 ∂P) ≤ 2 * (A : ℝ)^2 + k *
        ((T : ℝ) + T * ((2 * (A : ℝ)^2 + k * T) * Real.exp (k * T))) := by
  dsimp only
  let k : ℝ := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hm := one_wall_bounded_prefix_second_moment_exp
    hB ℱ hBa hind b σ Cb Cσ K A hb hσ hbg hσg ξ Z L R S X I hX
    hXa hXc hXb hIm hI2 hIc T hH hZ hAR hcap
  obtain ⟨U, hU2, hUp, hUe⟩ := one_wall_bounded_prefix_L2_envelope
    hB ℱ hBa hind b σ Cb Cσ K A hb hσ hbg hσg ξ Z L R S X I hX
    hXa hXc hXb hIm hI2 hIc T hH hZ hAR hcap
  refine ⟨U, hU2, hUp, hUe.trans ?_⟩
  have hi : (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (X r.toNNReal ω)^2 ∂P) ≤
      T * ((2 * (A : ℝ)^2 + k * T) * Real.exp (k * T)) := by
    calc
      _ ≤ ∫ _r in Ioc (0 : ℝ) (T : ℝ), (2 * (A : ℝ)^2 + k * T) * Real.exp (k * T) := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
          (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have ht : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
        have hexp : Real.exp (k * (r.toNNReal : ℝ)) ≤ Real.exp (k * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hk)
        exact (hm r.toNNReal ht).trans
          (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ = _ := by simp [Real.volume_real_Ioc_of_le T.coe_nonneg, mul_comm]
  change 2 * (A : ℝ)^2 + k * ((T : ℝ) + _) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hi hk]

end InterlacingDiffusions.Stochastic
