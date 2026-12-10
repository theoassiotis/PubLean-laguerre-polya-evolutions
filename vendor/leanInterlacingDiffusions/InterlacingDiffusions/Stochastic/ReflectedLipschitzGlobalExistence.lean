module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzSequence
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzVolterraGeometric
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzLimit
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzLimitPrefix
import Mathlib.Tactic

/-! Genuine reflected stochastic fixed points on an arbitrary finite prefix for
bounded globally Lipschitz drift and diffusion. The explicit usual-completeness
premise and uniform wall L² envelope are restrictions of this intermediary.
The walls are frozen only beyond the specified prefix. This does not prove
the CLG weak-existence assertion of arXiv:1607.07182v3 Proposition5.1. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

private theorem global_reflected_norm_le_wall_norms {Ω : Type*}
    (D : Ω → Reflection.GlobalData) (ω : Ω) (t : ℝ≥0) :
    ‖additiveReflectedPath D t ω‖ ≤ ‖(D ω).lower t‖ + ‖(D ω).upper t‖ := by
  have hL := (Reflection.globalSolution (D ω)).lower_bound t
  have hU := (Reflection.globalSolution (D ω)).upper_bound t
  change (D ω).lower t ≤ additiveReflectedPath D t ω at hL
  change additiveReflectedPath D t ω ≤ (D ω).upper t at hU
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have h := neg_abs_le ((D ω).lower t)
    have hn := abs_nonneg ((D ω).upper t)
    linarith
  · have h := le_abs_self ((D ω).upper t)
    have hn := abs_nonneg ((D ω).lower t)
    linarith

/-- The bounded reflected fixed point retains the actual iterates of
its construction and their almost-sure convergence through the horizon. -/
theorem exists_bounded_lipschitz_reflected_on_arbitrary_prefix_with_picard {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (T : ℝ≥0) (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (C : Ω → ℝ) (hC2 : MemLp C 2 P)
    (hwallBound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ C ω) :
    ∃ D : Ω → Reflection.GlobalData, ∃ I : ℝ≥0 → Ω → ℝ,
      (∀ ω, (D ω).lower = Reflection.stoppedContinuous (l ω) T ∧
        (D ω).upper = Reflection.stoppedContinuous (u ω) T) ∧
      StronglyAdapted ℱ (additiveReflectedPath D) ∧
      StronglyAdapted ℱ (fun t ω =>
        additiveReflectedLower D ω t - additiveReflectedUpper D ω t) ∧
      (∀ ω, additiveReflectedPath D 0 ω = ξ ω) ∧
      StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath D t ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) + I t ω +
        additiveReflectedLower D ω t - additiveReflectedUpper D ω t) ∧
      (∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (fun s ω => σ (additiveReflectedPath D s ω)) t ∧
          I t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      ∃ X : ℕ → ℝ≥0 → Ω → ℝ,
      ∃ Dk : ℕ → Ω → Reflection.GlobalData,
      ∃ Jk : ℕ → ℝ≥0 → Ω → ℝ,
        X 0 = (fun _ => ξ) ∧
        (∀ n, X (n + 1) = additiveReflectedPath (Dk n)) ∧
        (∀ n, StronglyAdapted ℱ (X n)) ∧
        (∀ n ω, Continuous (fun t => X n t ω)) ∧
        (∀ n ω, X n 0 ω = ξ ω) ∧
        (∀ n ω, (Dk n ω).lower = Reflection.stoppedContinuous (l ω) T ∧
          (Dk n ω).upper = Reflection.stoppedContinuous (u ω) T) ∧
        (∀ᵐ ω ∂P, ∀ n t, (Dk n ω).input t = ξ ω +
          (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X n r.toNNReal ω)) + Jk n t ω) ∧
        (∀ n, ∀ᵐ ω ∂P, Continuous (fun t => Jk n t ω)) ∧
        (∀ n t, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun s ω => σ (X n s ω)) t ∧
          Jk n t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        (∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun n => X n t ω) atTop
          (𝓝 (additiveReflectedPath D t ω)))
 := by
  let ll := fun ω => Reflection.stoppedContinuous (l ω) T
  let uu := fun ω => Reflection.stoppedContinuous (u ω) T
  have hlla : Adapted ℱ (fun t ω => ll ω t) :=
    fun t => hl.measurable_le (min_le_left t T)
  have huua : Adapted ℱ (fun t ω => uu ω t) :=
    fun t => hu.measurable_le (min_le_left t T)
  have hsep' : ∀ ω t, ll ω t < uu ω t :=
    fun ω t => hsep ω (min t T) (min_le_right t T)
  have hinitL' : ∀ ω, ll ω 0 ≤ ξ ω := by simpa [ll] using hinitL
  have hinitU' : ∀ ω, ξ ω ≤ uu ω 0 := by simpa [uu] using hinitU
  obtain ⟨X, D, I, hX0, hnext, hXa, hXc, hXinit, hDwall, _, hnoise, hrec, hraw⟩ :=
    exists_bounded_reflected_picard_sequence hB ℱ hBa hind hnull b σ hbL.continuous hσL.continuous
      Cb Cσ hb hσ ξ hξa hξ2 ll uu hlla huua hsep' hinitL' hinitU'
  have hEqn (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, additiveReflectedPath (D n) t ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X n r.toNNReal ω)) + I n t ω +
      additiveReflectedLower (D n) ω t - additiveReflectedUpper (D n) ω t := by
    rw [← hnext n]
    exact hrec.mono fun _ h => h n
  have hDn0 (n : ℕ) (ω : Ω) : additiveReflectedPath (D n) 0 ω = ξ ω := by
    rw [← hnext n]
    exact hXinit (n + 1) ω
  have hDinput : ∀ᵐ ω ∂P, ∀ n t, (D n ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X n r.toNNReal ω)) + I n t ω :=
    ae_all_iff.mpr (fun n => reflected_picard_input_eq b ξ (X n) (I n) (D n) (hEqn n))
  have hIt (n : ℕ) := reflected_picard_noise_characterization hB.toIsPreBrownianReal
    ℱ hBa hind b σ ξ (X n) (I n) (D n) (hDn0 n) (hEqn n) (by
      intro t
      simpa only [hnext n] using hraw n t)
  have hwall (n : ℕ) (ω : Ω) : (D (n + 1) ω).lower = (D n ω).lower ∧
      (D (n + 1) ω).upper = (D n ω).upper :=
    ⟨(hDwall (n + 1) ω).1.trans (hDwall n ω).1.symm,
      (hDwall (n + 1) ω).2.trans (hDwall n ω).2.symm⟩
  have hXbound (n : ℕ) (ω : Ω) (t : ℝ≥0) : ‖X (n + 1) t ω‖ ≤ C ω := by
    rw [hnext n]
    calc
      _ ≤ ‖(D n ω).lower t‖ + ‖(D n ω).upper t‖ := global_reflected_norm_le_wall_norms (D n) ω t
      _ = ‖l ω (min t T)‖ + ‖u ω (min t T)‖ := by rw [(hDwall n ω).1, (hDwall n ω).2]; rfl
      _ ≤ C ω := hwallBound ω (min t T) (min_le_right t T)
  have hX2 (n : ℕ) (t : ℝ≥0) : MemLp (X n t) 2 P := by
    cases n with
    | zero => simpa only [hX0] using hξ2
    | succ n =>
      apply hC2.of_le (((hXa (n + 1) t).mono (ℱ.le t)).aestronglyMeasurable)
      exact Eventually.of_forall fun ω => (hXbound n ω t).trans (le_abs_self _)
  let U0 := fun ω => C ω + ‖ξ ω‖
  have hU02 : MemLp U0 2 P := hC2.add hξ2.norm
  let A := ∫ ω, U0 ω ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have hU0 : ∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖X 1 t ω - X 0 t ω‖ ≤ U0 ω := by
    exact Eventually.of_forall fun ω t _ => by
      rw [hX0]
      exact (norm_sub_le _ _).trans (add_le_add (hXbound 0 ω t) le_rfl)
  let c : ℝ := 4 * (8 * (Lb : ℝ) ^ 2 * T + 32 * (Lσ : ℝ) ^ 2) + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hweight : 4 * (8 * (Lb : ℝ) ^ 2 * T + 32 * (Lσ : ℝ) ^ 2) ≤ c := by
    dsimp only [c]; linarith
  let A' := A * Real.exp (c * T)
  have hA' : 0 ≤ A' := mul_nonneg hA (Real.exp_nonneg _)
  obtain ⟨U, hU2, hUbound, hUe⟩ := exists_reflected_picard_weighted_envelopes
    hB.toIsPreBrownianReal ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ X D I
    hnext hXa (fun n => Eventually.of_forall (hXc n)) hX2 hwall hDinput hIt
    (fun n => (hnoise n).2.1) (fun n => (hnoise n).2.2.1) (fun n => (hnoise n).2.2.2)
    T A hA U0 hU02 hU0 le_rfl c hc hweight
  obtain ⟨hZa, hZpath, hZms⟩ := reflected_picard_continuous_limit_of_L2_dominators ℱ X hXa
    (fun n => Eventually.of_forall (hXc n)) hX2 T U hU2
    (fun n => hUbound.mono fun _ h => h n) A' hA' hUe
  let Z := picardContinuousLimit X T
  obtain ⟨E, J, hEwall, hEa, hEnet, hEinit, hJa, hJm, hJc, hJ2, hEeq, hEraw⟩ :=
    exists_bounded_reflected_picard_step hB ℱ hBa hind hnull b σ hbL.continuous hσL.continuous
      Cb Cσ hb hσ ξ hξa hξ2 ll uu hlla huua hsep' hinitL' hinitU'
      Z hZa (hZpath.mono fun _ h => h.1)
  have hEinput := reflected_picard_input_eq b ξ Z J E hEeq
  have hJt := reflected_picard_noise_characterization hB.toIsPreBrownianReal ℱ hBa hind
    b σ ξ Z J E hEinit hEeq hEraw
  have hpoint (t : ℝ≥0) (ht : t ≤ T) :
      additiveReflectedPath E t =ᵐ[P] Z t := by
    have hcompare (n : ℕ) :
        MemLp (fun ω => X (n + 1) t ω - additiveReflectedPath E t ω) 2 P ∧
        (∫ ω, (X (n + 1) t ω - additiveReflectedPath E t ω) ^ 2 ∂P) ≤
          (8 * (Lb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 32 * (Lσ : ℝ) ^ 2 * T) *
            (4 * A' * (1 / 4 : ℝ) ^ n) := by
      have hXZ (s : ℝ≥0) (hs : s ≤ T) :
          (∫ ω, (X n s ω - Z s ω) ^ 2 ∂P) ≤ 4 * A' * (1 / 4 : ℝ) ^ n := by
        simpa only [min_eq_left hs] using (hZms s).2.2 n
      have hDEwall (ω : Ω) : (D n ω).lower = (E ω).lower ∧ (D n ω).upper = (E ω).upper :=
        ⟨(hDwall n ω).1.trans (hEwall ω).1.symm,
          (hDwall n ω).2.trans (hEwall ω).2.symm⟩
      have hDa : StronglyAdapted ℱ (additiveReflectedPath (D n)) := by rw [← hnext n]; exact hXa _
      have h := reflected_picard_successor_difference_bound hB.toIsPreBrownianReal ℱ hBa hind
        b σ Lb Lσ Cb Cσ hbL hσL hb hσ (X n) Z (hXa n) hZa
        (Eventually.of_forall (hXc n)) (hZpath.mono fun _ h => h.1) (hX2 n)
        (fun s => (hZms s).1) T (4 * A' * (1 / 4 : ℝ) ^ n) hXZ ξ (D n) E (I n) J
        hDEwall (hDinput.mono fun _ h => h n) hEinput (hIt n) hJt hDa hEa
        (hnoise n).2.1 hJm (hnoise n).2.2.1 hJc (hnoise n).2.2.2 hJ2 t ht
      simpa only [← hnext n] using h
    have hpow : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim : Tendsto
        (fun n => ∫ ω, (X (n + 1) t ω - additiveReflectedPath E t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
      apply squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _))
        (fun n => (hcompare n).2)
      simpa only [mul_zero] using (hpow.const_mul (4 * A')).const_mul
        (8 * (Lb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 32 * (Lσ : ℝ) ^ 2 * T)
    have hm := real_tendstoInMeasure_of_mean_square_tendsto
      (fun n => X (n + 1) t) (additiveReflectedPath E t) (fun n => (hcompare n).1) hlim
    have hp : ∀ᵐ ω ∂P, Tendsto (fun n => X (n + 1) t ω) atTop (𝓝 (Z t ω)) := by
      filter_upwards [hZpath] with ω hω
      have h := hω.2 t
      rw [min_eq_left ht] at h
      exact (tendsto_add_atTop_iff_nat 1).mpr h
    exact (tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_ae
        (fun n => ((hXa (n + 1) t).mono (ℱ.le t)).aestronglyMeasurable) hp) hm).symm
  have hpre : ∀ᵐ ω ∂P, ∀ t, t ≤ T → Z t ω = additiveReflectedPath E t ω := by
    have hcommon := continuous_process_indistinguishable
      (fun t ω => additiveReflectedPath E (min t T) ω)
      (fun t ω => Z (min t T) ω)
      (Eventually.of_forall fun ω => (Reflection.globalMap (E ω)).continuous.comp
        (continuous_id.min continuous_const))
      (hZpath.mono fun _ h => h.1.comp (continuous_id.min continuous_const))
      (fun t => hpoint (min t T) (min_le_right t T))
    filter_upwards [hcommon] with ω hω t ht
    simpa only [min_eq_left ht] using (hω t).symm
  have hdrift := prefix_equal_drift_integrals Z (additiveReflectedPath E) b T hpre
  refine ⟨E, J, hEwall, hEa, hEnet, hEinit, hJa, hJm, hJc, hJ2, ?_, ?_, ?_⟩
  · filter_upwards [hEeq, hdrift] with ω he hd t ht
    rw [he t, hd t ht]
  · intro t ht
    obtain ⟨H, hH, hJH⟩ := hJt t
    exact ⟨H, hH.trans (prefix_equal_horizonIntegrand Z (additiveReflectedPath E) σ T hpre t ht), hJH⟩
  · exact ⟨X, D, I, hX0, hnext, hXa, hXc, hXinit, hDwall, hDinput,
      (fun n => (hnoise n).2.2.1), hIt, by
        filter_upwards [hZpath, hpre] with ω hω he t ht
        have h := hω.2 t
        rw [min_eq_left ht] at h
        change Tendsto (fun n => X n t ω) atTop (𝓝 (Z t ω)) at h
        rwa [he t ht] at h⟩

/-- Genuine bounded Lipschitz reflected fixed point on a finite horizon. -/
theorem exists_bounded_lipschitz_reflected_on_arbitrary_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (T : ℝ≥0) (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (C : Ω → ℝ) (hC2 : MemLp C 2 P)
    (hwallBound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ C ω) :
    ∃ D : Ω → Reflection.GlobalData, ∃ I : ℝ≥0 → Ω → ℝ,
      (∀ ω, (D ω).lower = Reflection.stoppedContinuous (l ω) T ∧
        (D ω).upper = Reflection.stoppedContinuous (u ω) T) ∧
      StronglyAdapted ℱ (additiveReflectedPath D) ∧
      StronglyAdapted ℱ (fun t ω =>
        additiveReflectedLower D ω t - additiveReflectedUpper D ω t) ∧
      (∀ ω, additiveReflectedPath D 0 ω = ξ ω) ∧
      StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath D t ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) + I t ω +
        additiveReflectedLower D ω t - additiveReflectedUpper D ω t) ∧
      ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (fun s ω => σ (additiveReflectedPath D s ω)) t ∧
          I t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
 := by
  obtain ⟨D, I, hwall, hDa, hnet, hinit, hIa, hIm, hIc, hI2, heq, hraw, _⟩ :=
    exists_bounded_lipschitz_reflected_on_arbitrary_prefix_with_picard
      hB ℱ hBa hind hnull b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ hξa hξ2
      l u hl hu T hsep hinitL hinitU C hC2 hwallBound
  exact ⟨D,I,hwall,hDa,hnet,hinit,hIa,hIm,hIc,hI2,heq,hraw⟩

end InterlacingDiffusions.Stochastic
