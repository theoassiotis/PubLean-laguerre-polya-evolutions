module

public import InterlacingDiffusions.Stochastic.ReflectedYWExistenceApproximation
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzLimitPrefix
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzLimit
public import InterlacingDiffusions.Stochastic.ReflectedApproximationDrivers
public import InterlacingDiffusions.Analysis.DiffusionCoefficientLimitApproximation
import Mathlib.Tactic

/-! Identify an actual reflected limit from geometric uniform L²
approximants. This intermediary requires the actual constructed approximants
and their actual dominators; the general YW constructor discharges these
inputs separately. No limit equation or fixed-point identity is assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

lemma reflected_prefix_input_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (b : ℝ → ℝ) (ξ : Ω → ℝ)
    (Y I : ℝ≥0 → Ω → ℝ) (D : Ω → Reflection.GlobalData) (T : ℝ≥0)
    (hEq : ∀ᵐ ω ∂P, ∀ t ≤ T, additiveReflectedPath D t ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + I t ω +
      additiveReflectedLower D ω t - additiveReflectedUpper D ω t) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + I t ω := by
  filter_upwards [hEq] with ω he t ht
  have hd := (Reflection.globalSolution (D ω)).decomposition t
  have h := he t ht
  change (Reflection.globalSolution (D ω)).path t = _ at h
  change (Reflection.globalSolution (D ω)).path t =
    (D ω).input t + additiveReflectedLower D ω t - additiveReflectedUpper D ω t at hd
  linarith only [hd, h]

theorem exists_bounded_reflected_limit_of_geometric_approximants {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb Cb Cσ R : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσc : Continuous σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (T : ℝ≥0) (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hwallBound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ (R : ℝ))
    (σa : ℕ → ℝ → ℝ) (Cσa : ℝ≥0)
    (hσac : ∀ n, Continuous (σa n)) (hσab : ∀ n x, ‖σa n x‖ ≤ (Cσa : ℝ))
    (ε : ℕ → ℝ≥0) (hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0))
    (happrox : ∀ n x, x ∈ Icc (-(R : ℝ)) (R : ℝ) → ‖σa n x - σ x‖ ≤ (ε n : ℝ))
    (D : ℕ → Ω → Reflection.GlobalData) (I : ℕ → ℝ≥0 → Ω → ℝ)
    (hDwall : ∀ n ω, (D n ω).lower = Reflection.stoppedContinuous (l ω) T ∧
      (D n ω).upper = Reflection.stoppedContinuous (u ω) T)
    (hXa : ∀ n, StronglyAdapted ℱ (additiveReflectedPath (D n)))
    (hDinput : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, (D n ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath (D n) r.toNNReal ω)) + I n t ω)
    (hIt : ∀ n t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σa n (additiveReflectedPath (D n) s ω)) t ∧
        I n t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hIm : ∀ n, Martingale (I n) ℱ P)
    (hIc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => I n t ω))
    (hI2 : ∀ n t, MemLp (I n t) 2 P)
    (U : ℕ → Ω → ℝ) (hU2 : ∀ n, MemLp (U n) 2 P)
    (hUbound : ∀ᵐ ω ∂P, ∀ n t, t ≤ T →
      ‖additiveReflectedPath (D (n+1)) t ω - additiveReflectedPath (D n) t ω‖ ≤ U n ω)
    (hUenergy : ∀ n, (∫ ω, U n ω ^ 2 ∂P) ≤ (1/4 : ℝ)^n) :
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
  let X := fun n => additiveReflectedPath (D n)
  have hXc (n : ℕ) (ω : Ω) : Continuous (fun t => X n t ω) :=
    (Reflection.globalMap (D n ω)).continuous
  have hXbound (n : ℕ) : ∀ ω t, ‖X n t ω‖ ≤ (R : ℝ) :=
    reflectedPath_bounded_of_stopped_walls (D n) l u T R (hDwall n) hwallBound
  have hXdomain (n : ℕ) (ω : Ω) (t : ℝ≥0) : X n t ω ∈ Icc (-(R : ℝ)) (R : ℝ) :=
    abs_le.mp (hXbound n ω t)
  have hX2 (n : ℕ) (t : ℝ≥0) : MemLp (X n t) 2 P := by
    apply (memLp_const (R : ℝ)).of_le (((hXa n t).mono (ℱ.le t)).aestronglyMeasurable)
    exact Eventually.of_forall fun ω => by simpa only [Real.norm_of_nonneg R.coe_nonneg] using hXbound n ω t
  obtain ⟨hZa, hZpath, hZms⟩ := reflected_picard_continuous_limit_of_L2_dominators ℱ X hXa
    (fun n => Eventually.of_forall (hXc n)) hX2 T U hU2
    (fun n => hUbound.mono fun _ h => h n) 1 (by norm_num)
    (fun n => by simpa only [one_mul] using hUenergy n)
  let Z := picardContinuousLimit X T
  have hZdomain : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ Icc (-(R : ℝ)) (R : ℝ) := by
    filter_upwards [hZpath] with ω hω t
    exact isClosed_Icc.mem_of_tendsto (hω.2 t) (Eventually.of_forall fun n => hXdomain n ω (min t T))
  have hpow : Tendsto (fun n : ℕ => (1/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hstateconv : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Iic T,
      (∫ ω, (X n t ω - Z t ω)^2 ∂P) < r := by
    intro r hr
    have hp : Tendsto (fun n : ℕ => 4 * (1/4 : ℝ)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow.const_mul 4
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds hr))
    refine ⟨N, fun n hn t ht => ?_⟩
    have hb := (hZms t).2.2 n
    rw [min_eq_left (show t ≤ T from ht)] at hb
    have hb' : (∫ ω, (X n t ω - Z t ω)^2 ∂P) ≤ 4 * (1/4 : ℝ)^n := by
      simpa only [mul_one] using hb
    exact hb'.trans_lt (hN n hn)
  have hnoisec := Analysis.uniform_integral_approximate_coefficient_sub_sq_tendsto_of_compact
    P isCompact_Icc hσc.continuousOn Cσ.coe_nonneg
    (fun x _ => hσ x) σa ε hε (fun n x hx => happrox n x hx)
    X Z (Iic T)
    (fun n t _ => (Eventually.of_forall fun ω => hXdomain n ω t).and
      (hZdomain.mono fun _ h => h t))
    (fun n t _ => (((hσc.comp_stronglyMeasurable (hXa n t)).mono (ℱ.le t)).aestronglyMeasurable).sub
      (((hσc.comp_stronglyMeasurable (hZa t)).mono (ℱ.le t)).aestronglyMeasurable))
    (fun n t _ => ((((hσac n).comp_stronglyMeasurable (hXa n t)).mono (ℱ.le t)).aestronglyMeasurable).sub
      (((hσc.comp_stronglyMeasurable (hZa t)).mono (ℱ.le t)).aestronglyMeasurable))
    (fun n t _ => (hX2 n t).sub (hZms t).1) hstateconv
  let Q := fun n t ω => (σa n (X n t ω) - σ (Z t ω))^2
  have hQm (n : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (Q n t) P :=
    (((((hσac n).comp_stronglyMeasurable (hXa n t)).mono (ℱ.le t)).aestronglyMeasurable).sub
      (((hσc.comp_stronglyMeasurable (hZa t)).mono (ℱ.le t)).aestronglyMeasurable)).pow 2
  have hQc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Q n t ω) := by
    filter_upwards [hZpath] with ω hω
    exact (((hσac n).comp (hXc n ω)).sub (hσc.comp hω.1)).pow 2
  have hQb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖Q n t ω‖ ≤ (((Cσa + Cσ)^2 : ℝ≥0) : ℝ) := by
    exact Eventually.of_forall fun ω t => by
      have hn : ‖σa n (X n t ω) - σ (Z t ω)‖ ≤ (Cσa : ℝ) + Cσ :=
        (norm_sub_le _ _).trans (add_le_add (hσab n _) (hσ _))
      simpa only [Q, norm_pow, NNReal.coe_pow, NNReal.coe_add] using
        pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hQtimec (n : ℕ) : Continuous (fun t => ∫ ω, Q n t ω ∂P) :=
    bounded_process_expectation_continuous (Q n) (hQm n) (hQc n) ((Cσa + Cσ)^2) (hQb n)
  let ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have htimenoise := Analysis.integral_nonneg_tendsto_of_uniform ν
    (fun n r => ∫ ω, Q n r.toNNReal ω ∂P) (Ioc (0 : ℝ) (T : ℝ))
    (ae_restrict_mem measurableSet_Ioc)
    (fun n => ((hQtimec n).comp continuous_real_toNNReal).aestronglyMeasurable)
    (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => ⟨((Cσa : ℝ) + Cσ)^2, fun r _ => by
      have hi : Integrable (Q n r.toNNReal) P :=
        (integrable_const (((Cσa : ℝ) + Cσ)^2)).mono' (hQm n r.toNNReal) (hQb n |>.mono fun _ h => h _)
      calc
        _ ≤ ∫ _ω : Ω, ((Cσa : ℝ) + Cσ)^2 ∂P :=
          integral_mono_ae hi (integrable_const _) ((hQb n).mono fun _ h => (le_abs_self _).trans (h _))
        _ = _ := by simp⟩)
    (fun r hr => by
      obtain ⟨N, hN⟩ := hnoisec.2 r hr
      exact ⟨N, fun n hn t ht => hN n hn t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)⟩)
  have hQconv : Tendsto (fun n => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, Q n r.toNNReal ω ∂P)
      atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    obtain ⟨N, hN⟩ := htimenoise.2 δ hδ
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)]
    exact hN n hn
  let ll := fun ω => Reflection.stoppedContinuous (l ω) T
  let uu := fun ω => Reflection.stoppedContinuous (u ω) T
  have hlla : Adapted ℱ (fun t ω => ll ω t) := fun t => hl.measurable_le (min_le_left t T)
  have huua : Adapted ℱ (fun t ω => uu ω t) := fun t => hu.measurable_le (min_le_left t T)
  have hsep' : ∀ ω t, ll ω t < uu ω t := fun ω t => hsep ω (min t T) (min_le_right t T)
  have hinitL' : ∀ ω, ll ω 0 ≤ ξ ω := by simpa [ll] using hinitL
  have hinitU' : ∀ ω, ξ ω ≤ uu ω 0 := by simpa [uu] using hinitU
  obtain ⟨E, J, hEwall, hEa, hEnet, hEinit, hJa, hJm, hJc, hJ2, hEeq, hEraw⟩ :=
    exists_bounded_reflected_picard_step hB ℱ hBa hind hnull b σ hbL.continuous hσc
      Cb Cσ hb hσ ξ hξa hξ2 ll uu hlla huua hsep' hinitL' hinitU'
      Z hZa (hZpath.mono fun _ h => h.1)
  have hEinput := reflected_picard_input_eq b ξ Z J E hEeq
  have hJt := reflected_picard_noise_characterization hB.toIsPreBrownianReal ℱ hBa hind
    b σ ξ Z J E hEinit hEeq hEraw
  have hEbound := reflectedPath_bounded_of_stopped_walls E l u T R hEwall hwallBound
  have hE2 (t : ℝ≥0) : MemLp (additiveReflectedPath E t) 2 P := by
    apply (memLp_const (R : ℝ)).of_le (((hEa t).mono (ℱ.le t)).aestronglyMeasurable)
    exact Eventually.of_forall fun ω => by simpa only [Real.norm_of_nonneg R.coe_nonneg] using hEbound ω t
  have hcompare (n : ℕ) : ∃ V : Ω → ℝ, MemLp V 2 P ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, ‖X n t ω - additiveReflectedPath E t ω‖ ≤ V ω) ∧
      (∫ ω, V ω^2 ∂P) ≤ 8 * (T : ℝ)^2 * ((Lb : ℝ)^2 * (4 * (1/4 : ℝ)^n)) +
        32 * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, Q n r.toNNReal ω ∂P) := by
    have hRd (t : ℝ≥0) (ht : t ≤ T) :
        (∫ ω, (b (X n t ω) - b (Z t ω))^2 ∂P) ≤ (Lb : ℝ)^2 * (4 * (1/4 : ℝ)^n) := by
      have he := (lipschitz_mean_square_le b Lb hbL (X n t) (Z t) (hX2 n t) (hZms t).1).2
      have hbnd := (hZms t).2.2 n
      simp only [min_eq_left ht, mul_one] at hbnd
      exact he.trans (mul_le_mul_of_nonneg_left hbnd (sq_nonneg _))
    obtain ⟨V, hV2, hVbound, hVe⟩ := reflected_driver_uniform_l2_bound hB.toIsPreBrownianReal
      ℱ hBa hind (fun t ω => b (X n t ω)) (fun t ω => b (Z t ω)) Cb
      (fun t => hbL.continuous.comp_stronglyMeasurable (hXa n t))
      (fun t => hbL.continuous.comp_stronglyMeasurable (hZa t))
      (Eventually.of_forall fun ω => hbL.continuous.comp (hXc n ω))
      (hZpath.mono fun _ h => hbL.continuous.comp h.1)
      (Eventually.of_forall fun ω t => ⟨hb _, hb _⟩) (D n) E T
      ((Lb : ℝ)^2 * (4 * (1/4 : ℝ)^n)) hRd ξ (I n) J
      (fun t ω => σa n (X n t ω)) (fun t ω => σ (Z t ω))
      (fun ω => ⟨(hDwall n ω).1.trans (hEwall ω).1.symm,
        (hDwall n ω).2.trans (hEwall ω).2.symm⟩)
      (hDinput n) (hEinput.mono fun _ h t _ => h t)
      (hIt n T le_rfl) (hJt T) (hIm n) hJm (hIc n) hJc (hI2 n) hJ2
    exact ⟨V, hV2, hVbound.mono fun _ h => h.2, hVe⟩
  choose V hV2 hVbound hVe using hcompare
  have hpoint (t : ℝ≥0) (ht : t ≤ T) : additiveReflectedPath E t =ᵐ[P] Z t := by
    have hcapconv : Tendsto (fun n => 8 * (T : ℝ)^2 * ((Lb : ℝ)^2 * (4 * (1/4 : ℝ)^n)) +
        32 * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, Q n r.toNNReal ω ∂P)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_add] using
        (((hpow.const_mul 4).const_mul ((Lb : ℝ)^2)).const_mul (8 * (T : ℝ)^2)).add (hQconv.const_mul 32)
    have hdiff2 (n : ℕ) := (hX2 n t).sub (hE2 t)
    have hbound (n : ℕ) :
        (∫ ω, (X n t ω - additiveReflectedPath E t ω)^2 ∂P) ≤ ∫ ω, V n ω^2 ∂P := by
      apply integral_mono_ae (hdiff2 n).integrable_sq (hV2 n).integrable_sq
      filter_upwards [hVbound n] with ω hω
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 2
      simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using hs
    have hlim := squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _)
      (fun n => (hbound n).trans (hVe n)) hcapconv
    have hm' := real_tendstoInMeasure_of_mean_square_tendsto
      (fun n => X n t) (additiveReflectedPath E t) hdiff2 hlim
    have hp : ∀ᵐ ω ∂P, Tendsto (fun n => X n t ω) atTop (𝓝 (Z t ω)) := by
      filter_upwards [hZpath] with ω hω
      simpa only [min_eq_left ht] using hω.2 t
    exact (tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_ae
        (fun n => ((hXa n t).mono (ℱ.le t)).aestronglyMeasurable) hp) hm').symm
  have hpre : ∀ᵐ ω ∂P, ∀ t, t ≤ T → Z t ω = additiveReflectedPath E t ω := by
    have hcommon := continuous_process_indistinguishable
      (fun t ω => additiveReflectedPath E (min t T) ω) (fun t ω => Z (min t T) ω)
      (Eventually.of_forall fun ω => (Reflection.globalMap (E ω)).continuous.comp (continuous_id.min continuous_const))
      (hZpath.mono fun _ h => h.1.comp (continuous_id.min continuous_const))
      (fun t => hpoint (min t T) (min_le_right t T))
    filter_upwards [hcommon] with ω hω t ht
    simpa only [min_eq_left ht] using (hω t).symm
  have hdrift := prefix_equal_drift_integrals Z (additiveReflectedPath E) b T hpre
  refine ⟨E, J, hEwall, hEa, hEnet, hEinit, hJa, hJm, hJc, hJ2, ?_, ?_⟩
  · filter_upwards [hEeq, hdrift] with ω he hd t ht
    rw [he t, hd t ht]
  · intro t ht
    obtain ⟨H, hH, hJH⟩ := hJt t
    exact ⟨H, hH.trans (prefix_equal_horizonIntegrand Z (additiveReflectedPath E) σ T hpre t ht), hJH⟩

end InterlacingDiffusions.Stochastic
