module

public import LaguerrePolyaEvolutions.CompensatedIncrements
public import GLNSpde.Entire.GLResidual
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A bounded real martingale multiplied by an adapted time primitive.
The compensation is proved by Fubini and tests against events in the original
filtration, without a semimartingale change-of-variables theorem. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft
open scoped NNReal

namespace LaguerrePolyaEvolutions

/-- `A_t M_t - ∫₀ᵗ b_r M_r dr`, with `A_t = ∫₀ᵗ b_r dr`. -/
def finiteVariationProduct {Ω : Type} (b M : Process Ω ℝ) (t : Time) (ω : Ω) : ℝ :=
  timeIntegral (fun r => b r ω) t * M t ω - timeIntegral (fun r => b r ω * M r ω) t

private lemma integral_weighted_martingale_eq {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m} {M : Process Ω ℝ}
    (hM : Martingale M F P) {s t : Time} (hst : s ≤ t) {Z : Ω → ℝ}
    (hZ : StronglyMeasurable[F s] Z) {B : ℝ} (hbound : ∀ ω, ‖Z ω‖ ≤ B)
    {C : Set Ω} (hC : MeasurableSet[F s] C) :
    ∫ ω in C, Z ω * M t ω ∂P = ∫ ω in C, Z ω * M s ω ∂P := by
  have hi : Integrable (Z * M t) P := (hM.integrable t).bdd_mul
    (hZ.mono (F.le s)).aestronglyMeasurable (Eventually.of_forall hbound)
  have hc := condExp_mul_of_stronglyMeasurable_left hZ hi (hM.integrable t)
  simp only [Pi.mul_def] at hc
  rw [← setIntegral_condExp (f := fun ω => Z ω * M t ω) (F.le s) hi hC]
  apply setIntegral_congr_ae (F.le s _ hC)
  filter_upwards [hc, hM.condExp_ae_eq hst] with ω hp hm _
  rw [hp, hm]

lemma stronglyMeasurable_process_of_progressive {Ω : Type} [m : MeasurableSpace Ω]
    {F : Filtration Time m} {Y : Process Ω ℝ} (hY : IsStronglyProgressive F Y) :
    StronglyMeasurable (Function.uncurry Y) := by
  let U (n : ℕ) (q : Time × Ω) := Y (min q.1 n) q.2
  have hU (n : ℕ) : StronglyMeasurable (U n) := by
    have hω : @Measurable Ω Ω m (F n) id := measurable_iff_comap_le.mpr (by simpa using F.le n)
    exact (hY n).comp_measurable
      (((measurable_fst.min measurable_const).subtype_mk
        (h := fun q : Time × Ω => min_le_right q.1 (n : Time))).prodMk
          (hω.comp measurable_snd))
  apply stronglyMeasurable_of_tendsto atTop hU
  apply tendsto_pi_nhds.mpr
  intro q
  obtain ⟨N, hN⟩ := exists_nat_ge q.1
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [U, Function.uncurry, min_eq_left (hN.trans (Nat.cast_le.mpr hn))]

lemma stronglyAdapted_timeIntegral_of_progressive {Ω : Type} [m : MeasurableSpace Ω]
    {F : Filtration Time m} {Y : Process Ω ℝ} (hY : IsStronglyProgressive F Y) :
    StronglyAdapted F (fun t ω => timeIntegral (fun r => Y r ω) t) := by
  intro t
  let : MeasurableSpace Ω := F t
  let Z (q : ℝ × Ω) := Y (min q.1.toNNReal t) q.2
  have hZ : StronglyMeasurable[((borel ℝ).prod (F t))] Z :=
    (hY t).comp_measurable
      ((((continuous_real_toNNReal.measurable.comp measurable_fst).min measurable_const).subtype_mk
        (h := fun q : ℝ × Ω => min_le_right q.1.toNNReal t)).prodMk measurable_snd)
  have hi := hZ.integral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))
  have he (ω : Ω) : timeIntegral (fun r => Y r ω) t =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), Z (r, ω) := by
    rw [timeIntegral, ← intervalIntegral.integral_of_le t.coe_nonneg]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    have hrt : r.toNNReal ≤ t := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal _ hr.1] using hr.2
    simp only [Z, min_eq_left hrt]
  simpa only [he] using hi

private lemma bounded_intervalIntegrable (f : Time → ℝ) (hf : StronglyMeasurable f)
    {B : ℝ} (hB : ∀ r, ‖f r‖ ≤ B) (t : Time) :
    IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume 0 t := by
  rw [intervalIntegrable_iff, uIoc_of_le t.coe_nonneg]
  exact Integrable.of_bound (hf.comp_measurable continuous_real_toNNReal.measurable).aestronglyMeasurable
    B (Eventually.of_forall fun r => hB r.toNNReal)

section Bounded

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {b M : Process Ω ℝ}
    (hM : Martingale M F P) (hbp : IsStronglyProgressive F b)
    (hMc : ∀ ω, Continuous (fun r => M r ω))
    {B C : ℝ} (hB : 0 ≤ B)
    (hbB : ∀ t ω, ‖b t ω‖ ≤ B) (hMC : ∀ t ω, ‖M t ω‖ ≤ C)

include hM hbp hMc hB hbB hMC

private lemma finiteVariationProduct_kernel_integrable (t : Time) (A : Set Ω) :
    Integrable (fun q : ℝ × Ω => b q.1.toNNReal q.2 * (M t q.2 - M q.1.toNNReal q.2))
      ((volume.restrict (uIoc (0 : ℝ) (t : ℝ))).prod (P.restrict A)) := by
  have hbj := stronglyMeasurable_process_of_progressive hbp
  have hmj := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hMc
    (fun r => (hM.stronglyAdapted r).mono (F.le r))
  have hmap : Measurable (fun q : ℝ × Ω => (q.1.toNNReal, q.2)) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  let : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (t : ℝ))) := by
    rw [uIoc_of_le t.coe_nonneg]
    infer_instance
  apply Integrable.of_bound
    (((hbj.comp_measurable hmap).mul
      (((hM.stronglyAdapted t).mono (F.le t)).comp_measurable measurable_snd |>.sub
        (hmj.comp_measurable hmap))).aestronglyMeasurable) (B * (2*C))
  exact Eventually.of_forall fun q => by
    dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, Function.uncurry]
    rw [norm_mul]
    apply mul_le_mul (hbB _ _) ?_ (norm_nonneg _) hB
    exact (norm_sub_le _ _).trans (by linarith [hMC t q.2, hMC q.1.toNNReal q.2])

omit [IsProbabilityMeasure P] hM in
private lemma finiteVariationProduct_eq_integral (t : Time) (ω : Ω) :
    finiteVariationProduct b M t ω =
      ∫ r in (0 : ℝ)..(t : ℝ), b r.toNNReal ω * (M t ω - M r.toNNReal ω) := by
  have hbj := stronglyMeasurable_process_of_progressive hbp
  have hbs : StronglyMeasurable (fun r => b r ω) :=
    hbj.comp_measurable (measurable_id.prodMk measurable_const)
  have hms : StronglyMeasurable (fun r => M r ω) := (hMc ω).stronglyMeasurable
  have hi1 := bounded_intervalIntegrable (fun r => b r ω * M t ω) (hbs.mul_const _) (fun r => by
    rw [norm_mul]
    exact mul_le_mul (hbB r ω) (hMC t ω) (norm_nonneg _) hB) t
  have hi2 := bounded_intervalIntegrable (fun r => b r ω * M r ω) (hbs.mul hms) (fun r => by
    rw [norm_mul]
    exact mul_le_mul (hbB r ω) (hMC r ω) (norm_nonneg _) hB) t
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (f := fun r => b r.toNNReal ω * M t ω)
    (g := fun r => b r.toNNReal ω * M r.toNNReal ω) hi1 hi2,
    intervalIntegral.integral_mul_const]
  rfl

/-- Original-event tests for the bounded finite-variation product compensation. -/
lemma finiteVariationProduct_setIntegral_eq {s t : Time} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    ∫ ω in A, finiteVariationProduct b M t ω ∂P =
      ∫ ω in A, finiteVariationProduct b M s ω ∂P := by
  let G (v : Time) (r : ℝ) : ℝ := ∫ ω in A, b r.toNNReal ω * (M v ω - M r.toNNReal ω) ∂P
  have hswap (v : Time) : (∫ ω in A, finiteVariationProduct b M v ω ∂P) =
      ∫ r in (0 : ℝ)..(v : ℝ), G v r := by
    simp_rw [finiteVariationProduct_eq_integral hbp hMc hB hbB hMC]
    exact (intervalIntegral_integral_swap
      (finiteVariationProduct_kernel_integrable hM hbp hMc hB hbB hMC v A)).symm
  have hint : IntervalIntegrable (G t) volume (0 : ℝ) t :=
    intervalIntegrable_iff.mpr
      (finiteVariationProduct_kernel_integrable hM hbp hMc hB hbB hMC t A).integral_prod_left
  have hi0s : IntervalIntegrable (G t) volume (0 : ℝ) s := by
    apply hint.mono_set
    rw [uIcc_of_le s.coe_nonneg, uIcc_of_le t.coe_nonneg]
    exact Icc_subset_Icc le_rfl (by exact_mod_cast hst)
  have hist : IntervalIntegrable (G t) volume (s : ℝ) t := by
    apply hint.mono_set
    rw [uIcc_of_le (by exact_mod_cast hst : (s : ℝ) ≤ t), uIcc_of_le t.coe_nonneg]
    exact Icc_subset_Icc s.coe_nonneg le_rfl
  have hprod (r v : Time) : Integrable (fun ω => b r ω * M v ω) P :=
    (hM.integrable v).bdd_mul ((hbp.stronglyAdapted r).mono (F.le r)).aestronglyMeasurable
      (Eventually.of_forall (hbB r))
  have hearly : (∫ r in (0 : ℝ)..(s : ℝ), G t r) = ∫ r in (0 : ℝ)..(s : ℝ), G s r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le s.coe_nonneg] at hr
    have hrs : r.toNNReal ≤ s := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal _ hr.1] using hr.2
    have hz : StronglyMeasurable[F s] (b r.toNNReal) := (hbp.stronglyAdapted _).mono (F.mono hrs)
    dsimp only [G]
    simp_rw [mul_sub]
    rw [integral_sub (hprod _ _).integrableOn (hprod _ _).integrableOn,
      integral_sub (hprod _ _).integrableOn (hprod _ _).integrableOn,
      integral_weighted_martingale_eq hM hst hz (hbB _) hA]
  have hlate : (∫ r in (s : ℝ)..(t : ℝ), G t r) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by exact_mod_cast hst : (s : ℝ) ≤ t)] at hr
    have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.1
    have hsr : s ≤ r.toNNReal := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal _ hr0] using hr.1
    have hrt : r.toNNReal ≤ t := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal _ hr0] using hr.2
    dsimp only [G]
    simp_rw [mul_sub]
    rw [integral_sub (hprod _ _).integrableOn (hprod _ _).integrableOn,
      integral_weighted_martingale_eq hM hrt (hbp.stronglyAdapted _) (hbB _) (F.mono hsr _ hA), sub_self]
  rw [hswap t, hswap s, ← intervalIntegral.integral_add_adjacent_intervals hi0s hist, hearly, hlate, add_zero]

private lemma finiteVariationProduct_integrable (t : Time) :
    Integrable (finiteVariationProduct b M t) P := by
  have hi := (finiteVariationProduct_kernel_integrable hM hbp hMc hB hbB hMC t univ).integral_prod_right
  have hrep : (fun ω => finiteVariationProduct b M t ω) =
      (fun ω => ∫ r in (0 : ℝ)..(t : ℝ), b r.toNNReal ω * (M t ω - M r.toNNReal ω)) :=
    funext (finiteVariationProduct_eq_integral hbp hMc hB hbB hMC t)
  change Integrable (fun ω => finiteVariationProduct b M t ω) P
  rw [hrep]
  simpa only [Measure.restrict_univ, intervalIntegral.integral_of_le t.coe_nonneg,
    uIoc_of_le t.coe_nonneg] using hi

/-- The finite-variation product compensation is a true martingale for bounded
data with progressively measurable density on the original filtration. Global bounds are convenient for
stopped, bounded-horizon applications. The density may jump at a stopping time; no Brownian representation is used. -/
lemma martingale_finiteVariationProduct : Martingale (finiteVariationProduct b M) F P := by
  have hmp := hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc
  have hNa : StronglyAdapted F (finiteVariationProduct b M) := by
    intro t
    exact (((stronglyAdapted_timeIntegral_of_progressive hbp t).mul (hM.stronglyAdapted t)).sub
      (stronglyAdapted_timeIntegral_of_progressive (hbp.mul hmp) t))
  refine ⟨hNa, ?_⟩
  intro s t hst
  apply (ae_eq_condExp_of_forall_setIntegral_eq (F.le s)
    (finiteVariationProduct_integrable hM hbp hMc hB hbB hMC t)
    (fun A _ _ => (finiteVariationProduct_integrable hM hbp hMc hB hbB hMC s).integrableOn)
    (fun A hA _ => (finiteVariationProduct_setIntegral_eq hM hbp hMc hB hbB hMC hst hA).symm)
    (hNa s).aestronglyMeasurable).symm

end Bounded

/-- A bounded initial measurable factor may multiply a true martingale without
changing the filtration. This covers the initial-coordinate cross term. -/
lemma martingale_mul_initial {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration Time m} {M : Process Ω ℝ}
    (hM : Martingale M F P) (Z : Ω → ℝ) (hZ : StronglyMeasurable[F 0] Z)
    {B : ℝ} (hbound : ∀ ω, ‖Z ω‖ ≤ B) : Martingale (fun t ω => Z ω * M t ω) F P := by
  have hz (s : Time) : StronglyMeasurable[F s] Z := hZ.mono (F.mono bot_le)
  refine ⟨fun t => (hz t).mul (hM.stronglyAdapted t), ?_⟩
  intro s t hst
  have hi : Integrable (Z * M t) P := (hM.integrable t).bdd_mul
    ((hz s).mono (F.le s)).aestronglyMeasurable (Eventually.of_forall hbound)
  have hc := condExp_mul_of_stronglyMeasurable_left (hz s) hi (hM.integrable t)
  simp only [Pi.mul_def] at hc
  filter_upwards [hc, hM.condExp_ae_eq hst] with ω hp hm
  rw [hp, hm]

/-- Ordinary integration by parts for a continuous time density. Evaluating this
identity at a stopped horizon requires no stochastic change-of-variables rule. -/
lemma integral_primitive_sq (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) :
    (∫ r in (0 : ℝ)..T, f r)^2 = 2 * ∫ r in (0 : ℝ)..T, (∫ q in (0 : ℝ)..r, f q) * f r := by
  let A (r : ℝ) := ∫ q in (0 : ℝ)..r, f q
  have hd (r : ℝ) : HasDerivAt A (f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hA.continuousOn hA.continuousOn (fun r _ => hd r) (fun r _ => hd r)
    (hf.intervalIntegrable 0 T) (hf.intervalIntegrable 0 T)
  have he : (fun r => f r * A r + A r * f r) = (fun r => 2 * (A r * f r)) := by
    ext r
    ring
  rw [he, intervalIntegral.integral_const_mul] at h
  simpa [A, pow_two] using h.symm

/-- The same primitive-square identity with a finite stopping cutoff. Its density
is allowed its indicator jump at the cutoff. -/
lemma stopped_integral_primitive_sq (f : ℝ → ℝ) (hf : Continuous f) {T τ : ℝ}
    (hT : 0 ≤ T) (hτ : 0 ≤ τ) :
    (∫ r in (0 : ℝ)..min T τ, f r)^2 =
      2 * ∫ r in (0 : ℝ)..T,
        (∫ q in (0 : ℝ)..min r τ, f q) * (if r ≤ τ then f r else 0) := by
  rw [integral_primitive_sq f hf (min T τ)]
  congr 1
  rw [← intervalIntegral.integral_indicator
    (show min T τ ∈ Icc (0 : ℝ) T from ⟨le_min hT hτ, min_le_left _ _⟩)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hT] at hr
  by_cases hrτ : r ≤ τ
  · have hrc : r ≤ min T τ := le_min hr.2 hrτ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hrc, ite_true, hrτ, min_eq_left hrτ]
  · have hrc : ¬r ≤ min T τ := fun h => hrτ (h.trans (min_le_right _ _))
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hrc, ite_false, hrτ, mul_zero]

end LaguerrePolyaEvolutions
