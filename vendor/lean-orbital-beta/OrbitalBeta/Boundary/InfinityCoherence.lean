module

public import OrbitalBeta.Boundary.InfinityLinks
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.Probability.ConditionalProbability

/-! Coherent laws for the deterministic infinity links. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace OrbitalBeta
open Draft Foundations

def DerivativeConsistent (a : Array) : Prop :=
  ∀ n, a n = derivativeRow (n+1) (a (n+1))

lemma measurable_eval_tailSigma (n k : ℕ) (hk : n ≤ k) :
    @Measurable Array (Row (k+1)) (tailSigma n) inferInstance (fun a => a k) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le ⟨k,hk⟩ le_rfl

lemma tailSigma_le_standard (n : ℕ) : tailSigma n ≤ (inferInstance : MeasurableSpace Array) := by
  apply iSup_le
  intro k
  exact (measurable_pi_apply k.val).comap_le

lemma measurableSet_derivativeConsistent : MeasurableSet {a : Array | DerivativeConsistent a} := by
  simp only [DerivativeConsistent, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_eq_fun (measurable_pi_apply n)
    ((continuous_derivativeRow (n+1)).measurable.comp (measurable_pi_apply (n+1)))

lemma coherent_infinity_membership {M : Law} (hM : Coherent (dixonAnderson .infinity) M)
    (n : ℕ) (E : Set Array) (hE : @MeasurableSet Array (tailSigma (n+1)) E)
    (B : Set (Row (n+1))) (hB : MeasurableSet B) :
    (M : Measure Array) (E ∩ {a | a n ∈ B}) =
      (M : Measure Array) (E ∩ {a | derivativeRow (n+1) (a (n+1)) ∈ B}) := by
  rw [hM.2 n E hE B hB]
  simp_rw [dixonAnderson_infinity, Measure.dirac_apply' _ hB]
  have hY : MeasurableSet {a : Array | derivativeRow (n+1) (a (n+1)) ∈ B} :=
    ((continuous_derivativeRow (n+1)).measurable.comp (measurable_pi_apply (n+1))) hB
  change (∫⁻ a in E,
    ({a : Array | derivativeRow (n+1) (a (n+1)) ∈ B}).indicator (fun _ => (1:ℝ≥0∞)) a
      ∂(M : Measure Array)) = _
  rw [lintegral_indicator hY, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply hY]
  congr 1
  exact inter_comm _ _

lemma ae_derivativeConsistent_of_coherent {M : Law}
    (hM : Coherent (dixonAnderson .infinity) M) :
    ∀ᵐ a ∂(M : Measure Array), DerivativeConsistent a := by
  change ∀ᵐ a ∂(M : Measure Array), ∀ n, a n = derivativeRow (n+1) (a (n+1))
  rw [ae_all_iff]
  intro n
  obtain ⟨A, hAm, hAsep⟩ := exists_seq_separating
    (α := Row (n+1)) MeasurableSet.univ univ
  have hmemb (k : ℕ) : ∀ᵐ a ∂(M : Measure Array),
      a n ∈ A k ↔ derivativeRow (n+1) (a (n+1)) ∈ A k := by
    have hY : @Measurable Array (Row (n+1)) (tailSigma (n+1)) inferInstance
        (fun a => derivativeRow (n+1) (a (n+1))) :=
      (continuous_derivativeRow (n+1)).measurable.comp
        (measurable_eval_tailSigma (n+1) (n+1) le_rfl)
    have h1 := coherent_infinity_membership hM n _ ((hY (hAm k)).compl) (A k) (hAm k)
    have h2 := coherent_infinity_membership hM n _ (hY (hAm k)) (A k)ᶜ (hAm k).compl
    have hz1 : (M : Measure Array)
        ({a | derivativeRow (n+1) (a (n+1)) ∈ A k}ᶜ ∩ {a | a n ∈ A k}) = 0 := by
      change (M : Measure Array)
        ({a | derivativeRow (n+1) (a (n+1)) ∈ A k}ᶜ ∩ {a | a n ∈ A k}) =
        (M : Measure Array) ({a | derivativeRow (n+1) (a (n+1)) ∈ A k}ᶜ ∩
          {a | derivativeRow (n+1) (a (n+1)) ∈ A k}) at h1
      simpa only [compl_inter_self, measure_empty] using h1
    have hz2 : (M : Measure Array)
        ({a | derivativeRow (n+1) (a (n+1)) ∈ A k} ∩ {a | a n ∈ (A k)ᶜ}) = 0 := by
      change (M : Measure Array)
        ({a | derivativeRow (n+1) (a (n+1)) ∈ A k} ∩ {a | a n ∈ (A k)ᶜ}) =
        (M : Measure Array) ({a | derivativeRow (n+1) (a (n+1)) ∈ A k} ∩
          {a | derivativeRow (n+1) (a (n+1)) ∈ A k}ᶜ) at h2
      simpa only [inter_compl_self, measure_empty] using h2
    rw [ae_iff]
    apply measure_mono_null (t :=
      ({a | derivativeRow (n+1) (a (n+1)) ∈ A k}ᶜ ∩ {a | a n ∈ A k}) ∪
      ({a | derivativeRow (n+1) (a (n+1)) ∈ A k} ∩ {a | a n ∈ (A k)ᶜ}))
    · intro a ha
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff] at ha ⊢
      tauto
    · exact measure_union_null hz1 hz2
  filter_upwards [ae_all_iff.mpr hmemb] with a ha
  exact hAsep (a n) trivial (derivativeRow (n+1) (a (n+1))) trivial ha

lemma coherent_infinity_of_ae_derivativeConsistent {M : Law}
    (hM : ∀ᵐ a ∂(M : Measure Array), DerivativeConsistent a) :
    Coherent (dixonAnderson .infinity) M := by
  constructor
  · filter_upwards [hM] with a ha
    intro n
    rw [ha n]
    exact derivativeRow_interlaces (n+1) (a (n+1))
  · intro n E hE B hB
    have hEa : MeasurableSet E := tailSigma_le_standard (n+1) E hE
    have hX : MeasurableSet {a : Array | a n ∈ B} := (measurable_pi_apply n) hB
    simp_rw [dixonAnderson_infinity, Measure.dirac_apply' _ hB]
    have he : (fun a : Array => B.indicator (fun _ => (1:ℝ≥0∞))
        (derivativeRow (n+1) (a (n+1)))) =ᵐ[(M : Measure Array).restrict E]
        (fun a => ({a : Array | a n ∈ B}).indicator (fun _ => (1:ℝ≥0∞)) a) := by
      filter_upwards [ae_restrict_of_ae hM] with a ha
      rw [← ha n]
      rfl
    calc
      (M : Measure Array) (E ∩ {a | a n ∈ B}) =
          ∫⁻ a in E, ({a : Array | a n ∈ B}).indicator (fun _ => (1:ℝ≥0∞)) a
            ∂(M : Measure Array) := by
        rw [lintegral_indicator hX, lintegral_const, one_mul, Measure.restrict_apply_univ,
          Measure.restrict_apply hX]
        congr 1
        exact inter_comm _ _
      _ = _ := (lintegral_congr_ae he).symm

theorem coherent_infinity_iff (M : Law) :
    Coherent (dixonAnderson .infinity) M ↔
      ∀ᵐ a ∂(M : Measure Array), DerivativeConsistent a :=
  ⟨ae_derivativeConsistent_of_coherent, coherent_infinity_of_ae_derivativeConsistent⟩

theorem coherent_infinity_dirac_iff (a : Array) :
    Coherent (dixonAnderson .infinity) (Measure.dirac a).toProbabilityMeasure ↔
      DerivativeConsistent a := by
  rw [coherent_infinity_iff]
  exact ae_dirac_iff measurableSet_derivativeConsistent

lemma isZeroOneMeasure_of_extremal_infinity {M : Law}
    (hM : Extremal (dixonAnderson .infinity) M) : IsZeroOneMeasure (M : Measure Array) := by
  constructor
  intro s hs
  by_contra h
  push Not at h
  have hs0 : (M : Measure Array) s ≠ 0 := h.1
  have hs1 : (M : Measure Array) s ≠ 1 := h.2
  have hsc0 : (M : Measure Array) sᶜ ≠ 0 := by
    rwa [ne_eq, prob_compl_eq_zero_iff hs]
  let : IsProbabilityMeasure (cond (M : Measure Array) s) := cond_isProbabilityMeasure hs0
  let : IsProbabilityMeasure (cond (M : Measure Array) sᶜ) := cond_isProbabilityMeasure hsc0
  let P : Law := (cond (M : Measure Array) s).toProbabilityMeasure
  let Q : Law := (cond (M : Measure Array) sᶜ).toProbabilityMeasure
  let r : ℝ := ((M : Measure Array) s).toReal
  have hr0 : 0 < r := ENNReal.toReal_pos hs0 (measure_ne_top _ _)
  have hr1 : r < 1 := by
    have hlt : (M : Measure Array) s < 1 := lt_of_le_of_ne prob_le_one hs1
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt
  have hP : Coherent (dixonAnderson .infinity) P :=
    coherent_infinity_of_ae_derivativeConsistent
      (cond_absolutelyContinuous.ae_le (ae_derivativeConsistent_of_coherent hM.1))
  have hQ : Coherent (dixonAnderson .infinity) Q :=
    coherent_infinity_of_ae_derivativeConsistent
      (cond_absolutelyContinuous.ae_le (ae_derivativeConsistent_of_coherent hM.1))
  have hcoef : ENNReal.ofReal r = (M : Measure Array) s :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hcoefc : ENNReal.ofReal (1-r) = (M : Measure Array) sᶜ := by
    rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one, hcoef]
    exact (prob_compl_eq_one_sub hs).symm
  have hsplit : (M : Measure Array) = ENNReal.ofReal r • (P : Measure Array) +
      ENNReal.ofReal (1-r) • (Q : Measure Array) := by
    apply Measure.ext
    intro t ht
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hcoef, hcoefc]
    exact (cond_add_cond_compl_eq (t := t) hs (M : Measure Array)).symm.trans (by
      dsimp [P,Q]
      ring)
  have hPM : P = M := (hM.2 P Q r hP hQ hr0 hr1 hsplit).1
  have hPs : (P : Measure Array) s = 1 := by
    change cond (M : Measure Array) s s = 1
    rw [cond_apply hs, inter_self, ENNReal.inv_mul_cancel hs0 (measure_ne_top _ _)]
  exact hs1 ((congrArg (fun L : Law => (L : Measure Array) s) hPM).symm.trans hPs)

theorem exists_dirac_of_extremal_infinity {M : Law}
    (hM : Extremal (dixonAnderson .infinity) M) :
    ∃ a : Array, (M : Measure Array) = Measure.dirac a ∧ DerivativeConsistent a := by
  let : IsZeroOneMeasure (M : Measure Array) := isZeroOneMeasure_of_extremal_infinity hM
  obtain ⟨a,ha⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := (M : Measure Array))
  refine ⟨a,ha,?_⟩
  have hc := ae_derivativeConsistent_of_coherent hM.1
  rw [ha] at hc
  exact (ae_dirac_iff measurableSet_derivativeConsistent).mp hc

lemma probabilityMeasure_eq_dirac_of_absolutelyContinuous {M : Law} {a : Array}
    (h : (M : Measure Array) ≪ Measure.dirac a) : (M : Measure Array) = Measure.dirac a := by
  have he : (id : Array → Array) =ᵐ[(M : Measure Array)] (fun _ => a) :=
    h.ae_eq (ae_eq_dirac id)
  have hm : Measure.map (id : Array → Array) (M : Measure Array) =
      Measure.map (fun _ : Array => a) (M : Measure Array) := Measure.map_congr he
  simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using hm

lemma extremal_of_coherent_dirac {K : Links} {M : Law} {a : Array}
    (hM : Coherent K M) (hdirac : (M : Measure Array) = Measure.dirac a) : Extremal K M := by
  refine ⟨hM, ?_⟩
  intro P Q r _ _ hr0 hr1 hsplit
  have hp : (P : Measure Array) ≪ Measure.dirac a := by
    have h := (Measure.absolutelyContinuous_smul
      (μ := (P : Measure Array)) (ENNReal.ofReal_pos.mpr hr0).ne').add_right
        (ENNReal.ofReal (1-r) • (Q : Measure Array))
    rwa [← hsplit, hdirac] at h
  have hq : (Q : Measure Array) ≪ Measure.dirac a := by
    have h := (Measure.absolutelyContinuous_smul
      (μ := (Q : Measure Array)) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr1)).ne').add_right'
        (ENNReal.ofReal r • (P : Measure Array))
    rwa [← hsplit, hdirac] at h
  constructor
  · apply Subtype.ext
    exact (probabilityMeasure_eq_dirac_of_absolutelyContinuous hp).trans hdirac.symm
  · apply Subtype.ext
    exact (probabilityMeasure_eq_dirac_of_absolutelyContinuous hq).trans hdirac.symm

/-- The purely probabilistic infinity classification: extreme coherent laws
are precisely Dirac laws on derivative-consistent arrays. -/
theorem extremal_infinity_iff (M : Law) :
    Extremal (dixonAnderson .infinity) M ↔
      ∃ a : Array, (M : Measure Array) = Measure.dirac a ∧ DerivativeConsistent a := by
  constructor
  · exact exists_dirac_of_extremal_infinity
  · rintro ⟨a,ha,hc⟩
    apply extremal_of_coherent_dirac (a := a) _ ha
    apply coherent_infinity_of_ae_derivativeConsistent
    rw [ha]
    exact (ae_dirac_iff measurableSet_derivativeConsistent).mpr hc

theorem extremal_infinity_dirac_iff (a : Array) :
    Extremal (dixonAnderson .infinity) (Measure.dirac a).toProbabilityMeasure ↔
      DerivativeConsistent a := by
  constructor
  · intro h
    exact (coherent_infinity_dirac_iff a).mp h.1
  · intro h
    exact extremal_of_coherent_dirac ((coherent_infinity_dirac_iff a).mpr h) rfl

end OrbitalBeta
