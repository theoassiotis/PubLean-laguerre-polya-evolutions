module

public import InverseWishart.LocalFactorialLimit
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

/-! The factorial correlation measures determined by Proposition 4.2's test identities. -/

@[expose] public section

open scoped BigOperators Classical ENNReal NNReal
open Filter MeasureTheory Set

namespace InverseWishart

open Draft

private def positiveLabels {r : ℕ} (e : Fin r ↪ ℕ) : Set Omega :=
  {ω | ∀ j, 0 < alphaPlus ω (e j)}

private theorem measurable_alphaPlus_entry (i : ℕ) : Measurable (fun ω : Omega => alphaPlus ω i) :=
  (measurable_pi_apply i).comp <| measurable_fst.comp <| measurable_fst.comp measurable_subtype_coe

private theorem measurableSet_positiveLabels {r : ℕ} (e : Fin r ↪ ℕ) :
    MeasurableSet (positiveLabels e) := by
  simp only [positiveLabels, ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    measurableSet_lt measurable_const (measurable_alphaPlus_entry (e j))

private def labelLocations {r : ℕ} (e : Fin r ↪ ℕ) (ω : positiveLabels e) (j : Fin r) :
    Positive := ⟨alphaPlus ω.val (e j), ω.property j⟩

private theorem measurable_labelLocations {r : ℕ} (e : Fin r ↪ ℕ) :
    Measurable (labelLocations e) :=
  measurable_pi_iff.mpr fun j =>
    ((measurable_alphaPlus_entry (e j)).comp measurable_subtype_coe).subtype_mk

private noncomputable def labelMeasure {r : ℕ} (μ : Measure Omega) (e : Fin r ↪ ℕ) :
    Measure (Fin r → Positive) :=
  (μ.comap (Subtype.val : positiveLabels e → Omega)).map (labelLocations e)

/-- Ordered factorial measure, including repeated locations when the different labels collide. -/
@[no_expose] noncomputable def factorialMeasure (r : ℕ) (μ : Measure Omega) :
    Measure (Fin r → Positive) :=
  Measure.sum (labelMeasure μ)

private noncomputable def labelObs {r : ℕ} (e : Fin r ↪ ℕ)
    (g : (Fin r → Positive) → ℝ≥0∞) (ω : Omega) : ℝ≥0∞ :=
  if h : ω ∈ positiveLabels e then g (labelLocations e ⟨ω, h⟩) else 0

private theorem measurable_labelObs {r : ℕ} (e : Fin r ↪ ℕ)
    {g : (Fin r → Positive) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (labelObs e g) :=
  (hg.comp (measurable_labelLocations e)).dite measurable_const (measurableSet_positiveLabels e)

private theorem lintegral_labelMeasure {r : ℕ} (μ : Measure Omega) (e : Fin r ↪ ℕ)
    {g : (Fin r → Positive) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂labelMeasure μ e) = ∫⁻ ω, labelObs e g ω ∂μ := by
  let S := positiveLabels e
  have hS := measurableSet_positiveLabels e
  let μS := μ.comap (Subtype.val : S → Omega)
  have hm := MeasurableEmbedding.subtype_coe hS
  have hmap : μS.map Subtype.val = μ.restrict S := map_comap_subtype_coe hS μ
  unfold labelMeasure
  rw [lintegral_map hg (measurable_labelLocations e)]
  calc
    _ = ∫⁻ ω in S, labelObs e g ω ∂μ := by
      rw [← hmap, hm.lintegral_map]
      apply lintegral_congr
      intro ω
      rw [labelObs, dite_eq_left ω.property]
    _ = _ := by
      rw [← lintegral_indicator hS]
      apply lintegral_congr
      intro ω
      by_cases hw : ω ∈ S
      · exact indicator_of_mem hw _
      · rw [indicator_of_notMem hw, labelObs, dite_eq_right hw]

private theorem lintegral_factorialMeasure {r : ℕ} (μ : Measure Omega)
    {φ : (Fin r → Positive) → ℝ} (hm : Measurable φ) (hs : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ φ x) (hi : Integrable (factorialTest φ) μ) :
    (∫⁻ x, ENNReal.ofReal (φ x) ∂factorialMeasure r μ) =
      ENNReal.ofReal (∫ ω, factorialTest φ ω ∂μ) := by
  have : Countable (Fin r ↪ ℕ) := (Function.Embedding.coe_injective (α := Fin r) (β := ℕ)).countable
  have hp (ω : Omega) : 0 ≤ factorialTest φ ω := by
    apply tsum_nonneg
    intro e
    split
    · exact hn _
    · exact le_rfl
  unfold factorialMeasure
  rw [lintegral_sum_measure]
  simp_rw [lintegral_labelMeasure μ _ hm.ennreal_ofReal]
  rw [← lintegral_tsum (fun e => (measurable_labelObs e hm.ennreal_ofReal).aemeasurable),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)]
  apply lintegral_congr
  intro ω
  obtain ⟨L, hL⟩ := factorialLabelTerm_finite hs ω
  have he (e : Fin r ↪ ℕ) :
      labelObs e (fun x => ENNReal.ofReal (φ x)) ω =
        ENNReal.ofReal (factorialLabelTerm φ (alphaPlus ω) e) := by
    unfold labelObs factorialLabelTerm
    by_cases h : ω ∈ positiveLabels e
    · have h' : ∀ j, 0 < alphaPlus ω (e j) := h
      rw [dite_eq_left h, dite_eq_left h']
      rfl
    · have h' : ¬∀ j, 0 < alphaPlus ω (e j) := h
      rw [dite_eq_right h, dite_eq_right h', ENNReal.ofReal_zero]
  simp only [he]
  change (∑' e, ENNReal.ofReal (factorialLabelTerm φ (alphaPlus ω) e)) =
    ENNReal.ofReal (∑' e, factorialLabelTerm φ (alphaPlus ω) e)
  rw [tsum_eq_sum (s := L) (fun e he => by rw [hL e he, ENNReal.ofReal_zero]), tsum_eq_sum hL,
    ENNReal.ofReal_sum_of_nonneg]
  intro e _
  unfold factorialLabelTerm
  split
  · exact hn _
  · exact le_rfl

noncomputable def inverseBesselCorrelationMeasure (ν : ℝ) (r : ℕ) :
    Measure (Fin r → Positive) :=
  (Measure.pi fun _ : Fin r => positiveLebesgue).withDensity
    (fun x => ENNReal.ofReal (kernelDet (inverseBesselKernel ν) x))

private theorem finiteOnCompacts_of_lintegral_test {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X)
    (h : ∀ {φ : X → ℝ}, Continuous φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) < ⊤) :
    IsFiniteMeasureOnCompacts μ := by
  constructor
  intro S hS
  obtain ⟨φ, hφ, hs, _, hφp⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hS isOpen_univ (subset_univ S)
  refine (le_of_eq (lintegral_indicator_one hS.isClosed.measurableSet).symm).trans_lt ?_
  refine (lintegral_mono ?_).trans_lt (h φ.continuous hs fun x => (hφp x).1)
  intro x
  by_cases hx : x ∈ S
  · simp [indicator_of_mem hx, hφ hx]
  · simp [indicator_of_notMem hx]

/-- Proposition 4.2's correlation equalities imply equality of Borel factorial measures. -/
theorem factorialMeasure_eq_inverseBessel_of_hardEdge (hW : FiniteWeylFormula)
    (hK : LaguerreHardEdgeLimit) {ν : ℝ} (hν : -1 < ν)
    {M : ProbabilityMeasure InfiniteHermitian} (hM : IsInverseWishart ν M)
    {R : InfiniteHermitian → Omega} (hR : Measurable R)
    (hrec : ∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (R A))
    {m : ProbabilityMeasure Omega} (hm : (M : Measure InfiniteHermitian).map R = (m : Measure Omega))
    (r : ℕ) :
    factorialMeasure r (m : Measure Omega) = inverseBesselCorrelationMeasure ν r := by
  let μ := factorialMeasure r (m : Measure Omega)
  let ρ := inverseBesselCorrelationMeasure ν r
  have hk := inverseLaguerreKernelLimit_of_hardEdge hK
  have hn (x : Fin r → Positive) : 0 ≤ kernelDet (inverseBesselKernel ν) x :=
    inverseBesselKernelDet_nonneg_of_limit hk ν hν x
  have hmeas : Measurable (kernelDet (n := r) (inverseBesselKernel ν)) := by
    have h := measurable_correlationTest (r := r) (φ := fun _ => 1)
      (measurable_inverseBesselKernel_of_limit hk ν hν) measurable_const
    have heq : correlationTest (inverseBesselKernel ν) (fun _ : Fin r → Positive => 1) =
        kernelDet (inverseBesselKernel ν) := by
      funext x
      exact one_mul _
    rwa [heq] at h
  have hTest {φ : (Fin r → Positive) → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
      (hφn : ∀ x, 0 ≤ φ x) :
      (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) = (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ) ∧
        (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ) < ⊤ := by
    obtain ⟨hI, hJ, hE⟩ := inverseBesselFactorialIdentity_of_hardEdge hW hK hν hM hR hrec hm hφ hs
    have he₁ := lintegral_factorialMeasure (m : Measure Omega) hφ.measurable hs hφn hI
    have he₂ : (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ) =
        ENNReal.ofReal (∫ x, correlationTest (inverseBesselKernel ν) φ x
          ∂(Measure.pi fun _ : Fin r => positiveLebesgue)) := by
      unfold ρ inverseBesselCorrelationMeasure
      rw [lintegral_withDensity_eq_lintegral_mul _ hmeas.ennreal_ofReal hφ.measurable.ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal hJ (Eventually.of_forall fun x => mul_nonneg (hφn x) (hn x))]
      apply lintegral_congr
      intro x
      change ENNReal.ofReal (kernelDet (inverseBesselKernel ν) x) * ENNReal.ofReal (φ x) =
        ENNReal.ofReal (φ x * kernelDet (inverseBesselKernel ν) x)
      rw [ENNReal.ofReal_mul (hφn x), mul_comm]
    exact ⟨he₁.trans ((congrArg ENNReal.ofReal hE).trans he₂.symm),
      he₂.trans_lt ENNReal.ofReal_lt_top⟩
  have : LocallyCompactSpace Positive := isOpen_Ioi.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts ρ :=
    finiteOnCompacts_of_lintegral_test ρ fun hφ hs hφn => (hTest hφ hs hφn).2
  have : IsFiniteMeasureOnCompacts μ :=
    finiteOnCompacts_of_lintegral_test μ fun hφ hs hφn =>
      (hTest hφ hs hφn).1.trans_lt (hTest hφ hs hφn).2
  change μ = ρ
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  have hφ : Continuous (fun x => (f x : ℝ)) := NNReal.continuous_coe.comp f.continuous
  have hn' (x) : 0 ≤ (f x : ℝ) := NNReal.coe_nonneg _
  have hs : HasCompactSupport (fun x => (f x : ℝ)) := by
    have heq : Function.support (fun x => (f x : ℝ)) = Function.support f := by
      ext x
      simp [Function.support]
    simpa only [HasCompactSupport, tsupport, heq] using f.hasCompactSupport
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn') hφ.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn') hφ.measurable.aestronglyMeasurable,
    (hTest hφ hs hn').1]

private def pairDiagonal : Set (Fin 2 → Positive) := {x | x 0 = x 1}

private theorem measurableSet_pairDiagonal : MeasurableSet pairDiagonal :=
  measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)

private theorem pairDiagonal_null : (Measure.pi fun _ : Fin 2 => positiveLebesgue) pairDiagonal = 0 := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Positive)
  let D : Set (Positive × Positive) := {x | x.1 = x.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have he : MeasurePreserving e (Measure.pi fun _ : Fin 2 => positiveLebesgue)
      (positiveLebesgue.prod positiveLebesgue) := measurePreserving_piFinTwo _
  change (Measure.pi fun _ : Fin 2 => positiveLebesgue) (e ⁻¹' D) = 0
  rw [← Measure.map_apply e.measurable hD, he.map_eq, Measure.prod_apply hD]
  have hz (x : Positive) : positiveLebesgue (Prod.mk x ⁻¹' D) = 0 := by
    have hs : Prod.mk x ⁻¹' D = {x} := by
      ext y
      exact eq_comm
    rw [hs]
    unfold positiveLebesgue
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply, image_singleton]
    simp
  simp only [hz, lintegral_zero]

private theorem positive_collision_null {μ : Measure Omega}
    (hμ : factorialMeasure 2 μ pairDiagonal = 0) {i j : ℕ} (hij : i ≠ j) :
    μ {ω | 0 < alphaPlus ω i ∧ 0 < alphaPlus ω j ∧ alphaPlus ω i = alphaPlus ω j} = 0 := by
  let e : Fin 2 ↪ ℕ := ⟨Fin.cases i (fun _ => j), by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij hab).elim
    · exact (hij hab.symm).elim
    · rfl⟩
  have he₀ : e 0 = i := rfl
  have he₁ : e 1 = j := rfl
  have hl : labelMeasure μ e pairDiagonal ≤ factorialMeasure 2 μ pairDiagonal := by
    unfold factorialMeasure
    rw [Measure.sum_apply _ measurableSet_pairDiagonal]
    exact ENNReal.le_tsum (f := fun a => labelMeasure μ a pairDiagonal) e
  have hx : labelMeasure μ e pairDiagonal = 0 := le_antisymm (hμ ▸ hl) bot_le
  unfold labelMeasure at hx
  rw [Measure.map_apply (measurable_labelLocations e) measurableSet_pairDiagonal,
    (MeasurableEmbedding.subtype_coe (measurableSet_positiveLabels e)).comap_apply] at hx
  convert hx using 1
  congr 1
  ext ω
  constructor
  · rintro ⟨hi, hj, heq⟩
    have hw : ω ∈ positiveLabels e := by
      intro k
      fin_cases k
      · exact hi
      · exact hj
    refine ⟨⟨ω, hw⟩, Subtype.ext ?_, rfl⟩
    simpa only [labelLocations, he₀, he₁] using heq
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨by simpa only [he₀] using ω.property 0, by simpa only [he₁] using ω.property 1,
      by simpa only [labelLocations, he₀, he₁] using congrArg Subtype.val hω⟩

/-- The recovered positive coordinates form the simple inverse-Bessel determinantal process. -/
theorem hasDeterminantalPositiveSpectrum_of_hardEdge (hW : FiniteWeylFormula)
    (hK : LaguerreHardEdgeLimit) {ν : ℝ} (hν : -1 < ν)
    {M : ProbabilityMeasure InfiniteHermitian} (hM : IsInverseWishart ν M)
    {R : InfiniteHermitian → Omega} (hR : Measurable R)
    (hrec : ∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (R A))
    {m : ProbabilityMeasure Omega} (hm : (M : Measure InfiniteHermitian).map R = (m : Measure Omega)) :
    HasDeterminantalPositiveSpectrum m (inverseBesselKernel ν) := by
  refine ⟨?_, fun _ _ hφ hs => inverseBesselFactorialIdentity_of_hardEdge hW hK hν hM hR hrec hm hφ hs⟩
  have hD : factorialMeasure 2 (m : Measure Omega) pairDiagonal = 0 := by
    rw [factorialMeasure_eq_inverseBessel_of_hardEdge hW hK hν hM hR hrec hm]
    exact withDensity_absolutelyContinuous _ _ pairDiagonal_null
  have h : ∀ᵐ ω ∂(m : Measure Omega), ∀ i j : ℕ,
      i ≠ j → ¬(0 < alphaPlus ω i ∧ 0 < alphaPlus ω j ∧ alphaPlus ω i = alphaPlus ω j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    · exact (show ∀ᵐ ω ∂(m : Measure Omega),
        ¬(0 < alphaPlus ω i ∧ 0 < alphaPlus ω j ∧ alphaPlus ω i = alphaPlus ω j) from
          ae_iff.mpr (by simpa only [not_not] using positive_collision_null hD hij)).mono fun _ h _ => h
  filter_upwards [h] with ω hω i hi j hj heq
  exact Classical.byContradiction fun hij => hω i j hij ⟨hi, hj, heq⟩

end InverseWishart
