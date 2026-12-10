import ISDE.Finite.FiniteDoobDensity
import ISDE.Finite.VandermondeTransform
import ISDE.Intertwiners.AdjacentDensity
import ISDE.Intertwiners.OrbitalContinuity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! From the actual determinant identity (101) to the finite kernel
intertwining (100), under the transition density formula (78). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open ISDE.Approximation
open OrbitalBeta.Draft OrbitalBeta.Foundations
open LaguerreGeneral.Internal
open InterlacingDiffusions (determinantKernel)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The exact ambient version of the finite transition density (78), on
strictly positive and strictly descending starts. -/
def HasFiniteDoobDensity (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) (K : Kernel (WFin N) (WFin N)) : Prop :=
  ∀ x : WFin N, StrictAnti x.val → (∀ i, 0 < x.val i) →
    (K x).map Subtype.val = (positiveChamberLebesgue N).withDensity
      (fun y => ENNReal.ofReal (finiteDoobDensity D η N t ht x.val y)) ∧
    ∀ᵐ y ∂positiveChamberLebesgue N, 0 ≤ finiteDoobDensity D η N t ht x.val y

private theorem isClosed_positiveFiniteRows (N : ℕ) :
    IsClosed {x : Fin N → ℝ | Antitone x ∧ ∀ i, 0 ≤ x i} := by
  unfold Antitone
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply j) (continuous_apply i)).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))

private theorem measurableEmbedding_positiveFiniteRow_val (N : ℕ) :
    MeasurableEmbedding (Subtype.val : WFin N → Fin N → ℝ) :=
  MeasurableEmbedding.subtype_coe (isClosed_positiveFiniteRows N).measurableSet

private theorem ae_positiveChamberLebesgue_strict (N : ℕ) :
    ∀ᵐ y ∂positiveChamberLebesgue N, StrictAnti y ∧ ∀ i, 0 < y i := by
  have hI : ∀ᵐ y : Fin N → ℝ ∂volume, Function.Injective y := by
    rw [volume_pi]
    exact InterlacingDiffusions.ae_injective_tuple volume N
  have hy : ∀ᵐ y ∂positiveChamberLebesgue N, Antitone y ∧ ∀ i, 0 ≤ y i :=
    ae_restrict_mem (isClosed_positiveFiniteRows N).measurableSet
  filter_upwards [ae_restrict_of_ae hI, hy,
    ae_positiveChamberLebesgue_avoids (n := N) (fun _ : Fin 1 => (0 : ℝ))]
    with y hI hy hne
  exact ⟨hy.1.strictAnti_of_injective hI, fun i => lt_of_le_of_ne (hy.2 i) (hne.2 i 0).symm⟩

private theorem ae_strict_of_positiveChamberDensity {A : Type*} [MeasurableSpace A] {N : ℕ}
    (μ : Measure A) {v : A → Fin N → ℝ} (hv : MeasurableEmbedding v)
    (p : (Fin N → ℝ) → ℝ≥0∞) (hμ : μ.map v = (positiveChamberLebesgue N).withDensity p) :
    ∀ᵐ x ∂μ, StrictAnti (v x) ∧ ∀ i, 0 < v x i := by
  rw [← hv.ae_map_iff (p := fun x => StrictAnti x ∧ ∀ i, 0 < x i), hμ]
  exact (ae_positiveChamberLebesgue_strict N).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private noncomputable def adjacentInterlacingStep {N : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin N → ℝ) : ℝ :=
  if (∀ i : Fin N, x i.succ ≤ y i ∧ y i ≤ x i.castSucc) then 1 else 0

private theorem measurable_adjacentInterlacingStep (N : ℕ) :
    Measurable (fun p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) => adjacentInterlacingStep p.1 p.2) := by
  apply Measurable.ite _ measurable_const measurable_const
  simp only [ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le ((measurable_pi_apply i.succ).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).inter
    (measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i.castSucc).comp measurable_fst))

private noncomputable def finiteAdjacentDensity {N : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin N → ℝ) : ℝ :=
  ((N.factorial : ℝ) * descendingVandermonde y / descendingVandermonde x) * adjacentInterlacingStep x y

private theorem measurable_finiteAdjacentDensity (N : ℕ) :
    Measurable (fun p : (Fin (N + 1) → ℝ) × (Fin N → ℝ) => finiteAdjacentDensity p.1 p.2) :=
  (((contDiff_descendingVandermonde.continuous.measurable.comp measurable_snd).const_mul
    (N.factorial : ℝ)).div (contDiff_descendingVandermonde.continuous.measurable.comp measurable_fst)).mul
    (measurable_adjacentInterlacingStep N)

private theorem decreasingInterlacingRegion_subset_positive {n : ℕ} (x : WFin (n + 2)) :
    decreasingInterlacingRegion (orbitalRow x) ⊆ {y | Antitone y ∧ ∀ i, 0 ≤ y i} := by
  intro y hy
  change ∀ i : Fin (n + 1), x.val i.succ ≤ y i ∧ y i ≤ x.val i.castSucc at hy
  refine ⟨?_, fun i => (x.property.2 i.succ).trans (hy i).1⟩
  intro i j hij
  obtain rfl | hij := hij.eq_or_lt
  · exact le_rfl
  have hi : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
  exact (hy j).2.trans ((x.property.1 hi).trans (hy i).1)

private theorem restrict_positiveChamberLebesgue_decreasingInterlacingRegion {n : ℕ} (x : WFin (n + 2)) :
    (positiveChamberLebesgue (n + 1)).restrict (decreasingInterlacingRegion (orbitalRow x)) =
      volume.restrict (decreasingInterlacingRegion (orbitalRow x)) := by
  rw [positiveChamberLebesgue, Measure.restrict_restrict (measurableSet_decreasingInterlacingRegion _),
    inter_eq_left.mpr (decreasingInterlacingRegion_subset_positive x)]

private theorem map_positiveDALink_eq_withDensity (n : ℕ) (x : WFin (n + 2)) (hx : StrictAnti x.val) :
    (positiveDALink n x).map Subtype.val = (positiveChamberLebesgue (n + 1)).withDensity
      (fun y => ENNReal.ofReal (finiteAdjacentDensity x.val y)) := by
  let J := decreasingInterlacingRegion (orbitalRow x)
  have he : (fun y => ENNReal.ofReal (finiteAdjacentDensity x.val y)) =
      J.indicator (fun y => ENNReal.ofReal (((n + 1).factorial : ℝ) *
        descendingVandermonde y / descendingVandermonde x.val)) := by
    funext y
    by_cases hy : y ∈ J
    · have hy' : ∀ i : Fin (n + 1), x.val i.succ ≤ y i ∧ y i ≤ x.val i.castSucc := hy
      simp only [finiteAdjacentDensity, adjacentInterlacingStep, ite_eq_left hy', mul_one, indicator_of_mem hy]
    · have hy' : ¬∀ i : Fin (n + 1), x.val i.succ ≤ y i ∧ y i ≤ x.val i.castSucc := hy
      simp only [finiteAdjacentDensity, adjacentInterlacingStep, ite_eq_right hy', mul_zero,
        ENNReal.ofReal_zero, indicator_of_notMem hy]
  rw [positiveDALink_adjacent_density n x hx, he, withDensity_indicator (measurableSet_decreasingInterlacingRegion _),
    restrict_positiveChamberLebesgue_decreasingInterlacingRegion x]

/-- The adjacent law from a strictly decreasing upper row is supported on
strictly decreasing, strictly positive lower rows. -/
theorem ae_positiveDALink_strict (n : ℕ) (x : WFin (n + 2)) (hx : StrictAnti x.val) :
    ∀ᵐ y ∂positiveDALink n x, StrictAnti y.val ∧ ∀ i, 0 < y.val i :=
  ae_strict_of_positiveChamberDensity _ (measurableEmbedding_positiveFiniteRow_val (n + 1))
    _ (map_positiveDALink_eq_withDensity n x hx)

private theorem map_bind_eq_withDensity_integral {A B E F : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace F] (μ : Measure A) (K : Kernel A B)
    {v : A → E} {w : B → F} (hv : Measurable v) (hw : Measurable w)
    (ν : Measure E) [SFinite ν] (ρ : Measure F) [SFinite ρ]
    (f : E → ℝ≥0∞) (g : E × F → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hμ : μ.map v = ν.withDensity f)
    (hK : ∀ᵐ a ∂μ, (K a).map w = ρ.withDensity (fun z => g (v a, z))) :
    (μ.bind K).map w = ρ.withDensity (fun z => ∫⁻ y, f y * g (y, z) ∂ν) := by
  ext S hS
  rw [Measure.map_apply hw hS, Measure.bind_apply (hw hS) (Kernel.aemeasurable _), withDensity_apply _ hS]
  let G (y : E) := ∫⁻ z in S, g (y, z) ∂ρ
  have hG : Measurable G := hg.lintegral_prod_right'
  calc
    _ = ∫⁻ a, G (v a) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hK] with a ha
      rw [← Measure.map_apply hw hS, ha, withDensity_apply _ hS]
    _ = ∫⁻ y, f y * G y ∂ν := by
      rw [← lintegral_map hG hv, hμ, lintegral_withDensity_eq_lintegral_mul _ hf hG]
      rfl
    _ = ∫⁻ y, ∫⁻ z in S, f y * g (y, z) ∂ρ ∂ν := by
      apply lintegral_congr
      intro y
      exact (lintegral_const_mul _ (hg.comp measurable_prodMk_left)).symm
    _ = _ := lintegral_lintegral_swap ((hf.comp measurable_fst).mul hg).aemeasurable

private noncomputable def upperIntertwiningIntegrand (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (t : ℝ≥0) (ht : 0 < t) {N : ℕ} (x y : Fin (N + 1) → ℝ) (z : Fin N → ℝ) : ℝ :=
  Real.exp (-vandermondeEigenvalue η (N + 1) * (t : ℝ)) *
    (determinantKernel (scalarRankTransitionDensity D η (N + 1) t ht) x y * adjacentInterlacingStep y z)

private noncomputable def lowerIntertwiningIntegrand (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (t : ℝ≥0) (ht : 0 < t) {N : ℕ} (x : Fin (N + 1) → ℝ) (y z : Fin N → ℝ) : ℝ :=
  Real.exp (-vandermondeEigenvalue η N * (t : ℝ)) *
    (adjacentInterlacingStep x y * determinantKernel (scalarRankTransitionDensity D η N t ht) y z)

private theorem integrable_upperIntertwiningIntegrand (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (t : ℝ≥0) (ht : 0 < t) {N : ℕ} (x : Fin (N + 1) → ℝ) (z : Fin N → ℝ) :
    Integrable (fun y => upperIntertwiningIntegrand D η t ht x y z)
      (positiveChamberLebesgue (N + 1)) := by
  let p := scalarRankTransitionDensity D η (N + 1) t ht
  let J : Set (Fin (N + 1) → ℝ) := {y | ∀ i : Fin N, y i.succ ≤ z i ∧ z i ≤ y i.castSucc}
  have hJ : MeasurableSet J := by
    dsimp only [J]
    simp only [ofPred_forall, ofPred_and]
    exact MeasurableSet.iInter fun i => (measurableSet_le (measurable_pi_apply i.succ) measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply i.castSucc))
  have hp : Integrable (determinantKernel p x) := by
    have he (y : Fin (N + 1) → ℝ) : determinantKernel p x y = (Matrix.of fun i j => p (x j) (y i)).det := by
      rw [determinantKernel, ← Matrix.det_transpose]
      rfl
    rw [show determinantKernel p x = _ from funext he, volume_pi]
    exact InterlacingDiffusions.integrable_det_rows_pi _ _ fun _ j =>
      integrable_scalarRankTransitionDensity D η (N + 1) t ht (x j)
  have he (y : Fin (N + 1) → ℝ) : upperIntertwiningIntegrand D η t ht x y z =
      Real.exp (-vandermondeEigenvalue η (N + 1) * (t : ℝ)) * J.indicator (determinantKernel p x) y := by
    by_cases hy : y ∈ J
    · have hy' : ∀ i : Fin N, y i.succ ≤ z i ∧ z i ≤ y i.castSucc := hy
      simp only [upperIntertwiningIntegrand, adjacentInterlacingStep, ite_eq_left hy', indicator_of_mem hy, mul_one, p]
    · have hy' : ¬∀ i : Fin N, y i.succ ≤ z i ∧ z i ≤ y i.castSucc := hy
      simp only [upperIntertwiningIntegrand, adjacentInterlacingStep, ite_eq_right hy', indicator_of_notMem hy, mul_zero]
  simp_rw [he]
  exact ((hp.indicator hJ).const_mul _).integrableOn

private theorem integrable_lowerIntertwiningIntegrand (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (t : ℝ≥0) (ht : 0 < t) {n : ℕ} (x : WFin (n + 2)) (z : Fin (n + 1) → ℝ)
    (hz : ∀ i, 0 < z i) : Integrable (fun y => lowerIntertwiningIntegrand D η t ht x.val y z)
      (positiveChamberLebesgue (n + 1)) := by
  let p := scalarRankTransitionDensity D η (n + 1) t ht
  let J := decreasingInterlacingRegion (orbitalRow x)
  have hJ : MeasurableSet J := measurableSet_decreasingInterlacingRegion _
  have hJbox : J = univ.pi (fun i : Fin (n + 1) => Icc (x.val i.succ) (x.val i.castSucc)) := by
    ext y
    change (∀ i : Fin (n + 1), x.val i.succ ≤ y i ∧ y i ≤ x.val i.castSucc) ↔ _
    simp only [mem_univ_pi, mem_Icc]
  have hp : IntegrableOn (fun y => determinantKernel p y z) J (positiveChamberLebesgue (n + 1)) := by
    rw [IntegrableOn, restrict_positiveChamberLebesgue_decreasingInterlacingRegion x]
    change Integrable _ (volume.restrict J)
    rw [hJbox, volume_pi, Measure.restrict_pi_pi]
    exact InterlacingDiffusions.integrable_det_rows_pi _ (fun _ j a => p a (z j)) fun i j =>
      (continuous_scalarRankTransitionDensity_start D η (n + 1) t ht (hz j)).continuousOn.integrableOn_compact
        isCompact_Icc
  have he (y : Fin (n + 1) → ℝ) : lowerIntertwiningIntegrand D η t ht x.val y z =
      Real.exp (-vandermondeEigenvalue η (n + 1) * (t : ℝ)) * J.indicator (fun a => determinantKernel p a z) y := by
    by_cases hy : y ∈ J
    · have hy' : ∀ i : Fin (n + 1), x.val i.succ ≤ y i ∧ y i ≤ x.val i.castSucc := hy
      simp only [lowerIntertwiningIntegrand, adjacentInterlacingStep, ite_eq_left hy', indicator_of_mem hy, one_mul, p]
    · have hy' : ¬∀ i : Fin (n + 1), x.val i.succ ≤ y i ∧ y i ≤ x.val i.castSucc := hy
      simp only [lowerIntertwiningIntegrand, adjacentInterlacingStep, ite_eq_right hy', indicator_of_notMem hy, zero_mul, mul_zero]
  simp_rw [he]
  exact (IntegrableOn.integrable_indicator hp hJ).const_mul _

private theorem adjacentInterlacingStep_nonneg {N : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin N → ℝ) :
    0 ≤ adjacentInterlacingStep x y := by unfold adjacentInterlacingStep; split_ifs <;> norm_num

private theorem finiteAdjacentDensity_nonneg {N : ℕ} (x : Fin (N + 1) → ℝ) (y : Fin N → ℝ)
    (hx : StrictAnti x) (hy : StrictAnti y) : 0 ≤ finiteAdjacentDensity x y :=
  mul_nonneg (div_nonneg (mul_nonneg (by positivity) (descendingVandermonde_pos hy).le)
    (descendingVandermonde_pos hx).le) (adjacentInterlacingStep_nonneg x y)

omit [IsProbabilityMeasure P] in
private theorem determinant_nonneg_of_doobDensity_nonneg (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (t : ℝ≥0) (ht : 0 < t) {N : ℕ} {x y : Fin N → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (h : 0 ≤ finiteDoobDensity D η N t ht x y) :
    0 ≤ determinantKernel (scalarRankTransitionDensity D η N t ht) x y :=
  nonneg_of_mul_nonneg_right h (mul_pos (Real.exp_pos _)
    (div_pos (descendingVandermonde_pos hy) (descendingVandermonde_pos hx)))

private noncomputable def intertwiningVandermondePrefactor {N : ℕ} (x : Fin (N + 1) → ℝ) (z : Fin N → ℝ) : ℝ :=
  (N.factorial : ℝ) * descendingVandermonde z / descendingVandermonde x

private theorem intertwiningVandermondePrefactor_nonneg {N : ℕ} {x : Fin (N + 1) → ℝ} {z : Fin N → ℝ}
    (hx : StrictAnti x) (hz : StrictAnti z) : 0 ≤ intertwiningVandermondePrefactor x z :=
  div_nonneg (mul_nonneg (by positivity) (descendingVandermonde_pos hz).le) (descendingVandermonde_pos hx).le

omit [IsProbabilityMeasure P] in
private theorem upperVandermonde_cancellation (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (t : ℝ≥0) (ht : 0 < t) {N : ℕ} {x y : Fin (N + 1) → ℝ} {z : Fin N → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hz : StrictAnti z) :
    ENNReal.ofReal (finiteDoobDensity D η (N + 1) t ht x y) * ENNReal.ofReal (finiteAdjacentDensity y z) =
      ENNReal.ofReal (intertwiningVandermondePrefactor x z) *
        ENNReal.ofReal (upperIntertwiningIntegrand D η t ht x y z) := by
  rw [← ENNReal.ofReal_mul' (finiteAdjacentDensity_nonneg y z hy hz),
    ← ENNReal.ofReal_mul (intertwiningVandermondePrefactor_nonneg hx hz)]
  congr 1
  unfold finiteDoobDensity finiteAdjacentDensity intertwiningVandermondePrefactor upperIntertwiningIntegrand
  field_simp [(descendingVandermonde_pos hx).ne', (descendingVandermonde_pos hy).ne']

omit [IsProbabilityMeasure P] in
private theorem lowerVandermonde_cancellation (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (t : ℝ≥0) (ht : 0 < t) {N : ℕ} {x : Fin (N + 1) → ℝ} {y z : Fin N → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hz : StrictAnti z) :
    ENNReal.ofReal (finiteAdjacentDensity x y) * ENNReal.ofReal (finiteDoobDensity D η N t ht y z) =
      ENNReal.ofReal (intertwiningVandermondePrefactor x z) *
        ENNReal.ofReal (lowerIntertwiningIntegrand D η t ht x y z) := by
  rw [← ENNReal.ofReal_mul (finiteAdjacentDensity_nonneg x y hx hy),
    ← ENNReal.ofReal_mul (intertwiningVandermondePrefactor_nonneg hx hz)]
  congr 1
  unfold finiteDoobDensity finiteAdjacentDensity intertwiningVandermondePrefactor lowerIntertwiningIntegrand
  field_simp [(descendingVandermonde_pos hx).ne', (descendingVandermonde_pos hy).ne']

set_option maxHeartbeats 600000 in
/-- Equation (100) at measurable chamber inclusions. This applies both to
the full chamber and to the open chamber supporting the positive-time laws.
The input laws are the upper transition from `x` and the adjacent link at `x`. -/
theorem bind_adjacent_eq_of_ambientFiniteDoobDensities
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (n : ℕ) (t : ℝ≥0) (ht : 0 < t)
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (iU : A → WFin (n + 2)) (iL : B → WFin (n + 1))
    (hiU : MeasurableEmbedding iU) (hiL : MeasurableEmbedding iL)
    (μ : Measure A) (ξ : Measure B) (K : Kernel A B) (Lkernel : Kernel B B)
    (x : WFin (n + 2)) (hx : StrictAnti x.val)
    (hUPush : μ.map (Subtype.val ∘ iU) = (positiveChamberLebesgue (n + 2)).withDensity
      (fun y => ENNReal.ofReal (finiteDoobDensity D η (n + 2) t ht x.val y)))
    (hUSign : ∀ᵐ y ∂positiveChamberLebesgue (n + 2), 0 ≤ finiteDoobDensity D η (n + 2) t ht x.val y)
    (hLPush : ξ.map iL = positiveDALink n x)
    (hK : ∀ y, (K y).map iL = positiveDALink n (iU y))
    (hL : ∀ y, StrictAnti (iL y).val → (∀ i, 0 < (iL y).val i) →
      (Lkernel y).map (Subtype.val ∘ iL) = (positiveChamberLebesgue (n + 1)).withDensity
        (fun z => ENNReal.ofReal (finiteDoobDensity D η (n + 1) t ht (iL y).val z)))
    (hNonnegLower : ∀ y : WFin (n + 1), StrictAnti y.val → (∀ i, 0 < y.val i) →
      ∀ᵐ z ∂positiveChamberLebesgue (n + 1), 0 ≤ finiteDoobDensity D η (n + 1) t ht y.val z) :
    μ.bind K = ξ.bind Lkernel := by
  let ν := positiveChamberLebesgue (n + 1)
  let ρ := positiveChamberLebesgue (n + 2)
  letI : SFinite ν := by unfold ν positiveChamberLebesgue; infer_instance
  letI : SFinite ρ := by unfold ρ positiveChamberLebesgue; infer_instance
  let e : B → Fin (n + 1) → ℝ := Subtype.val ∘ iL
  let v : A → Fin (n + 2) → ℝ := Subtype.val ∘ iU
  have hsub := measurableEmbedding_positiveFiniteRow_val (n + 1)
  have he : MeasurableEmbedding e := hsub.comp hiL
  have hv : MeasurableEmbedding v := (measurableEmbedding_positiveFiniteRow_val (n + 2)).comp hiU
  let pU (y : Fin (n + 2) → ℝ) := ENNReal.ofReal (finiteDoobDensity D η (n + 2) t ht x.val y)
  let pL (p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    ENNReal.ofReal (finiteDoobDensity D η (n + 1) t ht p.1 p.2)
  let qU (p : (Fin (n + 2) → ℝ) × (Fin (n + 1) → ℝ)) :=
    ENNReal.ofReal (finiteAdjacentDensity p.1 p.2)
  let qL (y : Fin (n + 1) → ℝ) := ENNReal.ofReal (finiteAdjacentDensity x.val y)
  have hm_pU : Measurable pU := by
    have hprod : Measurable (fun y : Fin (n + 2) → ℝ => (x.val, y)) := measurable_prodMk_left
    have h := (measurable_finiteDoobDensity D η (n + 2) t ht).comp hprod
    exact h.ennreal_ofReal
  have hm_pL : Measurable pL := by
    have h := (measurable_finiteDoobDensity D η (n + 1) t ht).ennreal_ofReal
    exact h
  have hm_qU : Measurable qU := (measurable_finiteAdjacentDensity (n + 1)).ennreal_ofReal
  have hm_qL : Measurable qL := by
    have hprod : Measurable (fun y : Fin (n + 1) → ℝ => (x.val, y)) := measurable_prodMk_left
    have h := hm_qU.comp hprod
    exact h
  have hUPush' : μ.map v = ρ.withDensity pU := hUPush
  have hLPush' : ξ.map e = ν.withDensity qL := by
    rw [show e = Subtype.val ∘ iL from rfl, ← Measure.map_map hsub.measurable hiL.measurable, hLPush]
    exact map_positiveDALink_eq_withDensity n x hx
  have hLink : ∀ᵐ y ∂μ, (K y).map e = ν.withDensity (fun z => qU (v y, z)) := by
    filter_upwards [ae_strict_of_positiveChamberDensity μ hv pU hUPush'] with y hy
    rw [show e = Subtype.val ∘ iL from rfl, ← Measure.map_map hsub.measurable hiL.measurable, hK]
    exact map_positiveDALink_eq_withDensity n (iU y) hy.1
  have hLow : ∀ᵐ y ∂ξ, (Lkernel y).map e = ν.withDensity (fun z => pL (e y, z)) :=
    (ae_strict_of_positiveChamberDensity ξ he qL hLPush').mono fun y hy => hL y hy.1 hy.2
  have hSign : ∀ᵐ z ∂ν, ∀ᵐ y ∂ν, 0 ≤ finiteDoobDensity D η (n + 1) t ht y z := by
    have hmeas : MeasurableSet {p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) |
        0 ≤ finiteDoobDensity D η (n + 1) t ht p.1 p.2} :=
      measurableSet_le measurable_const (measurable_finiteDoobDensity D η (n + 1) t ht)
    apply (Measure.ae_ae_comm (μ := ν) (ν := ν)
      (p := fun y z => 0 ≤ finiteDoobDensity D η (n + 1) t ht y z) hmeas).mp
    filter_upwards [ae_positiveChamberLebesgue_strict (n + 1)] with y hy
    let y' : WFin (n + 1) := ⟨y, hy.1.antitone, fun i => (hy.2 i).le⟩
    exact hNonnegLower y' hy.1 hy.2
  apply he.map_injective
  rw [map_bind_eq_withDensity_integral μ K hv.measurable he.measurable ρ ν pU qU hm_pU hm_qU hUPush' hLink,
    map_bind_eq_withDensity_integral ξ Lkernel he.measurable he.measurable ν ν qL pL hm_qL hm_pL hLPush' hLow]
  apply withDensity_congr_ae
  filter_upwards [ae_positiveChamberLebesgue_strict (n + 1), hSign] with z hz hzSign
  let c := ENNReal.ofReal (intertwiningVandermondePrefactor x.val z)
  let U (y : Fin (n + 2) → ℝ) := upperIntertwiningIntegrand D η t ht x.val y z
  let L (y : Fin (n + 1) → ℝ) := lowerIntertwiningIntegrand D η t ht x.val y z
  have hu : 0 ≤ᵐ[ρ] U := by
    filter_upwards [ae_positiveChamberLebesgue_strict (n + 2), hUSign] with y hy hsy
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (determinant_nonneg_of_doobDensity_nonneg D η t ht hx hy.1 hsy)
        (adjacentInterlacingStep_nonneg y z))
  have hl : 0 ≤ᵐ[ν] L := by
    filter_upwards [ae_positiveChamberLebesgue_strict (n + 1), hzSign] with y hy hsy
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (adjacentInterlacingStep_nonneg x.val y)
        (determinant_nonneg_of_doobDensity_nonneg D η t ht hy.1 hz.1 hsy))
  have hUL : (∫ y, U y ∂ρ) = ∫ y, L y ∂ν :=
    weighted_integral_scalarRank_interlacing_eq D η t ht x.val z x.property.1 hz.1.antitone x.property.2 hz.2
  calc
    (∫⁻ y, pU y * qU (y, z) ∂ρ) = ∫⁻ y, c * ENNReal.ofReal (U y) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [ae_positiveChamberLebesgue_strict (n + 2)] with y hy
      exact upperVandermonde_cancellation D η t ht hx hy.1 hz.1
    _ = c * ENNReal.ofReal (∫ y, U y ∂ρ) := by
      rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_upperIntertwiningIntegrand D η t ht x.val z) hu]
    _ = c * ENNReal.ofReal (∫ y, L y ∂ν) := by rw [hUL]
    _ = ∫⁻ y, c * ENNReal.ofReal (L y) ∂ν := by
      rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_lowerIntertwiningIntegrand D η t ht x z hz.2) hl]
    _ = ∫⁻ y, qL y * pL (y, z) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_positiveChamberLebesgue_strict (n + 1)] with y hy
      exact (lowerVandermonde_cancellation D η t ht hx hy.1 hz.1).symm

/-- The finite intertwining (100) at a strictly decreasing, strictly positive
upper start, from the finite transition densities (78). Equation (101)
identifies the two Lebesgue densities after Vandermonde cancellation. -/
theorem positiveDALink_intertwines_of_finiteDoobDensity
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (n : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (Plow : Kernel (WFin (n + 1)) (WFin (n + 1))) (Pup : Kernel (WFin (n + 2)) (WFin (n + 2)))
    (hlow : HasFiniteDoobDensity D η (n + 1) t ht Plow)
    (hup : HasFiniteDoobDensity D η (n + 2) t ht Pup)
    (x : WFin (n + 2)) (hx : StrictAnti x.val) (hx0 : ∀ i, 0 < x.val i) :
    (positiveDALink n ∘ₖ Pup) x = (Plow ∘ₖ positiveDALink n) x := by
  rw [Kernel.comp_apply, Kernel.comp_apply]
  obtain ⟨hUPush, hUSign⟩ := hup x hx hx0
  exact bind_adjacent_eq_of_ambientFiniteDoobDensities D η n t ht id id
    MeasurableEmbedding.id MeasurableEmbedding.id (Pup x) (positiveDALink n x) (positiveDALink n) Plow x hx
    hUPush hUSign Measure.map_id (fun _ => Measure.map_id)
    (fun y hy hy0 => (hlow y hy hy0).1) (fun y hy hy0 => (hlow y hy hy0).2)

private theorem continuous_probabilityMeasure_comp {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [OpensMeasurableSpace B] [OpensMeasurableSpace C]
    (K : Kernel A B) (L : Kernel B C) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Continuous (fun a => (K a).toProbabilityMeasure))
    (hL : Continuous (fun b => (L b).toProbabilityMeasure)) :
    Continuous (fun a => ((L ∘ₖ K) a).toProbabilityMeasure) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  let g (b : B) := ∫ c, f c ∂L b
  have hg : Continuous g := (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp hL) f
  have hg_bound (b : B) : ‖g b‖ ≤ ‖f‖ := by
    simpa [g, measureReal_def] using
      (norm_integral_le_of_norm_le_const (μ := L b) (Eventually.of_forall f.norm_coe_le_norm))
  let G : B →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * ‖f‖)
    (BoundedContinuousFunction.dist_le_two_norm' hg_bound)
  refine ((ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp hK) G).congr fun a => ?_
  exact (Kernel.integral_comp (f := f) (f.integrable ((L ∘ₖ K) a))).symm

private theorem dense_strict_positiveRows (N : ℕ) :
    Dense {x : WFin N | StrictAnti x.val ∧ ∀ i, 0 < x.val i} := by
  intro x
  let y (m : ℕ) (i : Fin N) := x.val i + ((m : ℝ) + 1)⁻¹ * ((N : ℝ) - (i.val : ℝ))
  have hε (m : ℕ) : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
  have hy (m : ℕ) : StrictAnti (y m) ∧ ∀ i, 0 < y m i := by
    refine ⟨?_, fun i => ?_⟩
    · intro i j hij
      have hi : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      exact add_lt_add_of_le_of_lt (x.property.1 hij.le) (mul_lt_mul_of_pos_left (sub_lt_sub_left hi _) (hε m))
    · have hi : (i.val : ℝ) < (N : ℝ) := by exact_mod_cast i.isLt
      exact add_pos_of_nonneg_of_pos (x.property.2 i) (mul_pos (hε m) (sub_pos.mpr hi))
  let row (m : ℕ) : WFin N := ⟨y m, (hy m).1.antitone, fun i => (hy m).2 i |>.le⟩
  have hεlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim : Tendsto row atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [row, y] using (hεlim.mul_const ((N : ℝ) - (i.val : ℝ))).const_add (x.val i)
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hy)

/-- The weakly continuous finite Markov kernels extend (100) from strictly
decreasing positive rows to the full closed chamber. -/
theorem positiveDALink_intertwines_of_finiteDoobDensity_of_continuous
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (n : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (Plow : Kernel (WFin (n + 1)) (WFin (n + 1))) (Pup : Kernel (WFin (n + 2)) (WFin (n + 2)))
    [IsMarkovKernel Plow] [IsMarkovKernel Pup]
    (hlow : HasFiniteDoobDensity D η (n + 1) t ht Plow)
    (hup : HasFiniteDoobDensity D η (n + 2) t ht Pup)
    (hlowc : Continuous (fun x => (Plow x).toProbabilityMeasure))
    (hupc : Continuous (fun x => (Pup x).toProbabilityMeasure)) :
    positiveDALink n ∘ₖ Pup = Plow ∘ₖ positiveDALink n := by
  let F (x : WFin (n + 2)) := ((positiveDALink n ∘ₖ Pup) x).toProbabilityMeasure
  let G (x : WFin (n + 2)) := ((Plow ∘ₖ positiveDALink n) x).toProbabilityMeasure
  have hF : Continuous F := continuous_probabilityMeasure_comp Pup (positiveDALink n)
    hupc (continuous_positiveDALink n)
  have hG : Continuous G := continuous_probabilityMeasure_comp (positiveDALink n) Plow
    (continuous_positiveDALink n) hlowc
  have heq : {x : WFin (n + 2) | StrictAnti x.val ∧ ∀ i, 0 < x.val i} ⊆ {x | F x = G x} := by
    intro x hx
    exact Subtype.ext (positiveDALink_intertwines_of_finiteDoobDensity D η n t ht Plow Pup
      hlow hup x hx.1 hx.2)
  apply Kernel.ext
  intro x
  have hx : F x = G x := closure_minimal heq (isClosed_eq hF hG) (dense_strict_positiveRows (n + 2) x)
  exact congrArg (fun μ : ProbabilityMeasure (WFin (n + 1)) => (μ : Measure (WFin (n + 1)))) hx

end ISDE.Finite
