import ISDE.Dynamics
import ISDE.Finite.FiniteDoobDensity
import ISDE.Finite.KarlinMcGregor
import ISDE.Finite.ScalarDensityComposition
import ISDE.Finite.ScalarVandermondeNormalization
import ISDE.Finite.VandermondeTransform
import Mathlib.Probability.Kernel.WithDensity

/-! The finite-dimensional Doob semigroup in (78) on the strict positive
chamber. Scalar Chapman–Kolmogorov and Andréief give the determinant
composition. The intermediate Vandermonde factors cancel. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation
open InterlacingDiffusions (determinantKernel)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private abbrev StrictChamber (N : ℕ) := ↥(strictPositiveFiniteChamber N)

private theorem strictChamberEmbedding (N : ℕ) :
    MeasurableEmbedding (Subtype.val : StrictChamber N → Fin N → ℝ) :=
  MeasurableEmbedding.subtype_coe (isOpen_strictPositiveFiniteChamber N).measurableSet

/-- Lebesgue measure on the open strict chamber. -/
noncomputable def strictDoobLebesgue (N : ℕ) : Measure (StrictChamber N) :=
  Measure.comap Subtype.val volume

/-- The ambient positive chamber measure ignores wall and tie faces. -/
theorem map_strictDoobLebesgue (N : ℕ) :
    (strictDoobLebesgue N).map Subtype.val = positiveChamberLebesgue N := by
  rw [strictDoobLebesgue, (strictChamberEmbedding N).map_comap,
    Subtype.range_coe, positiveChamberLebesgue_eq_strictPositive]

instance (N : ℕ) : SigmaFinite (strictDoobLebesgue N) :=
  SigmaFinite.of_map _ (strictChamberEmbedding N).measurable.aemeasurable
    (by rw [map_strictDoobLebesgue]; unfold positiveChamberLebesgue; infer_instance)

private theorem measurable_strictDoobWeight (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    Measurable (fun p : StrictChamber N × StrictChamber N =>
      ENNReal.ofReal (finiteDoobDensity D η N t ht p.1.val p.2.val)) :=
  ((measurable_finiteDoobDensity D η N t ht).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))).ennreal_ofReal

private theorem finiteDoobDensity_nonneg_on_strictChamber (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {N : ℕ} (t : ℝ≥0) (ht : 0 < t) (x y : StrictChamber N) :
    0 ≤ finiteDoobDensity D η N t ht x.val y.val := by
  unfold finiteDoobDensity
  exact mul_nonneg
    (mul_nonneg (Real.exp_nonneg _) (div_nonneg (descendingVandermonde_pos y.property.1).le
      (descendingVandermonde_pos x.property.1).le))
    (scalarRankTransitionDeterminant_nonneg D η t ht x.val y.val x.property y.property)

/-- Positive-time Doob kernel from the killed determinant in (78). -/
noncomputable def strictDoobPositiveKernel (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    Kernel (StrictChamber N) (StrictChamber N) :=
  (Kernel.const (StrictChamber N) (strictDoobLebesgue N)).withDensity
    (fun x y => ENNReal.ofReal (finiteDoobDensity D η N t ht x.val y.val))

theorem strictDoobPositiveKernel_apply (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {N : ℕ} (t : ℝ≥0) (ht : 0 < t) (x : StrictChamber N) :
    strictDoobPositiveKernel D η N t ht x = (strictDoobLebesgue N).withDensity
      (fun y => ENNReal.ofReal (finiteDoobDensity D η N t ht x.val y.val)) := by
  rw [strictDoobPositiveKernel, Kernel.withDensity_apply _ (measurable_strictDoobWeight D η N t ht),
    Kernel.const_apply]

/-- The strict-chamber kernel has exactly the ambient Lebesgue density (78). -/
theorem map_strictDoobPositiveKernel (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {N : ℕ} (t : ℝ≥0) (ht : 0 < t) (x : StrictChamber N) :
    (strictDoobPositiveKernel D η N t ht x).map Subtype.val =
      (positiveChamberLebesgue N).withDensity
        (fun y => ENNReal.ofReal (finiteDoobDensity D η N t ht x.val y)) := by
  let f := fun y => ENNReal.ofReal (finiteDoobDensity D η N t ht x.val y)
  have hf : Measurable f :=
    ((measurable_finiteDoobDensity D η N t ht).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have he := strictChamberEmbedding N
  ext A hA
  rw [Measure.map_apply he.measurable hA, strictDoobPositiveKernel_apply,
    withDensity_apply _ (he.measurable hA), withDensity_apply _ hA,
    ← map_strictDoobLebesgue, Measure.restrict_map he.measurable hA]
  exact (lintegral_map hf he.measurable).symm

private theorem integrable_finiteDoobDensity (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {N : ℕ} (t : ℝ≥0) (ht : 0 < t) (x : StrictChamber N) :
    Integrable (finiteDoobDensity D η N t ht x.val) (positiveChamberLebesgue N) := by
  have hi := (scalarAffineVandermondeNormalization D η N t ht x.val
    (fun i => (x.property.2 i).le)).1
  refine (hi.const_mul (Real.exp (-vandermondeEigenvalue η N * (t : ℝ)) /
    descendingVandermonde x.val)).congr (.of_forall fun y => ?_)
  unfold finiteDoobDensity scalarRankTransitionDensity
  simp only [div_eq_mul_inv]
  ring

instance (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    IsMarkovKernel (strictDoobPositiveKernel D η N t ht) := by
  constructor
  intro x
  have hnonneg : 0 ≤ᵐ[positiveChamberLebesgue N] finiteDoobDensity D η N t ht x.val := by
    rw [positiveChamberLebesgue_eq_strictPositive]
    filter_upwards [self_mem_ae_restrict (isOpen_strictPositiveFiniteChamber N).measurableSet]
      with y hy
    exact finiteDoobDensity_nonneg_on_strictChamber D η t ht x ⟨y, hy⟩
  have hmass : (∫ y, finiteDoobDensity D η N t ht x.val y ∂positiveChamberLebesgue N) = 1 :=
    integral_scalarAffineVandermondeTransform_eq_one D η N t ht x.val
      (fun i => (x.property.2 i).le) x.property.1
  have he := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ)
    (map_strictDoobPositiveKernel D η t ht x)
  rw [Measure.map_apply (strictChamberEmbedding N).measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_finiteDoobDensity D η t ht x) hnonneg,
    hmass, ENNReal.ofReal_one] at he
  exact ⟨he⟩

omit [IsProbabilityMeasure P] in
private theorem finiteDoobDensity_mul (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {N : ℕ} (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x y z : StrictChamber N) :
    finiteDoobDensity D η N s hs x.val y.val * finiteDoobDensity D η N t ht y.val z.val =
      (Real.exp (-vandermondeEigenvalue η N * ((s + t : ℝ≥0) : ℝ)) *
        (descendingVandermonde z.val / descendingVandermonde x.val)) *
      (determinantKernel (scalarRankTransitionDensity D η N s hs) x.val y.val *
        determinantKernel (scalarRankTransitionDensity D η N t ht) y.val z.val) := by
  unfold finiteDoobDensity
  rw [NNReal.coe_add, mul_add, Real.exp_add]
  field_simp [(descendingVandermonde_pos y.property.1).ne',
    (descendingVandermonde_pos x.property.1).ne']

private theorem finiteDoobDensity_comp (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {N : ℕ} (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x z : StrictChamber N) :
    Integrable (fun y : StrictChamber N =>
        finiteDoobDensity D η N s hs x.val y.val * finiteDoobDensity D η N t ht y.val z.val)
      (strictDoobLebesgue N) ∧
    (∫ y : StrictChamber N,
      finiteDoobDensity D η N s hs x.val y.val * finiteDoobDensity D η N t ht y.val z.val
        ∂strictDoobLebesgue N) = finiteDoobDensity D η N (s + t) (add_pos hs ht) x.val z.val := by
  let f (y : Fin N → ℝ) :=
    determinantKernel (scalarRankTransitionDensity D η N s hs) x.val y *
      determinantKernel (scalarRankTransitionDensity D η N t ht) y z.val
  let C := Real.exp (-vandermondeEigenvalue η N * ((s + t : ℝ≥0) : ℝ)) *
    (descendingVandermonde z.val / descendingVandermonde x.val)
  have hcomp : Integrable f (positiveChamberLebesgue N) ∧
      (∫ y, f y ∂positiveChamberLebesgue N) =
        determinantKernel (scalarRankTransitionDensity D η N (s + t) (add_pos hs ht)) x.val z.val :=
    scalarAffineDeterminant_comp D (1 - η / 2 - (N : ℝ)) s t hs ht x.val z.val
      (fun i => (x.property.2 i).le) z.property.2
  have hi : Integrable (fun y : StrictChamber N => f y.val) (strictDoobLebesgue N) := by
    rw [← map_strictDoobLebesgue] at hcomp
    exact (strictChamberEmbedding N).integrable_map_iff.mp hcomp.1
  have he (y : StrictChamber N) :
      finiteDoobDensity D η N s hs x.val y.val * finiteDoobDensity D η N t ht y.val z.val =
        C * f y.val := finiteDoobDensity_mul D η s t hs ht x y z
  simp_rw [he]
  refine ⟨hi.const_mul C, ?_⟩
  rw [integral_const_mul, ← (strictChamberEmbedding N).integral_map f,
    map_strictDoobLebesgue, hcomp.2]
  rfl

private theorem finiteDoobWeight_comp (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {N : ℕ} (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x z : StrictChamber N) :
    (∫⁻ y : StrictChamber N, ENNReal.ofReal (finiteDoobDensity D η N s hs x.val y.val) *
      ENNReal.ofReal (finiteDoobDensity D η N t ht y.val z.val) ∂strictDoobLebesgue N) =
      ENNReal.ofReal (finiteDoobDensity D η N (s + t) (add_pos hs ht) x.val z.val) := by
  have hcomp := finiteDoobDensity_comp D η s t hs ht x z
  simp_rw [← ENNReal.ofReal_mul (finiteDoobDensity_nonneg_on_strictChamber D η s hs x _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hcomp.1, hcomp.2]
  exact Filter.Eventually.of_forall fun y =>
    mul_nonneg (finiteDoobDensity_nonneg_on_strictChamber D η s hs x y)
      (finiteDoobDensity_nonneg_on_strictChamber D η t ht y z)

private theorem constKernel_withDensity_comp {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] {f g h : E → E → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hh : Measurable (Function.uncurry h))
    (hcomp : ∀ x z, (∫⁻ y, f x y * g y z ∂μ) = h x z) :
    (Kernel.const E μ).withDensity h =
      (Kernel.const E μ).withDensity g ∘ₖ (Kernel.const E μ).withDensity f := by
  apply Kernel.ext
  intro x
  apply Measure.ext
  intro A hA
  rw [Kernel.comp_apply' _ _ _ hA]
  calc
    (Kernel.const E μ).withDensity h x A = ∫⁻ z in A, h x z ∂μ := by
      rw [Kernel.withDensity_apply _ hh, Kernel.const_apply, withDensity_apply _ hA]
    _ = ∫⁻ z in A, ∫⁻ y, f x y * g y z ∂μ ∂μ :=
      lintegral_congr fun z => (hcomp x z).symm
    _ = ∫⁻ y, ∫⁻ z in A, f x y * g y z ∂μ ∂μ := by
      apply lintegral_lintegral_swap
      exact ((hf.comp (measurable_const.prodMk measurable_snd)).mul
        (hg.comp measurable_swap)).aemeasurable
    _ = ∫⁻ y, f x y * (∫⁻ z in A, g y z ∂μ) ∂μ :=
      lintegral_congr fun y => lintegral_const_mul _ (hg.comp measurable_prodMk_left)
    _ = ∫⁻ y, (∫⁻ z in A, g y z ∂μ) ∂(Kernel.const E μ).withDensity f x := by
      rw [Kernel.withDensity_apply _ hf, Kernel.const_apply]
      exact (lintegral_withDensity_eq_lintegral_mul μ (hf.comp measurable_prodMk_left)
        hg.lintegral_prod_right).symm
    _ = ∫⁻ y, (Kernel.const E μ).withDensity g y A ∂(Kernel.const E μ).withDensity f x := by
      apply lintegral_congr
      intro y
      rw [Kernel.withDensity_apply _ hg, Kernel.const_apply, withDensity_apply _ hA]

/-- Chapman–Kolmogorov for the strict chamber at two positive times. -/
theorem strictDoobPositiveKernel_comp (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    strictDoobPositiveKernel D η N (s + t) (add_pos hs ht) =
      strictDoobPositiveKernel D η N t ht ∘ₖ strictDoobPositiveKernel D η N s hs := by
  unfold strictDoobPositiveKernel
  exact constKernel_withDensity_comp (strictDoobLebesgue N)
    (measurable_strictDoobWeight D η N s hs) (measurable_strictDoobWeight D η N t ht)
    (measurable_strictDoobWeight D η N (s + t) (add_pos hs ht))
    (finiteDoobWeight_comp D η s t hs ht)

/-- At time zero the strict chamber uses the identity kernel. -/
noncomputable def strictDoobKernel (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) : Kernel (StrictChamber N) (StrictChamber N) :=
  if ht : 0 < t then strictDoobPositiveKernel D η N t ht else Kernel.id

omit [IsProbabilityMeasure P] in
@[simp] theorem strictDoobKernel_zero (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (N : ℕ) :
    strictDoobKernel D η N 0 = Kernel.id := by
  simp [strictDoobKernel]

omit [IsProbabilityMeasure P] in
theorem strictDoobKernel_of_pos (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    strictDoobKernel D η N t = strictDoobPositiveKernel D η N t ht := dite_eq_left ht

instance (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (N : ℕ) (t : ℝ≥0) :
    IsMarkovKernel (strictDoobKernel D η N t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [strictDoobKernel_zero]
    infer_instance
  · rw [strictDoobKernel_of_pos D η N t ht]
    infer_instance

/-- The actual Markov semigroup of (78) on the strict positive chamber. -/
noncomputable def strictDoobSemigroup (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) : ISDE.MarkovSemigroup (StrictChamber N) where
  kernel := strictDoobKernel D η N
  markov _ := inferInstance
  zero := strictDoobKernel_zero D η N
  add s t := by
    rcases eq_zero_or_pos s with rfl | hs
    · simp
    rcases eq_zero_or_pos t with rfl | ht
    · simp
    rw [strictDoobKernel_of_pos D η N (s+t) (add_pos hs ht),
      strictDoobKernel_of_pos D η N s hs, strictDoobKernel_of_pos D η N t ht]
    exact strictDoobPositiveKernel_comp D η N s t hs ht

/-- Positive times of the semigroup, pushed to ambient coordinates,
have the paper's density on descending nonnegative tuples. -/
theorem map_strictDoobSemigroup (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {N : ℕ} (t : ℝ≥0) (ht : 0 < t) (x : StrictChamber N) :
    ((strictDoobSemigroup D η N).kernel t x).map Subtype.val =
      (positiveChamberLebesgue N).withDensity
        (fun y => ENNReal.ofReal (finiteDoobDensity D η N t ht x.val y)) := by
  change (strictDoobKernel D η N t x).map Subtype.val = _
  rw [strictDoobKernel_of_pos D η N t ht]
  exact map_strictDoobPositiveKernel D η t ht x

end ISDE.Finite
