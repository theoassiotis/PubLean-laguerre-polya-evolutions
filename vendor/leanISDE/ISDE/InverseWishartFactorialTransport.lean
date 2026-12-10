import InverseWishart.FactorialMeasure
import InverseWishart.PositiveProduct
import InverseWishart.LaguerreHardEdge
import ISDE.InverseBesselDilation
import ISDE.InverseWishartNativeKernel
import Batteries.Tactic.OpenPrivate

/-! Transport the companion's positive factorial measures to the ordered
particle carrier used by this project. Tests are arbitrary nonnegative
measurable functions on real tuples, with no compact-support restriction. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE

open private labelMeasure labelLocations labelObs measurable_labelObs
  lintegral_labelMeasure positiveLabels from InverseWishart.FactorialMeasure

/-- The actual positive sequence of the companion state, on the closed
ordered nonnegative carrier. Zero entries remain present as labels. -/
def inverseWishartOrderedRow (ω : InverseWishart.Omega) : WPlus :=
  ⟨InverseWishart.alphaPlus ω, ω.property.1, ω.property.2.2.1⟩

theorem measurable_inverseWishartOrderedRow : Measurable inverseWishartOrderedRow := by
  apply Measurable.subtype_mk
  exact measurable_fst.comp (measurable_fst.comp measurable_subtype_coe)

/-- Ordered factorial tests can be evaluated against the companion's Borel
factorial measure at every measurable ENNReal test. Strict positivity of all
labels removes exactly the companion's zero-padding indicator. -/
theorem lintegral_inverseWishartFactorialMeasure_of_ae_positive
    (μ : Measure InverseWishart.Omega)
    (hp : ∀ᵐ ω ∂μ, ∀ i, 0 < InverseWishart.alphaPlus ω i)
    (k : ℕ) (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f (InverseWishart.positiveCoordinates y) ∂InverseWishart.factorialMeasure k μ) =
      ∫⁻ ω, ∑' e : Fin k ↪ ℕ, f (fun i => InverseWishart.alphaPlus ω (e i)) ∂μ := by
  have : Countable (Fin k ↪ ℕ) := Function.Embedding.coe_injective.countable
  let g : (Fin k → InverseWishart.Positive) → ℝ≥0∞ := f ∘ InverseWishart.positiveCoordinates
  have hg : Measurable g := hf.comp (InverseWishart.measurableEmbedding_positiveCoordinates k).measurable
  change (∫⁻ y, g y ∂InverseWishart.factorialMeasure k μ) = _
  rw [InverseWishart.factorialMeasure, lintegral_sum_measure]
  simp_rw [lintegral_labelMeasure μ _ hg]
  rw [← lintegral_tsum (fun e => (measurable_labelObs e hg).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [hp] with ω hω
  congr 1
  funext e
  have he : ω ∈ positiveLabels e := fun i => hω (e i)
  rw [labelObs, dite_eq_left he]
  rfl

/-- The ordered positive-row law associated with the companion boundary law. -/
noncomputable def inverseWishartParticleLaw (m : ProbabilityMeasure InverseWishart.Omega) :
    ProbabilityMeasure WPlus := m.map inverseWishartOrderedRow

private theorem measurableSet_strict_zeroRows :
    MeasurableSet {x : WPlus | IsStrict x ∧ Tendsto x.val atTop (𝓝 0)} := by
  have hm i : Measurable (fun x : WPlus => x.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have hs : MeasurableSet {x : WPlus | IsStrict x} := by
    rw [show {x : WPlus | IsStrict x} =
      (⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i < j), {x | x.val j < x.val i}) ∩
        ⋂ i : ℕ, {x | 0 < x.val i} by ext x; simp [IsStrict, StrictAnti]]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (hm j) (hm i)).inter
      (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hm i))
  exact hs.inter (measurableSet_tendsto_fun hm measurable_const)

/-- Strict simplicity and positive summable spectral labels give the exact
ordered carrier and the zero limit required by the inverse-Bessel specification. -/
theorem ae_inverseWishartParticleLaw_strict_zero
    (m : ProbabilityMeasure InverseWishart.Omega)
    (hplus : ∀ᵐ ω ∂m.toMeasure, ω ∈ InverseWishart.omegaPlusZero)
    (hsimple : ∀ᵐ ω ∂m.toMeasure,
      Set.InjOn (InverseWishart.alphaPlus ω) {i | 0 < InverseWishart.alphaPlus ω i}) :
    ∀ᵐ x ∂(inverseWishartParticleLaw m).toMeasure,
      IsStrict x ∧ Tendsto x.val atTop (𝓝 0) := by
  apply (ae_map_iff measurable_inverseWishartOrderedRow.aemeasurable
    measurableSet_strict_zeroRows).mpr
  filter_upwards [hplus,hsimple] with ω hp hs
  refine ⟨⟨?_,hp.2.1⟩, ?_⟩
  · intro i j hij
    apply lt_of_le_of_ne (ω.property.1 hij.le)
    intro heq
    exact hij.ne (hs (hp.2.1 j) (hp.2.1 i) heq).symm
  · exact hp.2.2.2.1.tendsto_atTop_zero

private theorem inverseBesselCorrelationAt_eight_positive (η : ℝ) (hη : -1 < η)
    {k : ℕ} (y : Fin k → ℝ) (hy : ∀ i, 0 < y i) :
    0 ≤ inverseBesselCorrelationAt 8 η y := by
  let x : Fin k → InverseWishart.Positive := fun i => ⟨y i,hy i⟩
  have h := InverseWishart.inverseBesselKernelDet_nonneg_of_limit
    (InverseWishart.inverseLaguerreKernelLimit_of_hardEdge InverseWishart.laguerreHardEdgeLimit)
    η hη x
  convert h using 1
  unfold inverseBesselCorrelationAt InverseWishart.kernelDet
  congr 1
  ext i j
  exact (nativeInverseBesselKernel_eq_scaleEight η hη (x i) (x j)).symm

/-- The companion's correlation measure evaluates arbitrary measurable
nonnegative real-tuple tests at exactly the native inverse-Bessel scale eight. -/
theorem lintegral_inverseWishartCorrelationMeasure (η : ℝ) (hη : -1 < η)
    (k : ℕ) (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f (InverseWishart.positiveCoordinates y)
      ∂InverseWishart.inverseBesselCorrelationMeasure η k) =
      ∫⁻ y, f y * ENNReal.ofReal (inverseBesselCorrelationAt 8 η y)
        ∂volume.restrict {y : Fin k → ℝ | ∀ i, 0 < y i} := by
  have hd : Measurable (fun x : Fin k → InverseWishart.Positive =>
      InverseWishart.kernelDet (InverseWishart.inverseBesselKernel η) x) := by
    have h := InverseWishart.measurable_correlationTest (r := k) (φ := fun _ => 1)
      (InverseWishart.measurable_inverseBesselKernel_of_limit
        (InverseWishart.inverseLaguerreKernelLimit_of_hardEdge InverseWishart.laguerreHardEdgeLimit)
        η hη) measurable_const
    have he : InverseWishart.correlationTest (InverseWishart.inverseBesselKernel η)
        (fun _ : (Fin k → InverseWishart.Positive) => 1) =
        InverseWishart.kernelDet (InverseWishart.inverseBesselKernel η) := by
      funext x
      exact one_mul _
    rwa [he] at h
  have hfg : Measurable (fun y : Fin k → InverseWishart.Positive =>
      f (InverseWishart.positiveCoordinates y)) :=
    hf.comp (InverseWishart.measurableEmbedding_positiveCoordinates k).measurable
  rw [InverseWishart.inverseBesselCorrelationMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal hfg]
  have hmap : (Measure.pi fun _ : Fin k => InverseWishart.positiveLebesgue).map
      InverseWishart.positiveCoordinates =
        volume.restrict {y : Fin k → ℝ | ∀ i, 0 < y i} :=
    InverseWishart.map_positiveCoordinates k
  rw [← hmap, (InverseWishart.measurableEmbedding_positiveCoordinates k).lintegral_map]
  apply lintegral_congr
  intro y
  have hdet : InverseWishart.kernelDet (InverseWishart.inverseBesselKernel η) y =
      inverseBesselCorrelationAt 8 η (InverseWishart.positiveCoordinates y) := by
    unfold InverseWishart.kernelDet inverseBesselCorrelationAt
    congr 1
    ext i j
    exact nativeInverseBesselKernel_eq_scaleEight η hη (y i) (y j)
  change ENNReal.ofReal (InverseWishart.kernelDet (InverseWishart.inverseBesselKernel η) y) *
    f (InverseWishart.positiveCoordinates y) = _
  rw [hdet, mul_comm]

/-- Equality of the companion's Borel factorial measures transports to the
complete inverse-Bessel specification on positive ordered rows. -/
theorem isInverseBesselAt_eight_inverseWishartParticleLaw
    (η : ℝ) (hη : -1 < η) (m : ProbabilityMeasure InverseWishart.Omega)
    (hplus : ∀ᵐ ω ∂m.toMeasure, ω ∈ InverseWishart.omegaPlusZero)
    (hsimple : ∀ᵐ ω ∂m.toMeasure,
      Set.InjOn (InverseWishart.alphaPlus ω) {i | 0 < InverseWishart.alphaPlus ω i})
    (hfactorial : ∀ k, InverseWishart.factorialMeasure k m.toMeasure =
      InverseWishart.inverseBesselCorrelationMeasure η k) :
    IsInverseBesselAt 8 η (inverseWishartParticleLaw m) := by
  refine ⟨ae_inverseWishartParticleLaw_strict_zero m hplus hsimple, ?_⟩
  intro n
  have horthant : MeasurableSet {y : Fin (n+1) → ℝ | ∀ i, 0 < y i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  constructor
  · filter_upwards [ae_restrict_mem horthant] with y hy
    exact inverseBesselCorrelationAt_eight_positive η hη y hy
  · intro f hf
    have : Countable (Fin (n+1) ↪ ℕ) := Function.Embedding.coe_injective.countable
    have hp : ∀ᵐ ω ∂m.toMeasure, ∀ i, 0 < InverseWishart.alphaPlus ω i :=
      hplus.mono fun _ h => h.2.1
    have ht := lintegral_inverseWishartFactorialMeasure_of_ae_positive m.toMeasure hp (n+1) f hf
    rw [hfactorial, lintegral_inverseWishartCorrelationMeasure η hη (n+1) f hf] at ht
    rw [ht]
    change (∫⁻ x, ∑' e : Fin (n+1) ↪ ℕ, f (fun i => x.val (e i))
      ∂m.toMeasure.map inverseWishartOrderedRow) = _
    rw [lintegral_map]
    · rfl
    · apply Measurable.tsum
      intro e
      exact hf.comp (measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply (e i)).comp measurable_subtype_coe)
    · exact measurable_inverseWishartOrderedRow

end ISDE
