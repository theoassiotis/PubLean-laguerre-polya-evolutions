import ISDE.HuaPickrellBesselFullRange
import ISDE.HuaPickrellBesselInfiniteTrace
import ISDE.HuaPickrellInfiniteRows
import ISDE.HuaPickrellOrderedLaw
import ISDE.Intertwiners.HuaPickrellCayleySmallSquare
import ISDE.Intertwiners.HuaPickrellComplexSmallSquare
import ISDE.Intertwiners.HuaPickrellCorrelationLimit
import ISDE.Intertwiners.HuaPickrellGolinskiiBound
import ISDE.Intertwiners.HuaPickrellSmallWindowVariance

/-! Identification of the static equilibrium of Theorems 5.1 and 5.3
with the corrected kernel and the exact enhanced lift in Definition 5.2. -/

open Filter MeasureTheory
open scoped Topology

namespace ISDE

open OrbitalBeta.Draft

/-- Borodin–Olshanski's compact kernel limit, in the normalization of
the corrected Definition 5.2, on the entire real parameter range. -/
theorem huaPickrellKernelLimit (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    HuaPickrellKernelLimit s hs := by
  intro K hK hKsub
  change TendstoUniformlyOn (fun n p => huaPickrellGaugedKernel s hs n p) _ _ _
  simpa only [huaPickrellGaugedKernel, huaPickrellRescaledKernel, mul_assoc] using
    tendstoUniformlyOn_huaPickrellFiniteKernelSignGauged_full s hs K hK hKsub

theorem huaPickrellBoundaryEquilibrium_isDeterminantal (s : ℝ) (hs : (-1/2 : ℝ) < s) :
    IsHuaPickrellDeterminantal s (huaPickrellBoundaryEquilibrium (s : ℂ)
      (by simpa only [Complex.ofReal_re] using hs)).toMeasure :=
  huaPickrellBoundaryEquilibrium_isDeterminantal_of_kernelLimit (huaPickrellKernelLimit s hs)

/-- The coherent law has the corrected determinantal correlations, lies
in Ω⁰ almost surely, and is the only lift on Ω⁰ of its ordered point law. -/
def HuaPickrellExplicitEquilibrium (s : ℝ) (hs : (-1 / 2 : ℝ) < s) : Prop :=
  let μ := huaPickrellBoundaryEquilibrium (s : ℂ) (by simpa only [Complex.ofReal_re] using hs)
  IsHuaPickrellDeterminantal s μ.toMeasure ∧
    (∀ᵐ ω ∂μ.toMeasure, ω ∈ huaPickrellExactLift) ∧
    ∀ ν : ProbabilityMeasure Omega,
      (∀ᵐ ω ∂ν.toMeasure, ω ∈ huaPickrellExactLift) →
      ν.toMeasure.map huaPickrellParticleProjection = μ.toMeasure.map huaPickrellParticleProjection →
        ν = μ

/-- The proof follows the finite correlation limit and the two coordinate
identifications in Qiu, Theorems 2.1 and 2.3. -/
theorem huaPickrellExplicitEquilibrium_of_kernelLimit_of_smallSquareBound
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (hK : HuaPickrellKernelLimit s hs)
    (hSmall : HuaPickrellFiniteSmallSquareBound (s : ℂ)
      (by simpa only [Complex.ofReal_re] using hs)) :
    HuaPickrellExplicitEquilibrium s hs := by
  let hsC : (-1 / 2 : ℝ) < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  let μ := huaPickrellBoundaryEquilibrium (s : ℂ) hsC
  have hdet : IsHuaPickrellDeterminantal s μ.toMeasure :=
    huaPickrellBoundaryEquilibrium_isDeterminantal_of_kernelLimit hK
  have hMass := ae_huaPickrellBoundaryEquilibrium_gamma2_eq_zero (s : ℂ) hsC hSmall
  have hTrace := ae_huaPickrellBoundaryPrincipalValueExact_of_smallSquareBound s hs hSmall
  have hLift : ∀ᵐ ω ∂μ.toMeasure, ω ∈ huaPickrellExactLift :=
    ae_mem_huaPickrellExactLift hdet hMass hTrace
  exact ⟨hdet, hLift, fun _ hν hEq => huaPickrellExactLift_unique hν hLift hEq⟩

/-- The positive parameter range supported by the pinned finite
intensity estimate has an unconditional explicit equilibrium. -/
theorem huaPickrellExplicitEquilibrium_of_half_lt (s : ℝ) (hs : (1 / 2 : ℝ) < s) :
    HuaPickrellExplicitEquilibrium s (by linarith) :=
  huaPickrellExplicitEquilibrium_of_kernelLimit_of_smallSquareBound s (by linarith)
    (huaPickrellKernelLimit s (by linarith)) (huaPickrellFiniteSmallSquareBound_of_half_lt s hs)

theorem huaPickrellExplicitEquilibrium_of_smallSquareBound
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (hSmall : HuaPickrellFiniteSmallSquareBound (s : ℂ)
      (by simpa only [Complex.ofReal_re] using hs)) :
    HuaPickrellExplicitEquilibrium s hs :=
  huaPickrellExplicitEquilibrium_of_kernelLimit_of_smallSquareBound s hs
    (huaPickrellKernelLimit s hs) hSmall

/-- The real parameter zero uses the exact finite Cauchy one-point
intensity, so the enhanced equilibrium has no remaining analytic premise. -/
theorem huaPickrellExplicitEquilibrium_zero :
    HuaPickrellExplicitEquilibrium 0 (by norm_num) :=
  huaPickrellExplicitEquilibrium_of_smallSquareBound 0 (by norm_num)
    huaPickrellFiniteSmallSquareBound_zero

theorem huaPickrellExplicitEquilibrium_of_golinskii
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (hG : HuaPickrellGolinskiiAngularInput s) :
    HuaPickrellExplicitEquilibrium s hs :=
  huaPickrellExplicitEquilibrium_of_smallSquareBound s hs
    (huaPickrellFiniteSmallSquareBound_of_golinskii s hs hG)

/-- The law denoted HP_s in Definition 5.2, on the two ordered rows
of positive and negative absolute values. -/
noncomputable def huaPickrellOrderedPointLaw (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    ProbabilityMeasure (WPlus × WPlus) :=
  (huaPickrellBoundaryEquilibrium (s : ℂ) (by simpa only [Complex.ofReal_re] using hs)).map
    huaPickrellOrderedRows

theorem IsHuaPickrellDeterminantal.ae_orderedRows_strict {s : ℝ}
    (hs : (-1 / 2 : ℝ) < s) {μ : Measure Omega} [IsProbabilityMeasure μ]
    (h : IsHuaPickrellDeterminantal s μ) :
    ∀ᵐ ω ∂μ, IsStrict (huaPickrellOrderedRows ω).1 ∧ IsStrict (huaPickrellOrderedRows ω).2 := by
  obtain ⟨r, hr, hMeans⟩ := exists_huaPickrellBesselTraceWindow_means_tendsto s hs
  have hPlus := h.ae_alphaPlus_pos_of_windowMean_tendsto (huaPickrellBesselTraceWindow false r)
    (isCompact_huaPickrellBesselTraceWindow false r)
    (huaPickrellBesselTraceWindow_subset_halfLine false hr) (hMeans false)
  have hMinus := h.ae_alphaMinus_pos_of_windowMean_tendsto (huaPickrellBesselTraceWindow true r)
    (isCompact_huaPickrellBesselTraceWindow true r)
    (huaPickrellBesselTraceWindow_subset_halfLine true hr) (hMeans true)
  filter_upwards [hPlus, hMinus, h.ae_signedPoint_simple] with ω hp hm hSimple
  refine ⟨⟨ω.plus_antitone.strictAnti_iff_injective.mpr ?_, hp⟩,
    ⟨ω.minus_antitone.strictAnti_iff_injective.mpr ?_, hm⟩⟩
  · intro i j hij
    exact Sum.inl.inj (hSimple (Sum.inl i) (Sum.inl j) (hp i).ne' hij)
  · intro i j hij
    exact Sum.inr.inj (hSimple (Sum.inr i) (Sum.inr j)
      (neg_ne_zero.mpr (hm i).ne') (congrArg Neg.neg hij))

/-- The literal ordered particle law exists, has the corrected
correlations, and is unique even among laws without an assumed enhancement. -/
theorem huaPickrellOrderedPointLaw_spec (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    IsHuaPickrellOrderedDeterminantal s (huaPickrellOrderedPointLaw s hs) ∧
      (∀ᵐ w ∂(huaPickrellOrderedPointLaw s hs).toMeasure, IsStrict w.1 ∧ IsStrict w.2) ∧
      ∀ ν : ProbabilityMeasure (WPlus × WPlus), IsHuaPickrellOrderedDeterminantal s ν →
        ν = huaPickrellOrderedPointLaw s hs := by
  let μ := huaPickrellBoundaryEquilibrium (s : ℂ) (by simpa only [Complex.ofReal_re] using hs)
  have hDet : IsHuaPickrellDeterminantal s μ.toMeasure :=
    huaPickrellBoundaryEquilibrium_isDeterminantal s hs
  have hP : IsHuaPickrellOrderedDeterminantal s (huaPickrellOrderedPointLaw s hs) :=
    isHuaPickrellOrderedDeterminantal_map_orderedRows hDet
  have hStrict := hDet.ae_orderedRows_strict hs
  refine ⟨hP, ?_, fun ν hν => ?_⟩
  · change ∀ᵐ w ∂μ.toMeasure.map huaPickrellOrderedRows, IsStrict w.1 ∧ IsStrict w.2
    have hStr : MeasurableSet {x : WPlus | IsStrict x} := by
      have hm i : Measurable (fun x : WPlus => x.val i) :=
        (measurable_pi_apply i).comp measurable_subtype_coe
      rw [show {x : WPlus | IsStrict x} =
        (⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i < j), {x | x.val j < x.val i}) ∩
          ⋂ i : ℕ, {x | 0 < x.val i} by ext x; simp [IsStrict, StrictAnti]]
      exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_lt (hm j) (hm i)).inter
        (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hm i))
    exact (ae_map_iff measurable_huaPickrellOrderedRows.aemeasurable
      ((measurable_fst hStr).inter (measurable_snd hStr))).mpr hStrict
  · obtain ⟨ε, C, hε, _, hUpper⟩ := exists_huaPickrellBesselKernel_diagonal_upper s hs
    exact huaPickrellOrderedDeterminantal_unique hν hP
      (huaPickrellLocalSquareIntensityFinite_of_diagonal_upper hε hUpper)

/-- The equilibrium in Theorem 5.1 is the unique probability on the
exact subset Ω⁰ with the ordered point projection specified in Definition 5.2. -/
theorem huaPickrellBoundaryEquilibrium_isUnique_orderedPointLift
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (hSmall : HuaPickrellFiniteSmallSquareBound (s : ℂ)
      (by simpa only [Complex.ofReal_re] using hs)) :
    let μ := huaPickrellBoundaryEquilibrium (s : ℂ) (by simpa only [Complex.ofReal_re] using hs)
    (∀ᵐ ω ∂μ.toMeasure, ω ∈ huaPickrellExactLift) ∧
      μ.map huaPickrellOrderedRows = huaPickrellOrderedPointLaw s hs ∧
      ∀ ν : ProbabilityMeasure Omega,
        (∀ᵐ ω ∂ν.toMeasure, ω ∈ huaPickrellExactLift) →
        ν.map huaPickrellOrderedRows = huaPickrellOrderedPointLaw s hs → ν = μ := by
  let μ := huaPickrellBoundaryEquilibrium (s : ℂ) (by simpa only [Complex.ofReal_re] using hs)
  have h := huaPickrellExplicitEquilibrium_of_smallSquareBound s hs hSmall
  refine ⟨h.2.1, rfl, fun ν hν hProj => h.2.2 ν hν ?_⟩
  let π (x : WPlus × WPlus) := (x.1.val, x.2.val)
  have hπ : Measurable π := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  have he := congrArg (fun m : ProbabilityMeasure (WPlus × WPlus) => m.toMeasure.map π) hProj
  change (ν.toMeasure.map huaPickrellOrderedRows).map π =
    (μ.toMeasure.map huaPickrellOrderedRows).map π at he
  rw [Measure.map_map hπ measurable_huaPickrellOrderedRows,
    Measure.map_map hπ measurable_huaPickrellOrderedRows] at he
  exact he

/-- The Gaussian remainder is zero also for complex parameters whose
real part is in the verified finite intensity range. -/
theorem ae_huaPickrellBoundaryEquilibrium_gamma2_eq_zero_of_half_lt_re
    (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) :
    ∀ᵐ ω ∂(huaPickrellBoundaryEquilibrium s (by linarith)).toMeasure, ω.gamma2 = 0 :=
  ae_huaPickrellBoundaryEquilibrium_gamma2_eq_zero s (by linarith)
    (huaPickrellFiniteSmallSquareBound_complex_of_real s (by linarith)
      (huaPickrellFiniteSmallSquareBound_of_half_lt s.re hs))

/-- The exact Cauchy intensity also gives zero Gaussian remainder for
every complex parameter with zero real part. -/
theorem ae_huaPickrellBoundaryEquilibrium_gamma2_eq_zero_of_re_eq_zero
    (s : ℂ) (hs : s.re = 0) :
    ∀ᵐ ω ∂(huaPickrellBoundaryEquilibrium s (by rw [hs]; norm_num)).toMeasure, ω.gamma2 = 0 := by
  have hRange : (-1 / 2 : ℝ) < s.re := by rw [hs]; norm_num
  apply ae_huaPickrellBoundaryEquilibrium_gamma2_eq_zero s hRange
  apply huaPickrellFiniteSmallSquareBound_complex_of_real s hRange
  simpa only [hs, Complex.ofReal_zero] using huaPickrellFiniteSmallSquareBound_zero

theorem ae_huaPickrellBoundaryEquilibrium_gamma2_eq_zero_of_golinskii
    (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) (hG : HuaPickrellGolinskiiAngularInput s.re) :
    ∀ᵐ ω ∂(huaPickrellBoundaryEquilibrium s hs).toMeasure, ω.gamma2 = 0 :=
  ae_huaPickrellBoundaryEquilibrium_gamma2_eq_zero s hs
    (huaPickrellFiniteSmallSquareBound_complex_of_real s hs
      (huaPickrellFiniteSmallSquareBound_of_golinskii s.re hs hG))

/-- Qiu's uniform estimate for the actual normalized Hua–Pickrell rows,
including the full complex parameter range of Theorem 2.1. -/
theorem huaPickrellFiniteSmallSquareBound (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) :
    HuaPickrellFiniteSmallSquareBound s hs :=
  huaPickrellFiniteSmallSquareBound_complex_of_real s hs
    (huaPickrellFiniteSmallSquareBound_of_golinskii s.re hs (huaPickrellGolinskiiAngularInput s.re hs))

/-- Qiu Theorem 2.1 for the same coherent probability used by the
boundary dynamics. -/
theorem ae_huaPickrellBoundaryEquilibrium_gaussianRemainder_zero
    (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) :
    ∀ᵐ ω ∂(huaPickrellBoundaryEquilibrium s hs).toMeasure, ω.gamma2 = 0 :=
  ae_huaPickrellBoundaryEquilibrium_gamma2_eq_zero s hs (huaPickrellFiniteSmallSquareBound s hs)

/-- The coherent Hua–Pickrell equilibrium is the explicit corrected
equilibrium of Definition 5.2 for every admissible real parameter. -/
theorem huaPickrellExplicitEquilibrium (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    HuaPickrellExplicitEquilibrium s hs :=
  huaPickrellExplicitEquilibrium_of_golinskii s hs (huaPickrellGolinskiiAngularInput s hs)

/-- Definition 5.2 gives the unique enhanced lift on the literal Ω⁰
of the ordered Hua–Pickrell point law. -/
theorem huaPickrellBoundaryEquilibrium_exactLift (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    let μ := huaPickrellBoundaryEquilibrium (s : ℂ) (by simpa only [Complex.ofReal_re] using hs)
    (∀ᵐ ω ∂μ.toMeasure, ω ∈ huaPickrellExactLift) ∧
      μ.map huaPickrellOrderedRows = huaPickrellOrderedPointLaw s hs ∧
      ∀ ν : ProbabilityMeasure Omega,
        (∀ᵐ ω ∂ν.toMeasure, ω ∈ huaPickrellExactLift) →
        ν.map huaPickrellOrderedRows = huaPickrellOrderedPointLaw s hs → ν = μ :=
  huaPickrellBoundaryEquilibrium_isUnique_orderedPointLift s hs
    (huaPickrellFiniteSmallSquareBound (s : ℂ) (by simpa only [Complex.ofReal_re] using hs))

end ISDE
