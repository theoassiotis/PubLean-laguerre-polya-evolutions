module

public import OrbitalBeta.Boundary.OrbitalLimitExtremality
public import OrbitalBeta.Boundary.ConditionalArrayLaw
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Measurability of the actual coherent and extremal law loci. Countable
portmanteau tests avoid assuming an unavailable standard-Borel structure on
the Giry space of probability measures. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal
namespace OrbitalBeta.Foundations
open Draft

def finiteBasisUnion (Y : Type*) [TopologicalSpace Y] [SecondCountableTopology Y]
    (T : Finset (countableBasis Y)) : Set Y := ⋃ b ∈ T, b.val

theorem isOpen_finiteBasisUnion (Y : Type*) [TopologicalSpace Y] [SecondCountableTopology Y]
    (T : Finset (countableBasis Y)) : IsOpen (finiteBasisUnion Y T) :=
  isOpen_biUnion fun b _ => (isBasis_countableBasis Y).isOpen b.property

/-- Countably many open-set inequalities characterize weak sequence
convergence, even without a measurable-space/topology compatibility theorem
for the probability-measure space itself. -/
theorem tendsto_probabilityMeasure_iff_finiteBasisUnion
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [HasOuterApproxClosed Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μs : ℕ → ProbabilityMeasure Y) (μ : ProbabilityMeasure Y) :
    Tendsto μs atTop (𝓝 μ) ↔ ∀ T : Finset (countableBasis Y),
      (μ : Measure Y) (finiteBasisUnion Y T) ≤
        liminf (fun n => (μs n : Measure Y) (finiteBasisUnion Y T)) atTop := by
  constructor
  · intro h T
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (isOpen_finiteBasisUnion Y T)
  · intro h
    apply tendsto_of_forall_isOpen_le_liminf'
    intro G hG
    apply le_of_forall_lt
    intro r hr
    lift r to ℝ≥0 using ne_top_of_lt hr
    have hr' : r < μ G := by
      apply ENNReal.coe_lt_coe.mp
      simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hr
    obtain ⟨T, hT, hrT, hTG⟩ := μ.exists_lt_measure_biUnion_of_isOpen
      (S := countableBasis Y) (by
        intro U hU y hy
        obtain ⟨b, hb, hyb, hbU⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hU
        exact ⟨b, hb, (isBasis_countableBasis Y).isOpen hb |>.mem_nhds hyb, hbU⟩) hG hr'
    let T' : Finset (countableBasis Y) := T.attach.image fun b => ⟨b.val, hT b.val b.property⟩
    have hEq : finiteBasisUnion Y T' = ⋃ b ∈ T, b := by
      ext y
      simp only [finiteBasisUnion, T', mem_iUnion, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, exists_prop]
      grind
    have hlt : (r : ℝ≥0∞) < (μ : Measure Y) (finiteBasisUnion Y T') := by
      rw [hEq]
      simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
        (ENNReal.coe_lt_coe.mpr hrT)
    exact hlt.trans_le ((h T').trans (liminf_le_liminf (Eventually.of_forall
      (fun n => measure_mono (hEq ▸ hTG)))))

/-- Weak convergence is a jointly measurable relation on measurable
families of probability measures over the state space. -/
theorem measurableSet_tendsto_probabilityMeasure
    {S Y : Type*} [MeasurableSpace S] [TopologicalSpace Y] [SecondCountableTopology Y]
    [HasOuterApproxClosed Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μs : ℕ → S → ProbabilityMeasure Y) (μ : S → ProbabilityMeasure Y)
    (hμs : ∀ n, Measurable (μs n)) (hμ : Measurable μ) :
    MeasurableSet {x | Tendsto (fun n => μs n x) atTop (𝓝 (μ x))} := by
  let : Countable (countableBasis Y) := (countable_countableBasis Y).to_subtype
  simp_rw [tendsto_probabilityMeasure_iff_finiteBasisUnion, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro T
  have hT := (isOpen_finiteBasisUnion Y T).measurableSet
  exact measurableSet_le
    ((Measure.measurable_coe hT).comp (measurable_subtype_coe.comp hμ))
    (Measurable.liminf fun n =>
      (Measure.measurable_coe hT).comp (measurable_subtype_coe.comp (hμs n)))

/-- Equality of probability-valued measurable maps is measurable over
these state spaces; no probability-law-space Borel instance is assumed. -/
theorem measurableSet_probabilityMeasure_eq
    {S Y : Type*} [MeasurableSpace S] [TopologicalSpace Y] [SecondCountableTopology Y]
    [HasOuterApproxClosed Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ ν : S → ProbabilityMeasure Y) (hμ : Measurable μ) (hν : Measurable ν) :
    MeasurableSet {x | μ x = ν x} := by
  have heq : {x | μ x = ν x} =
      {x | Tendsto (fun _ : ℕ => μ x) atTop (𝓝 (ν x))} := by
    ext x
    change μ x = ν x ↔ Tendsto (fun _ : ℕ => μ x) atTop (𝓝 (ν x))
    constructor
    · intro h
      rw [h]
      exact tendsto_const_nhds
    · exact fun h => tendsto_nhds_unique tendsto_const_nhds h
  rw [heq]
  exact measurableSet_tendsto_probabilityMeasure (fun _ => μ) ν (fun _ => hμ) hν

theorem measurable_orbitalPrefixLaw (θ : Theta) (k n : ℕ) :
    Measurable (OrbitalBeta.orbitalPrefixLaw θ k n) :=
  (((finiteOrbitalProjection (OrbitalBeta.dixonAnderson θ) k (k+n)
    (Nat.le_add_right k n)).measurable).comp (measurable_pi_apply (k+n))).subtype_mk

theorem measurable_arrayPrefixLaw (k : ℕ) :
    Measurable (fun M : Draft.Law => OrbitalBeta.arrayPrefixLaw M k) :=
  ((Measure.measurable_map (arrayPrefix k) (measurable_arrayPrefix k)).comp
    measurable_subtype_coe).subtype_mk

theorem measurable_coherentPrefixLaw (θ : Theta) (k : ℕ) :
    Measurable (fun M : Draft.Law =>
      (prefixMarginal (OrbitalBeta.dixonAnderson θ) (lawRowMarginals M) k).toProbabilityMeasure) :=
  ((Measure.measurable_bind' (finiteOrbital (OrbitalBeta.dixonAnderson θ) k).measurable).comp
    ((Measure.measurable_map (fun a : Array => a k) (measurable_pi_apply k)).comp
      measurable_subtype_coe)).subtype_mk



theorem coherent_iff_all_prefix_laws (θ : Theta) (M : Draft.Law) :
    Coherent (OrbitalBeta.dixonAnderson θ) M ↔ ∀ k,
      OrbitalBeta.arrayPrefixLaw M k =
        (prefixMarginal (OrbitalBeta.dixonAnderson θ) (lawRowMarginals M) k).toProbabilityMeasure := by
  constructor
  · intro hM k
    apply ProbabilityMeasure.toMeasure_injective
    exact coherent_prefix_marginal (OrbitalBeta.dixonAnderson θ) M hM k
  · intro hM
    apply OrbitalBeta.coherent_of_finiteOrbital_prefix θ M
    intro k
    exact congrArg (fun μ : ProbabilityMeasure (OrbitalPrefix (k+1)) =>
      (μ : Measure (OrbitalPrefix (k+1)))) (hM k)

/-- The actual coherent-law locus is measurable in the existing Giry
measurable space of array probability laws, for every theta. -/
theorem measurableSet_coherentLaw (θ : Theta) :
    MeasurableSet {M : Draft.Law | Coherent (OrbitalBeta.dixonAnderson θ) M} := by
  simp_rw [coherent_iff_all_prefix_laws, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_probabilityMeasure_eq _ _
    (measurable_arrayPrefixLaw k) (measurable_coherentPrefixLaw θ k)

/-- The complete samplewise orbital-prefix weak-limit relation is jointly
measurable in the law parameter and the sample array. -/
theorem measurableSet_orbitalPrefixLaw_limit (θ : Theta) :
    MeasurableSet {p : Draft.Law × Array | ∀ k,
      Tendsto (fun n => OrbitalBeta.orbitalPrefixLaw θ k n p.2) atTop
        (𝓝 (OrbitalBeta.arrayPrefixLaw p.1 k))} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_tendsto_probabilityMeasure
    (fun n (p : Draft.Law × Array) => OrbitalBeta.orbitalPrefixLaw θ k n p.2)
    (fun (p : Draft.Law × Array) => OrbitalBeta.arrayPrefixLaw p.1 k)
    (fun n => (measurable_orbitalPrefixLaw θ k n).comp measurable_snd)
    ((measurable_arrayPrefixLaw k).comp measurable_fst)

/-- The tautological kernel evaluates the actual law parameter. -/
def lawEvaluationKernel : Kernel Draft.Law Array where
  toFun M := (M : Measure Array)
  measurable' := measurable_subtype_coe

instance lawEvaluationKernel_isMarkov : IsMarkovKernel lawEvaluationKernel := by
  constructor
  intro M
  change IsProbabilityMeasure (M : Measure Array)
  infer_instance

/-- Almost-sure satisfaction of the jointly measurable weak-limit relation
is measurable even though the probability measure is itself the parameter. -/
theorem measurableSet_ae_orbitalPrefixLaw_limit (θ : Theta) :
    MeasurableSet {M : Draft.Law | ∀ᵐ a ∂(M : Measure Array), ∀ k,
      Tendsto (fun n => OrbitalBeta.orbitalPrefixLaw θ k n a) atTop
        (𝓝 (OrbitalBeta.arrayPrefixLaw M k))} := by
  let R : Set (Draft.Law × Array) := {p | ∀ k,
    Tendsto (fun n => OrbitalBeta.orbitalPrefixLaw θ k n p.2) atTop
      (𝓝 (OrbitalBeta.arrayPrefixLaw p.1 k))}
  have hR : MeasurableSet R := measurableSet_orbitalPrefixLaw_limit θ
  have hm := Kernel.measurable_kernel_prodMk_left (κ := lawEvaluationKernel) hR.compl
  have heq : {M : Draft.Law | ∀ᵐ a ∂(M : Measure Array), ∀ k,
      Tendsto (fun n => OrbitalBeta.orbitalPrefixLaw θ k n a) atTop
        (𝓝 (OrbitalBeta.arrayPrefixLaw M k))} =
      {M | lawEvaluationKernel M (Prod.mk M ⁻¹' Rᶜ) = 0} := by
    ext M
    change (∀ᵐ a ∂(M : Measure Array), ∀ k,
      Tendsto (fun n => OrbitalBeta.orbitalPrefixLaw θ k n a) atTop
        (𝓝 (OrbitalBeta.arrayPrefixLaw M k))) ↔
          lawEvaluationKernel M (Prod.mk M ⁻¹' Rᶜ) = 0
    rw [ae_iff]
    rfl
  rw [heq]
  exact measurableSet_eq_fun hm measurable_const




theorem measurableSet_extremalLaw (θ : Theta) :
    MeasurableSet {M : Draft.Law | Draft.Extremal (OrbitalBeta.dixonAnderson θ) M} := by
  have heq : {M : Draft.Law | Draft.Extremal (OrbitalBeta.dixonAnderson θ) M} =
      {M | Coherent (OrbitalBeta.dixonAnderson θ) M} ∩
        {M | ∀ᵐ a ∂(M : Measure Array), ∀ k,
          Tendsto (fun n => OrbitalBeta.orbitalPrefixLaw θ k n a) atTop
            (𝓝 (OrbitalBeta.arrayPrefixLaw M k))} := by
    ext M
    constructor
    · intro hM
      exact ⟨hM.1, (OrbitalBeta.extremal_iff_orbitalPrefixLaw_ae_tendsto θ M hM.1).mp hM⟩
    · rintro ⟨hM, hlim⟩
      exact (OrbitalBeta.extremal_iff_orbitalPrefixLaw_ae_tendsto θ M hM).mpr hlim
  rw [heq]
  exact (measurableSet_coherentLaw θ).inter (measurableSet_ae_orbitalPrefixLaw_limit θ)

/-- The extremal-law subtype has its actual measurable-subset embedding.
This does not assume or assert that the ambient law space is standard Borel. -/
theorem measurableEmbedding_extremalLaw_coe (θ : Theta) :
    MeasurableEmbedding (Subtype.val :
      {M : Draft.Law // Draft.Extremal (OrbitalBeta.dixonAnderson θ) M} → Draft.Law) :=
  MeasurableEmbedding.subtype_coe (measurableSet_extremalLaw θ)

end OrbitalBeta.Foundations
