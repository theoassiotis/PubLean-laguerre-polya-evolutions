module

public import OrbitalBeta.Foundations.DirichletWeights
public import OrbitalBeta.Foundations.SamplingKernel




@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The outstanding real-root statement, including ordering and multiplicity. -/
def WeightedRootExistence (N : ℕ) : Prop :=
  ∀ (b : Row (N+1)) (w : Fin (N+1) → ℝ),
    (∀ j, 0 < w j) → (∑ j, w j) = 1 →
      ∃ a : Row N, Interlaces a b ∧ rowCoefficients a = deletionCoefficients b w

theorem weightedRoot_range (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) :
    deletionCoefficients p.1 p.2.val ∈ Set.range (rowCoefficients : Row N → ℕ → ℝ) := by
  obtain ⟨a, -, ha⟩ := hex p.1 p.2.val p.2.property.1 p.2.property.2
  exact ⟨a,ha⟩

/-- A measurable inverse on the actual coefficient image; no arbitrary
choice of an ordered-root function is substituted into the kernel. -/
def weightedRoot (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) : Row N :=
  (rowCoefficientsEquivRange N).symm
    ⟨deletionCoefficients p.1 p.2.val, weightedRoot_range N hex p⟩

lemma weightedRoot_coefficients (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) :
    rowCoefficients (weightedRoot N hex p) = deletionCoefficients p.1 p.2.val := by
  have he := congrArg Subtype.val ((rowCoefficientsEquivRange N).apply_symm_apply
    ⟨deletionCoefficients p.1 p.2.val, weightedRoot_range N hex p⟩)
  simpa only [rowCoefficientsEquivRange_apply, weightedRoot] using he

lemma weightedRoot_interlaces (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) : Interlaces (weightedRoot N hex p) p.1 := by
  obtain ⟨a, ha, hc⟩ := hex p.1 p.2.val p.2.property.1 p.2.property.2
  have he : weightedRoot N hex p = a := rowCoefficients_injective N
    ((weightedRoot_coefficients N hex p).trans hc.symm)
  simpa only [he] using ha

lemma measurable_weightedRoot (N : ℕ) (hex : WeightedRootExistence N) :
    Measurable (weightedRoot N hex) := by
  have hc : Measurable (fun p : Row (N+1) × positiveWeightSimplex (N+1) =>
      deletionCoefficients p.1 p.2.val) :=
    (measurable_deletionCoefficients_joint (N+1)).comp
      (f := fun p : Row (N+1) × positiveWeightSimplex (N+1) => (p.1, p.2.val))
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  exact (rowCoefficientsEquivRange N).symm.measurable.comp hc.subtype_mk

lemma measurableSet_interlaces (N : ℕ) (b : Row (N+1)) :
    MeasurableSet {a : Row N | Interlaces a b} := by
  simp only [Interlaces, Set.ofPred_forall, Set.ofPred_and]
  refine MeasurableSet.iInter fun i => ?_
  have hi : Measurable (fun a : Row N => a.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  exact (measurableSet_le measurable_const hi).inter (measurableSet_le hi measurable_const)

def weightedRootKernel (N : ℕ) (hex : WeightedRootExistence N) (θ : Theta) :
    Kernel (Row (N+1)) (Row N) :=
  samplingKernel (weightSimplexLaw (Nat.succ_pos N) θ) (weightedRoot N hex)
    (measurable_weightedRoot N hex)

instance weightedRootKernel_isMarkov (N : ℕ) (hex : WeightedRootExistence N) (θ : Theta) :
    IsMarkovKernel (weightedRootKernel N hex θ) := by
  unfold weightedRootKernel
  infer_instance

lemma weightedRootKernel_ae_interlaces (N : ℕ) (hex : WeightedRootExistence N)
    (θ : Theta) (b : Row (N+1)) : ∀ᵐ a ∂weightedRootKernel N hex θ b, Interlaces a b := by
  exact samplingKernel_ae_of_forall _ _ _ (fun b a => Interlaces a b)
    (measurableSet_interlaces N) (fun b w => weightedRoot_interlaces N hex (b,w)) b

lemma weightedRootKernel_coefficients (N : ℕ) (hex : WeightedRootExistence N)
    (θ : Theta) (b : Row (N+1)) :
    Measure.map rowCoefficients (weightedRootKernel N hex θ b) =
      Measure.map (deletionCoefficients b) (weightLaw (N+1) θ) := by
  rw [weightedRootKernel, samplingKernel_map _ _ _ _ (measurable_rowCoefficients N)]
  simp_rw [weightedRoot_coefficients]
  rw [← weightSimplexLaw_map (Nat.succ_pos N) θ,
    Measure.map_map (measurable_deletionCoefficients b) measurable_subtype_coe]
  rfl

def linksOfRootExistence (hex : ∀ N, 0 < N → WeightedRootExistence N) (θ : Theta) : Links :=
  fun n => weightedRootKernel (n+1) (hex (n+1) (Nat.succ_pos n)) θ

lemma linksOfRootExistence_spec (hex : ∀ N, 0 < N → WeightedRootExistence N) (θ : Theta) :
    IsDixonAnderson θ (linksOfRootExistence hex θ) := by
  constructor
  · intro n
    change IsMarkovKernel (weightedRootKernel (n+1) (hex (n+1) (Nat.succ_pos n)) θ)
    infer_instance
  · intro n b
    exact ⟨weightedRootKernel_ae_interlaces _ _ θ b, weightedRootKernel_coefficients _ _ θ b⟩

/-- Conditional construction theorem; the weighted-root hypothesis is NOT
an assumed global inhabitant or a completed boundary classification. -/
theorem existsUnique_dixonAnderson_of_rootExistence
    (hex : ∀ N, 0 < N → WeightedRootExistence N) (θ : Theta) :
    ∃! K : Links, IsDixonAnderson θ K := by
  refine ⟨linksOfRootExistence hex θ, linksOfRootExistence_spec hex θ, ?_⟩
  intro L hL
  exact isDixonAnderson_unique hL (linksOfRootExistence_spec hex θ)

end OrbitalBeta.Foundations
