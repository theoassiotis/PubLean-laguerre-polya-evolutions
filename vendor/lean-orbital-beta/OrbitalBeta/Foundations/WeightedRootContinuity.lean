module

public import OrbitalBeta.Foundations.DixonAndersonConstruction
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Compactness.Compact

/-! Joint continuity of the ordered weighted deletion roots, including
colliding upper and lower coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators BoundedContinuousFunction
namespace OrbitalBeta.Foundations
open Draft

theorem continuous_weightedRoot (N : ℕ) (hex : WeightedRootExistence N) :
    Continuous (weightedRoot N hex) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let lo : ℝ := p.1.val (Fin.last N) - 1
  let hi : ℝ := p.1.val ⟨0, Nat.zero_lt_succ N⟩ + 1
  let K : Set (Row N) := Subtype.val ⁻¹' Icc (fun _ => lo) (fun _ => hi)
  have hK : IsCompact K :=
    (isClosed_row N).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  have hlow : ∀ᶠ q : Row (N+1) × positiveWeightSimplex (N+1) in 𝓝 p,
      lo < q.1.val (Fin.last N) := by
    have hc : Continuous (fun q : Row (N+1) × positiveWeightSimplex (N+1) =>
        q.1.val (Fin.last N)) :=
      (continuous_apply (Fin.last N)).comp (continuous_subtype_val.comp continuous_fst)
    have hp : lo < p.1.val (Fin.last N) := by dsimp [lo]; linarith
    exact (hc.tendsto p).eventually (lt_mem_nhds hp)
  have hhigh : ∀ᶠ q : Row (N+1) × positiveWeightSimplex (N+1) in 𝓝 p,
      q.1.val ⟨0, Nat.zero_lt_succ N⟩ < hi := by
    have hc : Continuous (fun q : Row (N+1) × positiveWeightSimplex (N+1) =>
        q.1.val ⟨0, Nat.zero_lt_succ N⟩) :=
      (continuous_apply (⟨0, Nat.zero_lt_succ N⟩ : Fin (N+1))).comp
        (continuous_subtype_val.comp continuous_fst)
    have hp : p.1.val ⟨0, Nat.zero_lt_succ N⟩ < hi := by dsimp [hi]; linarith
    exact (hc.tendsto p).eventually (gt_mem_nhds hp)
  have hmem : ∀ᶠ q in 𝓝 p, weightedRoot N hex q ∈ K := by
    filter_upwards [hlow, hhigh] with q hqlo hqhi
    constructor
    · intro i
      exact hqlo.le.trans ((q.1.property (Fin.le_last i.succ)).trans
        ((weightedRoot_interlaces N hex q i).1))
    · intro i
      exact ((weightedRoot_interlaces N hex q i).2).trans
        ((q.1.property (Fin.zero_le i.castSucc)).trans hqhi.le)
  apply hK.tendsto_nhds_of_unique_mapClusterPt hmem
  intro a _ ha
  apply rowCoefficients_injective N
  have hc := ha.continuousAt_comp (continuous_rowCoefficients N).continuousAt
  have hcont : Continuous (fun q : Row (N+1) × positiveWeightSimplex (N+1) =>
      deletionCoefficients q.1 q.2.val) :=
    (continuous_deletionCoefficients_joint (N+1)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hlim : Tendsto (rowCoefficients ∘ weightedRoot N hex) (𝓝 p)
      (𝓝 (rowCoefficients (weightedRoot N hex p))) := by
    simpa only [Function.comp_def, weightedRoot_coefficients] using hcont.tendsto p
  exact eq_of_nhds_neBot (hc.clusterPt.mono hlim)

theorem continuous_integral_weightedRootKernel (N : ℕ) (hex : WeightedRootExistence N)
    (θ : Theta) (g : Row N →ᵇ ℝ) :
    Continuous (fun b : Row (N+1) => ∫ a, g a ∂weightedRootKernel N hex θ b) := by
  have hc : Continuous (fun p : Row (N+1) × positiveWeightSimplex (N+1) =>
      g (weightedRoot N hex p)) := g.continuous.comp (continuous_weightedRoot N hex)
  have hcont : Continuous (fun b : Row (N+1) =>
      ∫ w, g (weightedRoot N hex (b,w))
        ∂(weightSimplexLaw (Nat.succ_pos N) θ : Measure (positiveWeightSimplex (N+1)))) := by
    apply continuous_of_dominated (bound := fun _ => ‖g‖)
    · intro b
      exact (hc.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    · intro b
      exact ae_of_all _ fun w => g.norm_coe_le_norm _
    · exact integrable_const ‖g‖
    · exact ae_of_all _ fun w => hc.comp (continuous_id.prodMk continuous_const)
  have heq : (fun b : Row (N+1) => ∫ a, g a ∂weightedRootKernel N hex θ b) =
      (fun b : Row (N+1) => ∫ w, g (weightedRoot N hex (b,w))
        ∂(weightSimplexLaw (Nat.succ_pos N) θ : Measure (positiveWeightSimplex (N+1)))) := by
    funext b
    have hm : Measurable (fun w : positiveWeightSimplex (N+1) => weightedRoot N hex (b,w)) :=
      (measurable_weightedRoot N hex).comp (measurable_const.prodMk measurable_id)
    rw [weightedRootKernel, samplingKernel_apply,
      integral_map hm.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  rw [heq]
  exact hcont

/-- Weak continuity of the actual sampling law, for either finite or infinite theta. -/
theorem continuous_weightedRootKernel_probabilityMeasure (N : ℕ)
    (hex : WeightedRootExistence N) (θ : Theta) :
    Continuous (fun b : Row (N+1) =>
      (weightedRootKernel N hex θ b).toProbabilityMeasure) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  exact continuous_integral_weightedRootKernel N hex θ

end OrbitalBeta.Foundations
