module

public import GLNSpde.Boundary.PositiveGLEvolution
public import GLNSpde.Boundary.PositiveOrbitalMass
import GLNSpde.Finite.ClosedGLGenerator
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The weak boundary topology can be tested through the actual finite orbital projections. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction

namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

/-- Weak continuity of the probability action of a weakly continuous
Markov kernel. -/
theorem continuous_probabilityKernel_comp {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (K : Kernel A B) [IsMarkovKernel K]
    (hK : Continuous (fun x => (K x).toProbabilityMeasure)) :
    Continuous (fun μ : ProbabilityMeasure A => (K ∘ₘ (μ : Measure A)).toProbabilityMeasure) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  let g (a : A) := ∫ x, f x ∂K a
  have hg : Continuous g := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hK
  have hb (a : A) : ‖g a‖ ≤ ‖f‖ :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => f.norm_coe_le_norm x)).trans_eq (by simp)
  let g' := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * ‖f‖) (fun a b =>
    (dist_le_norm_add_norm (g a) (g b)).trans ((add_le_add (hb a) (hb b)).trans_eq (by ring)))
  apply (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g').congr
  intro μ
  have hi : Integrable f (K ∘ₘ (μ : Measure A)) := (integrable_const ‖f‖).mono'
    f.continuous.measurable.aestronglyMeasurable (ae_of_all _ fun x => f.norm_coe_le_norm x)
  have hcomp := Kernel.integral_comp (κ := Kernel.const Unit (μ : Measure A)) (η := K) (a := ())
    (by simpa only [← Measure.comp_eq_comp_const_apply] using hi)
  change (∫ a, g a ∂(μ : Measure A)) = ∫ b, f b ∂(K ∘ₘ (μ : Measure A))
  simpa only [← Measure.comp_eq_comp_const_apply, Kernel.const_apply, Measure.coe_toProbabilityMeasure] using hcomp.symm

theorem continuous_glPositiveProjections (k : ℕ) :
    Continuous (fun μ : ProbabilityMeasure UpsilonPlus => glPositiveProjections μ k) :=
  continuous_probabilityKernel_comp _ (continuous_glPositiveOrbitalBoundaryLink k)

private theorem isTight_positiveBoundary_of_firstProjection {S : Set (ProbabilityMeasure UpsilonPlus)}
    (hS : IsTightMeasureSet {((ρ : ProbabilityMeasure (WPlus 1)) : Measure (WPlus 1)) |
      ρ ∈ (fun μ => glPositiveProjections μ 0) '' S}) :
    IsTightMeasureSet {((μ : ProbabilityMeasure UpsilonPlus) : Measure UpsilonPlus) | μ ∈ S} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS ⊢
  intro ε hε
  obtain ⟨K, hK, hTail⟩ := hS ((16 : ℝ≥0∞)⁻¹ * ε)
    (ENNReal.mul_pos (ENNReal.inv_pos.mpr (by norm_num)).ne' hε.ne')
  have hc : Continuous (fun x : WPlus 1 => x.val 0) := (continuous_apply 0).comp continuous_subtype_val
  obtain ⟨r, hr⟩ := (hK.image hc).bddAbove
  let R := max 0 r
  refine ⟨{v | v.val.2 ≤ 4 * R}, isCompact_positiveMassSublevel _, ?_⟩
  rintro μ ⟨μ', hμ', rfl⟩
  have ht := glPositiveOrbital_measure_tail μ' (le_max_left 0 r)
  have hsub : {x : WPlus 1 | R < x.val 0} ⊆ Kᶜ := by
    intro x hx hxK
    exact (not_lt_of_ge ((hr (mem_image_of_mem _ hxK)).trans (le_max_right _ _))) hx
  have he : (16 : ℝ≥0∞)⁻¹ * (μ' : Measure UpsilonPlus) {v | 4 * R < v.val.2} ≤
      (16 : ℝ≥0∞)⁻¹ * ε := ht.trans ((measure_mono hsub).trans
        (hTail _ ⟨glPositiveProjections μ' 0, ⟨μ', hμ', rfl⟩, rfl⟩))
  have hcmp := mul_le_mul_left he (16 : ℝ≥0∞)
  have h16 (a : ℝ≥0∞) : (16 : ℝ≥0∞)⁻¹ * a * 16 = a := by
    rw [mul_right_comm, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [h16, h16] at hcmp
  convert hcmp using 2
  ext v
  simp only [mem_compl_iff, mem_setOf_eq, not_le]

/-- If every actual finite projection converges weakly, the boundary
probabilities converge weakly in the enhanced topology. -/
theorem glPositiveProjections_tendsto_iff (μ : ℕ → ProbabilityMeasure UpsilonPlus)
    (ν : ProbabilityMeasure UpsilonPlus) : Tendsto μ atTop (𝓝 ν) ↔
      ∀ k, Tendsto (fun n => glPositiveProjections (μ n) k) atTop (𝓝 (glPositiveProjections ν k)) := by
  constructor
  · intro hm k
    exact ((continuous_glPositiveProjections k).tendsto _).comp hm
  · intro h
    let E := range (fun n => glPositiveProjections (μ n) 0)
    have hC : IsCompact (closure E) := ((h 0).isCompact_insert_range).of_isClosed_subset
      isClosed_closure (closure_minimal (subset_insert _ _) ((h 0).isCompact_insert_range.isClosed))
    letI : CompleteSpace (WPlus 1) := isClosed_wPlusCarrier.isComplete.completeSpace_coe
    have hT := isTightMeasureSet_of_isCompact_closure hC
    have hT' : IsTightMeasureSet {((ρ : ProbabilityMeasure (WPlus 1)) : Measure (WPlus 1)) |
        ρ ∈ (fun a => glPositiveProjections a 0) '' (range μ)} := by
      convert hT using 1
      rw [← range_comp]
      rfl
    have hK := isCompact_closure_of_isTightMeasureSet (isTight_positiveBoundary_of_firstProjection hT')
    apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun n => subset_closure (mem_range_self n))
    intro ρ _ hρ
    apply glPositiveOrbitalBoundary_probability_ext
    intro k
    have hpk := hρ.continuousAt_comp (continuous_glPositiveProjections k).continuousAt
    have he : glPositiveProjections ρ k = glPositiveProjections ν k :=
      eq_of_nhds_neBot (hpk.clusterPt.mono (h k))
    exact congrArg (fun q : ProbabilityMeasure (WPlus (k + 1)) => q.toMeasure) he

end GLNSpde
