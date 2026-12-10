module

public import LaguerreEvolution.Internal.JacobiSourceMarkovKernel
public import LaguerreEvolution.Internal.JacobiSourceMarkovMoments
import Mathlib.Tactic

/-! The original-filtration Markov property of actual singular Jacobi source
solutions. Ordered state versions preserve adaptedness, including at time zero. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]

lemma jacobiSourceTransitionKernel_integral_comp (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (t : ℝ≥0)
    (μ : Measure (orderedUnitCube n)) (f : orderedUnitCube n → ℝ)
    (hf : Integrable f (jacobiSourceTransitionKernel D a b θ ha hb hθ t ∘ₘ μ)) :
    Integrable (fun y => ∫ z, f z ∂jacobiSourceTransitionKernel D a b θ ha hb hθ t y) μ ∧
      (∫ z, f z ∂(jacobiSourceTransitionKernel D a b θ ha hb hθ t ∘ₘ μ)) =
        ∫ y, ∫ z, f z ∂jacobiSourceTransitionKernel D a b θ ha hb hθ t y ∂μ := by
  have hi : Integrable f ((jacobiSourceTransitionKernel D a b θ ha hb hθ t ∘ₖ
      Kernel.const Unit μ) ()) := by
    simpa only [← Measure.comp_eq_comp_const_apply] using hf
  exact ⟨hi.integral_comp, by
    simpa only [← Measure.comp_eq_comp_const_apply,Kernel.const_apply] using Kernel.integral_comp hi⟩

namespace JacobiSourceSolution
variable {D : JacobiSourceBrownianBasis n Ω P} {a b θ : ℝ} {x : orderedUnitCube n}

/-- Ordered-cube state with a deterministic fallback only off its source support. -/
noncomputable def orderedState (S : JacobiSourceSolution D a b θ x)
    (t : ℝ≥0) (ω : Ω) : orderedUnitCube n := by
  classical
  exact if h : S.Y t ω ∈ orderedUnitCube n then ⟨S.Y t ω,h⟩ else x

lemma measurable_orderedState_past (S : JacobiSourceSolution D a b θ x) (t : ℝ≥0) :
    Measurable[D.filtration t] (S.orderedState t) := by
  classical
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_orderedUnitCube n).measurableSet).measurable_comp_iff.mp
  have hY := (S.adapted t).measurable
  have hm : Measurable[D.filtration t]
      (fun ω => if S.Y t ω ∈ orderedUnitCube n then S.Y t ω else x.val) :=
    hY.ite (hY (isClosed_orderedUnitCube n).measurableSet) measurable_const
  convert hm using 1
  ext ω
  simp only [Function.comp_def,orderedState]
  split_ifs <;> rfl

lemma measurable_orderedState (S : JacobiSourceSolution D a b θ x) (t : ℝ≥0) :
    Measurable (S.orderedState t) :=
  (S.measurable_orderedState_past t).mono (D.filtration.le t) le_rfl

lemma stronglyAdapted_orderedState (S : JacobiSourceSolution D a b θ x) :
    StronglyAdapted D.filtration S.orderedState :=
  fun t => (S.measurable_orderedState_past t).stronglyMeasurable

lemma orderedState_ae_eq_all (S : JacobiSourceSolution D a b θ x) :
    ∀ᵐ ω ∂P, ∀ t, (S.orderedState t ω).val = S.Y t ω :=
  S.ordered.mono fun ω h t => by simp [orderedState,h t]

lemma orderedState_ae_eq (S : JacobiSourceSolution D a b θ x) (t : ℝ≥0) :
    (fun ω => (S.orderedState t ω).val) =ᵐ[P] S.Y t :=
  S.ordered.mono fun ω h => by simp [orderedState,h t]

lemma orderedState_ae_eq_orderedMarginalRV (S : JacobiSourceSolution D a b θ x) (t : ℝ≥0) :
    S.orderedState t =ᵐ[P] S.orderedMarginalRV t := by
  filter_upwards [S.orderedState_ae_eq t,S.orderedMarginalRV_ae_eq t] with ω h h'
  exact Subtype.ext (h.trans h'.symm)

lemma orderedState_polynomial_integral (S : JacobiSourceSolution D a b θ x)
    (t : ℝ≥0) (A : Set Ω) (p : MvPolynomial (Fin n) ℝ) :
    (∫ y, MvPolynomial.eval y.val p ∂(P.restrict A).map (S.orderedState t)) =
      ∫ ω in A, MvPolynomial.eval (S.Y t ω) p ∂P := by
  rw [integral_map (S.measurable_orderedState t).aemeasurable
    (show AEStronglyMeasurable (fun y : orderedUnitCube n => MvPolynomial.eval y.val p)
      ((P.restrict A).map (S.orderedState t)) from
      (p.continuous_eval.comp continuous_subtype_val).aestronglyMeasurable)]
  exact integral_congr_ae (ae_restrict_of_ae
    ((S.orderedState_ae_eq t).mono fun _ h => congrArg (fun y => MvPolynomial.eval y p) h))

set_option backward.isDefEq.respectTransparency false in
lemma markov_law (S : JacobiSourceSolution D a b θ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A) :
    (P.restrict A).map (S.orderedState (s+t)) =
      jacobiSourceTransitionKernel D a b θ ha hb hθ t ∘ₘ
        ((P.restrict A).map (S.orderedState s)) := by
  apply orderedCube_measure_eq_of_symmetric_moments n
  intro p hp
  let q : symmetricDegreeSubmodule n p.totalDegree :=
    ⟨p,(mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp,le_rfl⟩⟩
  rw [S.orderedState_polynomial_integral]
  rw [(jacobiSourceTransitionKernel_integral_comp D a b θ ha hb hθ t _ _
    (integrable_orderedPolynomialEval n p _)).2]
  have hm (y : orderedUnitCube n) :
      (∫ z, MvPolynomial.eval z.val p ∂jacobiSourceTransitionKernel D a b θ ha hb hθ t y) =
        MvPolynomial.eval y.val
          (degreeLinearFlow n p.totalDegree
            (jacobiDegreeLinearMap n p.totalDegree a b θ) q (t : ℝ)).val :=
    jacobiSourceTransitionKernel_moment D a b θ ha hb hθ t y p.totalDegree q
  simp_rw [hm]
  rw [S.orderedState_polynomial_integral]
  exact S.markov_moment s t A hA p.totalDegree q

lemma markov_law_orderedMarginalRV (S : JacobiSourceSolution D a b θ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A) :
    (P.restrict A).map (S.orderedMarginalRV (s+t)) =
      jacobiSourceTransitionKernel D a b θ ha hb hθ t ∘ₘ
        ((P.restrict A).map (S.orderedMarginalRV s)) := by
  have hm (u : ℝ≥0) : (P.restrict A).map (S.orderedState u) =
      (P.restrict A).map (S.orderedMarginalRV u) :=
    Measure.map_congr (ae_restrict_of_ae (S.orderedState_ae_eq_orderedMarginalRV u))
  simpa only [hm] using S.markov_law ha hb hθ s t A hA

/-- The source transition probability identity for every Borel target set and
every event in the original past sigma algebra. -/
lemma markov_probability (S : JacobiSourceSolution D a b θ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A)
    (C : Set (orderedUnitCube n)) (hC : MeasurableSet C) :
    P (A ∩ (S.orderedState (s+t)) ⁻¹' C) =
      ∫⁻ ω in A, jacobiSourceTransitionKernel D a b θ ha hb hθ t
        (S.orderedState s ω) C ∂P := by
  have h := congrArg (fun μ : Measure (orderedUnitCube n) => μ C)
    (S.markov_law ha hb hθ s t A hA)
  rw [Measure.map_apply (S.measurable_orderedState (s+t)) hC,
    Measure.bind_apply hC (jacobiSourceTransitionKernel D a b θ ha hb hθ t).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hC) (S.measurable_orderedState s),
    Measure.restrict_apply ((S.measurable_orderedState (s+t)) hC)] at h
  simpa only [inter_comm] using h

lemma markov_integral (S : JacobiSourceSolution D a b θ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A)
    (f : orderedUnitCube n → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ y, ‖f y‖ ≤ C) :
    (∫ ω in A, f (S.orderedState (s+t) ω) ∂P) =
      ∫ ω in A, (∫ y, f y ∂jacobiSourceTransitionKernel D a b θ ha hb hθ t
        (S.orderedState s ω)) ∂P := by
  have hi : Integrable f (jacobiSourceTransitionKernel D a b θ ha hb hθ t ∘ₘ
      ((P.restrict A).map (S.orderedState s))) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hbound)
  calc
    _ = ∫ y, f y ∂(P.restrict A).map (S.orderedState (s+t)) :=
      (integral_map (S.measurable_orderedState (s+t)).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(jacobiSourceTransitionKernel D a b θ ha hb hθ t ∘ₘ
        ((P.restrict A).map (S.orderedState s))) := by rw [S.markov_law ha hb hθ s t A hA]
    _ = ∫ z, (∫ y, f y ∂jacobiSourceTransitionKernel D a b θ ha hb hθ t z)
        ∂(P.restrict A).map (S.orderedState s) :=
      (jacobiSourceTransitionKernel_integral_comp D a b θ ha hb hθ t _ f hi).2
    _ = _ := integral_map (S.measurable_orderedState s).aemeasurable
      hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable

/-- The usual conditional-expectation Markov identity for every bounded Borel
real test function, conditional on the original filtration. -/
lemma markov_condExp (S : JacobiSourceSolution D a b θ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (f : orderedUnitCube n → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ y, ‖f y‖ ≤ C) :
    P[(fun ω => f (S.orderedState (s+t) ω)) | D.filtration s] =ᵐ[P]
      fun ω => ∫ y, f y ∂jacobiSourceTransitionKernel D a b θ ha hb hθ t
        (S.orderedState s ω) := by
  let g : Ω → ℝ := fun ω => ∫ y, f y
    ∂jacobiSourceTransitionKernel D a b θ ha hb hθ t (S.orderedState s ω)
  have hgm : StronglyMeasurable[D.filtration s] g :=
    hf.stronglyMeasurable.integral_kernel.comp_measurable (S.measurable_orderedState_past s)
  have hg : Integrable g P := by
    apply (integrable_const C).mono'
      (hgm.mono (D.filtration.le s)).aestronglyMeasurable
    apply Eventually.of_forall
    intro ω
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := jacobiSourceTransitionKernel D a b θ ha hb hθ t
        (S.orderedState s ω)) (Eventually.of_forall hbound))
  have hfi : Integrable (fun ω => f (S.orderedState (s+t) ω)) P :=
    (integrable_const C).mono'
      (hf.comp (S.measurable_orderedState (s+t))).aestronglyMeasurable
      (Eventually.of_forall fun ω => hbound _)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (D.filtration.le s) hfi
    (fun A _ _ => hg.integrableOn)
    (fun A hA _ => (S.markov_integral ha hb hθ s t A hA f hf C hbound).symm)
    hgm.aestronglyMeasurable).symm

end JacobiSourceSolution
end LaguerreGeneral.Internal
