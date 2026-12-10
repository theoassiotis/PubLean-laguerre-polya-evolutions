module

public import LaguerreEvolution.Internal.LaguerreSourceMarkovMoments
public import LaguerreEvolution.Internal.LaguerreSourceMarkovKernel
public import LaguerreEvolution.Internal.NonnegativePolynomialKernelComposition
public import LaguerreEvolution.Internal.MomentExponentialTransfer
import Mathlib.Tactic

/-! Original-filtration Markov laws of actual unbounded Laguerre sources. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory MvPolynomial
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace LaguerreSourceSolution
variable {D : SourceBrownianBasis n Ω P} {d θ : ℝ} {x : orderedNonnegativeChamber n}

/-- Ordered-chamber state with a deterministic fallback only off its source support. -/
noncomputable def orderedState (S : LaguerreSourceSolution D d θ x)
    (t : ℝ≥0) (ω : Ω) : orderedNonnegativeChamber n := by
  classical
  exact if h : S.Y t ω ∈ orderedNonnegativeChamber n then ⟨S.Y t ω,h⟩ else x

lemma measurable_orderedState_past (S : LaguerreSourceSolution D d θ x) (t : ℝ≥0) :
    Measurable[D.filtration t] (S.orderedState t) := by
  classical
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_orderedNonnegativeChamber n).measurableSet).measurable_comp_iff.mp
  have hY := (S.adapted t).measurable
  have hm : Measurable[D.filtration t]
      (fun ω => if S.Y t ω ∈ orderedNonnegativeChamber n then S.Y t ω else x.val) :=
    hY.ite (hY (isClosed_orderedNonnegativeChamber n).measurableSet) measurable_const
  convert hm using 1
  ext ω
  simp only [Function.comp_def,orderedState]
  split_ifs <;> rfl

lemma measurable_orderedState (S : LaguerreSourceSolution D d θ x) (t : ℝ≥0) :
    Measurable (S.orderedState t) :=
  (S.measurable_orderedState_past t).mono (D.filtration.le t) le_rfl

lemma stronglyAdapted_orderedState (S : LaguerreSourceSolution D d θ x) :
    StronglyAdapted D.filtration S.orderedState :=
  fun t => (S.measurable_orderedState_past t).stronglyMeasurable

lemma orderedState_ae_eq_all (S : LaguerreSourceSolution D d θ x) :
    ∀ᵐ ω ∂P, ∀ t, (S.orderedState t ω).val = S.Y t ω :=
  S.ordered.mono fun ω h t => by simp [orderedState,h t]

lemma orderedState_ae_eq (S : LaguerreSourceSolution D d θ x) (t : ℝ≥0) :
    (fun ω => (S.orderedState t ω).val) =ᵐ[P] S.Y t :=
  S.ordered.mono fun ω h => by simp [orderedState,h t]

lemma orderedState_ae_eq_orderedMarginalRV (S : LaguerreSourceSolution D d θ x) (t : ℝ≥0) :
    S.orderedState t =ᵐ[P] S.orderedMarginalRV t := by
  filter_upwards [S.orderedState_ae_eq t,S.orderedMarginalRV_ae_eq t] with ω h h'
  exact Subtype.ext (h.trans h'.symm)

lemma orderedState_polynomial_integral (S : LaguerreSourceSolution D d θ x)
    (t : ℝ≥0) (A : Set Ω) (p : MvPolynomial (Fin n) ℝ) :
    (∫ y, MvPolynomial.eval y.val p ∂(P.restrict A).map (S.orderedState t)) =
      ∫ ω in A, MvPolynomial.eval (S.Y t ω) p ∂P := by
  rw [integral_map (S.measurable_orderedState t).aemeasurable
    (show AEStronglyMeasurable (fun y : orderedNonnegativeChamber n => MvPolynomial.eval y.val p)
      ((P.restrict A).map (S.orderedState t)) from
      (p.continuous_eval.comp continuous_subtype_val).aestronglyMeasurable)]
  exact integral_congr_ae (ae_restrict_of_ae
    ((S.orderedState_ae_eq t).mono fun _ h => congrArg (fun y => MvPolynomial.eval y p) h))

lemma orderedState_polynomial_integrable (S : LaguerreSourceSolution D d θ x)
    (t : ℝ≥0) (A : Set Ω) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y => eval y.val p) ((P.restrict A).map (S.orderedState t)) := by
  apply (integrable_map_measure
    (p.continuous_eval.comp continuous_subtype_val).aestronglyMeasurable
    (S.measurable_orderedState t).aemeasurable).mpr
  have heq : (fun ω => eval (S.orderedState t ω).val p) =ᵐ[P.restrict A]
      (fun ω => eval (S.Y t ω) p) :=
    ae_restrict_of_ae ((S.orderedState_ae_eq t).mono fun ω h => congrArg (fun y => eval y p) h)
  exact (S.polynomial_integrable t p).restrict.congr heq.symm

set_option backward.isDefEq.respectTransparency false in
lemma markov_law_of_kernel_moments (S : LaguerreSourceSolution D d θ x)
    (K : Kernel (orderedNonnegativeChamber n) (orderedNonnegativeChamber n)) [IsMarkovKernel K]
    (t : ℝ≥0)
    (hi : ∀ y (p : MvPolynomial (Fin n) ℝ), Integrable (fun z => eval z.val p) (K y))
    (hm : ∀ y k (p : symmetricDegreeSubmodule n k), (∫ z,eval z.val p.val ∂K y) =
      eval y.val (degreeLinearFlow n k (laguerreDegreeLinearMap n k d θ) p (t : ℝ)).val)
    (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A) :
    (P.restrict A).map (S.orderedState (s+t)) =
      K ∘ₘ ((P.restrict A).map (S.orderedState s)) := by
  have hrep (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
      ∃ q : MvPolynomial (Fin n) ℝ, ∀ y,(∫ z,eval z.val p ∂K y)=eval y.val q := by
    let q : symmetricDegreeSubmodule n p.totalDegree :=
      ⟨p,(mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp,le_rfl⟩⟩
    exact ⟨(degreeLinearFlow n p.totalDegree (laguerreDegreeLinearMap n p.totalDegree d θ) q (t : ℝ)).val,
      fun y => hm y p.totalDegree q⟩
  have hνInt (p : MvPolynomial (Fin n) ℝ) : Integrable (fun y => eval y.val p)
      (K ∘ₘ ((P.restrict A).map (S.orderedState s))) :=
    integrable_polynomial_measure_comp n n K _ hi (S.orderedState_polynomial_integrable s A) hrep p
  obtain ⟨ε,M,hε,he,heM⟩ := S.exponential (s+t)
  have hExp : Integrable (fun y : orderedNonnegativeChamber n => Real.exp (ε*∑ i,y.val i))
      ((P.restrict A).map (S.orderedState (s+t))) := by
    apply (integrable_map_measure (by fun_prop) (S.measurable_orderedState (s+t)).aemeasurable).mpr
    have heq : (fun ω => Real.exp (ε*∑ i,(S.orderedState (s+t) ω).val i)) =ᵐ[P.restrict A]
        (fun ω => Real.exp (ε*∑ i,S.Y (s+t) ω i)) :=
      ae_restrict_of_ae ((S.orderedState_ae_eq (s+t)).mono fun ω h =>
        congrArg (fun y : Fin n → ℝ => Real.exp (ε*∑ i,y i)) h)
    exact (he (s+t) le_rfl).restrict.congr heq.symm
  apply orderedNonnegativeChamber_measure_eq_of_symmetric_moments_one_exp n _ _ ε hε hExp
  · intro k
    simpa only [eval_trace_power] using hνInt ((psum (Fin n) ℝ 1)^k)
  · intro p hp
    let q : symmetricDegreeSubmodule n p.totalDegree :=
      ⟨p,(mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp,le_rfl⟩⟩
    rw [S.orderedState_polynomial_integral]
    rw [(polynomial_measure_comp_integral K _ _ (hνInt p)).2]
    have heq (y : orderedNonnegativeChamber n) : (∫ z,eval z.val p ∂K y) =
      eval y.val (degreeLinearFlow n p.totalDegree (laguerreDegreeLinearMap n p.totalDegree d θ) q (t : ℝ)).val :=
      hm y p.totalDegree q
    simp_rw [heq]
    rw [S.orderedState_polynomial_integral]
    exact S.markov_moment s t A hA p.totalDegree q

lemma markov_law (S : LaguerreSourceSolution D d θ x)
    (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A) :
    (P.restrict A).map (S.orderedState (s+t)) =
      laguerreSourceTransitionKernel D d θ hd hθ t ∘ₘ
        ((P.restrict A).map (S.orderedState s)) :=
  S.markov_law_of_kernel_moments (laguerreSourceTransitionKernel D d θ hd hθ t) t
    (laguerreSourceTransitionKernel_polynomial_integrable D d θ hd hθ t)
    (laguerreSourceTransitionKernel_moment D d θ hd hθ t) s A hA

lemma markov_law_orderedMarginalRV (S : LaguerreSourceSolution D d θ x)
    (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A) :
    (P.restrict A).map (S.orderedMarginalRV (s+t)) =
      laguerreSourceTransitionKernel D d θ hd hθ t ∘ₘ
        ((P.restrict A).map (S.orderedMarginalRV s)) := by
  have hm (u : ℝ≥0) : (P.restrict A).map (S.orderedState u) =
      (P.restrict A).map (S.orderedMarginalRV u) :=
    Measure.map_congr (ae_restrict_of_ae (S.orderedState_ae_eq_orderedMarginalRV u))
  simpa only [hm] using S.markov_law hd hθ s t A hA

/-- The source transition probability identity for every Borel target set and
every event in the original past sigma algebra. -/
lemma markov_probability (S : LaguerreSourceSolution D d θ x)
    (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A)
    (C : Set (orderedNonnegativeChamber n)) (hC : MeasurableSet C) :
    P (A ∩ (S.orderedState (s+t)) ⁻¹' C) =
      ∫⁻ ω in A, laguerreSourceTransitionKernel D d θ hd hθ t
        (S.orderedState s ω) C ∂P := by
  have h := congrArg (fun μ : Measure (orderedNonnegativeChamber n) => μ C)
    (S.markov_law hd hθ s t A hA)
  rw [Measure.map_apply (S.measurable_orderedState (s+t)) hC,
    Measure.bind_apply hC (laguerreSourceTransitionKernel D d θ hd hθ t).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hC) (S.measurable_orderedState s),
    Measure.restrict_apply ((S.measurable_orderedState (s+t)) hC)] at h
  simpa only [inter_comm] using h

lemma markov_integral (S : LaguerreSourceSolution D d θ x)
    (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A)
    (f : orderedNonnegativeChamber n → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ y, ‖f y‖ ≤ C) :
    (∫ ω in A, f (S.orderedState (s+t) ω) ∂P) =
      ∫ ω in A, (∫ y, f y ∂laguerreSourceTransitionKernel D d θ hd hθ t
        (S.orderedState s ω)) ∂P := by
  have hi : Integrable f (laguerreSourceTransitionKernel D d θ hd hθ t ∘ₘ
      ((P.restrict A).map (S.orderedState s))) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hbound)
  calc
    _ = ∫ y, f y ∂(P.restrict A).map (S.orderedState (s+t)) :=
      (integral_map (S.measurable_orderedState (s+t)).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(laguerreSourceTransitionKernel D d θ hd hθ t ∘ₘ
        ((P.restrict A).map (S.orderedState s))) := by rw [S.markov_law hd hθ s t A hA]
    _ = ∫ z, (∫ y, f y ∂laguerreSourceTransitionKernel D d θ hd hθ t z)
        ∂(P.restrict A).map (S.orderedState s) :=
      (polynomial_measure_comp_integral (laguerreSourceTransitionKernel D d θ hd hθ t) _ f hi).2
    _ = _ := integral_map (S.measurable_orderedState s).aemeasurable
      hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable

/-- The usual conditional-expectation Markov identity for every bounded Borel
real test function, conditional on the original filtration. -/
lemma markov_condExp (S : LaguerreSourceSolution D d θ x)
    (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (s t : ℝ≥0) (f : orderedNonnegativeChamber n → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ y, ‖f y‖ ≤ C) :
    P[(fun ω => f (S.orderedState (s+t) ω)) | D.filtration s] =ᵐ[P]
      fun ω => ∫ y, f y ∂laguerreSourceTransitionKernel D d θ hd hθ t
        (S.orderedState s ω) := by
  let g : Ω → ℝ := fun ω => ∫ y, f y
    ∂laguerreSourceTransitionKernel D d θ hd hθ t (S.orderedState s ω)
  have hgm : StronglyMeasurable[D.filtration s] g :=
    hf.stronglyMeasurable.integral_kernel.comp_measurable (S.measurable_orderedState_past s)
  have hg : Integrable g P := by
    apply (integrable_const C).mono'
      (hgm.mono (D.filtration.le s)).aestronglyMeasurable
    apply Eventually.of_forall
    intro ω
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := laguerreSourceTransitionKernel D d θ hd hθ t
        (S.orderedState s ω)) (Eventually.of_forall hbound))
  have hfi : Integrable (fun ω => f (S.orderedState (s+t) ω)) P :=
    (integrable_const C).mono'
      (hf.comp (S.measurable_orderedState (s+t))).aestronglyMeasurable
      (Eventually.of_forall fun ω => hbound _)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (D.filtration.le s) hfi
    (fun A _ _ => hg.integrableOn)
    (fun A hA _ => (S.markov_integral hd hθ s t A hA f hf C hbound).symm)
    hgm.aestronglyMeasurable).symm

end LaguerreSourceSolution
end LaguerreGeneral.Internal
