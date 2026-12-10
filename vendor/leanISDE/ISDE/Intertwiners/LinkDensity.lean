import ISDE.Intertwiners.BoundaryFeller
import ISDE.Intertwiners.C0Dual
import ISDE.Intertwiners.FiniteLinkEscape
import ISDE.Intertwiners.PositiveBoundary
import ISDE.Intertwiners.PositiveEscape
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! The dense span of the level-link tests in Lemma 2.4 of
arXiv:2408.00717v2. The probability-boundary identification separates
finite positive measures after normalizing their common mass. -/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal ProbabilityTheory ZeroAtInfty Topology

namespace ISDE.ProbabilityBoundary

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] {S : Type*} [MeasurableSpace S]
  {L : ∀ n, Kernel (E (n+1)) (E n)} (B : ProbabilityBoundary L S)

theorem finiteMeasure_ext {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n, B.link n ∘ₘ μ = B.link n ∘ₘ ν) : μ = ν := by
  letI := B.link_markov 0
  have hm := congrArg (fun m : Measure (E 0) => m univ) (h 0)
  rw [Measure.comp_apply_univ, Measure.comp_apply_univ] at hm
  by_cases hμ : μ univ = 0
  · exact (Measure.measure_univ_eq_zero.mp hμ).trans (Measure.measure_univ_eq_zero.mp
      (hm.symm.trans hμ)).symm
  let c := μ univ
  have hct : c ≠ ⊤ := measure_ne_top _ _
  have hμ₁ : IsProbabilityMeasure (c⁻¹ • μ) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hμ hct⟩
  have hν₁ : IsProbabilityMeasure (c⁻¹ • ν) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, ← hm]
        exact ENNReal.inv_mul_cancel hμ hct⟩
  have he : (⟨c⁻¹ • μ, hμ₁⟩ : ProbabilityMeasure S) = ⟨c⁻¹ • ν, hν₁⟩ := by
    apply B.probabilityMeasure_ext
    intro n
    change B.link n ∘ₘ (c⁻¹ • μ) = B.link n ∘ₘ (c⁻¹ • ν)
    rw [Measure.comp_smul, Measure.comp_smul, h]
  have hc := congrArg (fun m : ProbabilityMeasure S => c • (m : Measure S)) he
  change c • (c⁻¹ • μ) = c • (c⁻¹ • ν) at hc
  have hcc : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel hμ hct
  simpa only [smul_smul, hcc, one_smul] using hc

variable [∀ n, TopologicalSpace (E n)] [∀ n, BorelSpace (E n)]
  [∀ n, PolishSpace (E n)] [∀ n, LocallyCompactSpace (E n)]
  [TopologicalSpace S] [BorelSpace S] [T2Space S]
  [LocallyCompactSpace S] [SigmaCompactSpace S]

private theorem integral_link_measure_comp (hL : ∀ n, PreservesC0 (B.link n))
    (n : ℕ) (g : C₀(E n, ℝ)) (μ : Measure S) [IsFiniteMeasure μ] :
    (∫ x, B.linkOperator hL n g x ∂μ) = ∫ y, g y ∂B.link n ∘ₘ μ := by
  letI := B.link_markov n
  exact integral_c0Kernel_measure_comp (B.link n) (hL n) μ g

private theorem dual_eq_zero_of_annihilates (hL : ∀ n, PreservesC0 (B.link n))
    (Ψ : C₀(S, ℝ) →L[ℝ] ℝ) (hΨ : ∀ f ∈ B.linkTests hL, Ψ f = 0) : Ψ = 0 := by
  obtain ⟨μ, ν, hμ, hν, rμ, rν, hrepr⟩ := exists_finite_regular_integral_sub Ψ
  have hMarginal (n : ℕ) : B.link n ∘ₘ μ = B.link n ∘ₘ ν := by
    letI := B.link_markov n
    apply measure_ext_of_integral_c0
    intro g
    have hg := hΨ (B.linkOperator hL n g) ⟨n, g, rfl⟩
    rw [hrepr, integral_link_measure_comp, integral_link_measure_comp] at hg
    exact sub_eq_zero.mp hg
  have heq := B.finiteMeasure_ext hMarginal
  ext f
  rw [hrepr, heq, sub_self, ContinuousLinearMap.zero_apply]

/-- The linked finite-level tests span a dense subspace of the boundary
vanishing-at-infinity functions. This uses only the Borel probability
boundary and the link `C₀` mapping properties. -/
theorem dense_linkTests (hL : ∀ n, PreservesC0 (B.link n)) :
    Dense (Submodule.span ℝ (B.linkTests hL) : Set C₀(S, ℝ)) := by
  let D := Submodule.span ℝ (B.linkTests hL)
  let Q := D.topologicalClosure
  by_contra h
  obtain ⟨f, hf⟩ : ∃ f, f ∉ (Q : Set C₀(S, ℝ)) := by
    change ¬ ∀ f, f ∈ closure (D : Set C₀(S, ℝ)) at h
    change ∃ f, f ∉ closure (D : Set C₀(S, ℝ))
    simpa only [not_forall] using h
  letI : IsClosed (Q : Set C₀(S, ℝ)) := D.isClosed_topologicalClosure
  have hne : ‖Q.mkQL f‖ ≠ 0 := by
    intro hnorm
    have hzero : ‖(f : C₀(S, ℝ) ⧸ Q.toAddSubgroup)‖ = 0 ↔ f ∈ Q.toAddSubgroup :=
      QuotientAddGroup.norm_mk_eq_zero
    exact hf (hzero.mp hnorm)
  obtain ⟨F, _, hF⟩ := exists_dual_vector ℝ (Q.mkQL f) hne
  let Ψ := F.comp Q.mkQL
  have hz : Ψ = 0 := by
    apply B.dual_eq_zero_of_annihilates hL
    intro g hg
    have hgD : g ∈ D := Submodule.subset_span hg
    have hgQ : g ∈ Q := D.le_topologicalClosure hgD
    change F (Q.mkQL g) = 0
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (p := Q)).mpr hgQ, map_zero]
  have hzero : F (Q.mkQL f) = 0 := congrArg (fun G : C₀(S, ℝ) →L[ℝ] ℝ => G f) hz
  exact hne (hF.symm.trans hzero)

end ISDE.ProbabilityBoundary

namespace ISDE

/-- Lemma 2.4 for the actual positive orbital probability boundary. -/
theorem dense_positiveBoundaryLinkTests :
    Dense (Submodule.span ℝ
      (positiveOrbitalProbabilityBoundary.linkTests preservesC0_positiveBoundaryLink) :
      Set C₀(OmegaPlus, ℝ)) :=
  positiveOrbitalProbabilityBoundary.dense_linkTests preservesC0_positiveBoundaryLink

end ISDE
