module

public import LaguerreEvolution.Internal.JacobiSourceTransitionFamily
public import LaguerreEvolution.Internal.LaguerreMomentFlow
public import LaguerreEvolution.Internal.OrderedNonnegativeMomentDeterminacy
import Mathlib.Tactic

/-! Actual unbounded Laguerre source marginal laws and uniqueness from the
source SDE, its produced exponential trace moments, and polynomial Itô. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

abbrev SourceBrownianBasis := JacobiSourceBrownianBasis

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

structure LaguerreSourceSolution (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (x : orderedNonnegativeChamber n) where
  Y : ℝ≥0 → Ω → Fin n → ℝ
  initial : Y 0 =ᵐ[P] fun _ => x.val
  adapted : StronglyAdapted D.filtration Y
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)
  ordered : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ orderedNonnegativeChamber n
  drift_integrable : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
    (fun r : ℝ => laguerreItoDrift n d θ (Y r.toNNReal ω) i) volume s t
  residual_integral : ∀ i S, ∃ H : predictableL2Closure D.filtration P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) S ∧
    (fun ω => Y S ω i-Y 0 ω i-
      ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreItoDrift n d θ (Y r.toNNReal ω) i) =ᵐ[P]
        itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration
          (D.adapted i) (D.independent i) H
  separated_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
    Function.Injective (Y r.toNNReal ω)
  exponential : HasUniformExponentialTraceMoments n P Y

namespace LaguerreSourceSolution

variable {D : SourceBrownianBasis n Ω P} {d θ : ℝ} {x : orderedNonnegativeChamber n}

lemma aemeasurable (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0) :
    AEMeasurable (S.Y T) P :=
  ((S.adapted T).mono (D.filtration.le T)).measurable.aemeasurable

lemma exists_orderedMarginalRV (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0) :
    ∃ Z : Ω → orderedNonnegativeChamber n, Measurable Z ∧
      (fun ω => (Z ω).val) =ᵐ[P] S.Y T := by
  obtain ⟨g,hg,hr,he⟩ := (S.aemeasurable T).exists_ae_eq_range_subset
    (S.ordered.mono fun _ h => h T) ⟨x.val,x.property⟩
  exact ⟨fun ω => ⟨g ω, hr (mem_range_self ω)⟩, hg.subtype_mk, he.symm⟩

/-- A genuinely ordered-chamber-valued measurable version of the fixed-time state.
Only values on a null set are repaired. -/
noncomputable def orderedMarginalRV (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0) :
    Ω → orderedNonnegativeChamber n := Classical.choose (S.exists_orderedMarginalRV T)

lemma measurable_orderedMarginalRV (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0) :
    Measurable (S.orderedMarginalRV T) :=
  (Classical.choose_spec (S.exists_orderedMarginalRV T)).1

lemma orderedMarginalRV_ae_eq (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0) :
    (fun ω => (S.orderedMarginalRV T ω).val) =ᵐ[P] S.Y T :=
  (Classical.choose_spec (S.exists_orderedMarginalRV T)).2

lemma ae_ordered_law (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0) :
    ∀ᵐ y ∂P.map (S.Y T), y ∈ orderedNonnegativeChamber n :=
  (ae_map_iff (S.aemeasurable T) (isClosed_orderedNonnegativeChamber n).measurableSet).mpr
    (S.ordered.mono fun _ h => h T)

/-- The actual source marginal, restricted to its proved ordered-chamber support. -/
noncomputable def law (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0) :
    ProbabilityMeasure (orderedNonnegativeChamber n) :=
  ⟨(P.map (S.Y T)).comap Subtype.val, by
    apply (MeasurableEmbedding.subtype_coe (isClosed_orderedNonnegativeChamber n).measurableSet).isProbabilityMeasure_comap
    simpa only [Subtype.range_coe] using S.ae_ordered_law T⟩

lemma law_map (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0) :
    (S.law T : Measure (orderedNonnegativeChamber n)).map Subtype.val = P.map (S.Y T) := by
  change ((P.map (S.Y T)).comap Subtype.val).map Subtype.val = _
  rw [map_comap_subtype_coe (isClosed_orderedNonnegativeChamber n).measurableSet,
    Measure.restrict_eq_self_of_ae_mem (S.ae_ordered_law T)]

lemma law_eq_map_orderedMarginalRV (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0) :
    (S.law T : Measure (orderedNonnegativeChamber n)) = P.map (S.orderedMarginalRV T) := by
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_orderedNonnegativeChamber n).measurableSet).map_injective
  rw [S.law_map, Measure.map_map measurable_subtype_coe (S.measurable_orderedMarginalRV T)]
  exact Measure.map_congr (S.orderedMarginalRV_ae_eq T).symm

lemma law_integral (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0)
    (p : MvPolynomial (Fin n) ℝ) :
    (∫ y, MvPolynomial.eval y.val p ∂(S.law T : Measure (orderedNonnegativeChamber n))) =
      ∫ ω, MvPolynomial.eval (S.Y T ω) p ∂P := by
  change (∫ y : orderedNonnegativeChamber n, MvPolynomial.eval y.val p
    ∂(P.map (S.Y T)).comap Subtype.val) = _
  rw [integral_subtype_comap (isClosed_orderedNonnegativeChamber n).measurableSet
      (fun y => MvPolynomial.eval y p),
    Measure.restrict_eq_self_of_ae_mem (S.ae_ordered_law T)]
  exact integral_map (S.aemeasurable T) p.continuous_eval.aestronglyMeasurable

lemma law_moment (S : LaguerreSourceSolution D d θ x) (T : ℝ≥0)
    (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y, MvPolynomial.eval y.val p.val ∂(S.law T : Measure (orderedNonnegativeChamber n))) =
      MvPolynomial.eval x.val
        (degreeLinearFlow n k (laguerreDegreeLinearMap n k d θ) p (T : ℝ)).val := by
  rw [S.law_integral]
  rw [laguerre_degree_moments_eq_flow_of_exponential_trace n d θ D.B D.brownian D.filtration D.adapted
    D.independent D.cross D.joint S.Y S.adapted S.continuous
    (S.ordered.mono fun _ h t => (h t).2) S.drift_integrable S.residual_integral
    S.separated_ae S.exponential k p T]
  rw [integral_congr_ae (S.initial.mono fun _ h => congrArg
    (fun z => MvPolynomial.eval z
      (degreeLinearFlow n k (laguerreDegreeLinearMap n k d θ) p (T : ℝ)).val) h)]
  simp

lemma polynomial_integrable (S : LaguerreSourceSolution D d θ x)
    (T : ℝ≥0) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun ω => MvPolynomial.eval (S.Y T ω) p) P := by
  obtain ⟨ε,M,hε,he,hm⟩ := S.exponential T
  exact integrable_polynomial_comp_of_exp_trace P n (S.Y T) (S.aemeasurable T)
    (S.ordered.mono fun ω ho => (ho T).2) ε hε (he T le_rfl) p

lemma polynomial_product_integrable (S : LaguerreSourceSolution D d θ x)
    (T : ℝ≥0) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun z : ℝ × Ω => MvPolynomial.eval (S.Y z.1.toNNReal z.2) p)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P) := by
  obtain ⟨ε,M,hε,he,hm⟩ := S.exponential T
  exact integrable_polynomial_finite_horizon P n S.Y
    (fun t => ((S.adapted t).mono (D.filtration.le t)).aestronglyMeasurable)
    S.continuous (S.ordered.mono fun ω ho t => (ho t).2) T ε M hε he hm p

lemma polynomial_energy (S : LaguerreSourceSolution D d θ x)
    (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (T : ℝ≥0) :
    Integrable (fun z => horizonIntegrand (fun t ω =>
      MvPolynomial.eval (S.Y t ω) (MvPolynomial.pderiv i p)*laguerreItoDiffusion (S.Y t ω i)) T z^2)
        (volume.prod P) := by
  obtain ⟨ε,M,hε,he,hm⟩ := S.exponential T
  exact laguerre_polynomial_noise_horizon_energy P n S.Y
    (fun t => ((S.adapted t).mono (D.filtration.le t)).aestronglyMeasurable)
    S.continuous (S.ordered.mono fun ω ho t => (ho t).2) T ε M hε he hm p i

/-- The marginal law is determined by the source equation, independently of
the solution and of the original filtered Brownian probability space. -/
lemma law_eq {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {E : SourceBrownianBasis n Ξ Q}
    (S : LaguerreSourceSolution D d θ x) (R : LaguerreSourceSolution E d θ x)
    (T : ℝ≥0) : S.law T = R.law T := by
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_orderedNonnegativeChamber n).measurableSet).map_injective
  rw [S.law_map,R.law_map]
  obtain ⟨ε,M,hε,hSE,hSM⟩ := S.exponential T
  obtain ⟨δ,N,hδ,hRE,hRM⟩ := R.exponential T
  apply map_eq_of_ae_orderedNonnegative_symmetric_moments_exp P Q n
    (S.Y T) (R.Y T) (S.aemeasurable T) (R.aemeasurable T)
    (S.ordered.mono fun _ h => h T) (R.ordered.mono fun _ h => h T)
    ε δ hε hδ (hSE T le_rfl) (hRE T le_rfl)
  intro p hp
  let q : symmetricDegreeSubmodule n p.totalDegree :=
    ⟨p,(mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp,le_rfl⟩⟩
  have hS := S.law_moment T _ q
  have hR := R.law_moment T _ q
  rw [S.law_integral] at hS
  rw [R.law_integral] at hR
  exact hS.trans hR.symm

lemma law_zero (S : LaguerreSourceSolution D d θ x) :
    (S.law 0 : Measure (orderedNonnegativeChamber n)) = Measure.dirac x := by
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_orderedNonnegativeChamber n).measurableSet).map_injective
  rw [S.law_map, Measure.map_congr S.initial]
  simp

end LaguerreSourceSolution
end LaguerreGeneral.Internal
