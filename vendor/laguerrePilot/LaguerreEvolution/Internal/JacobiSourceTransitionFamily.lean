module

public import LaguerreEvolution.Internal.WeakStartJacobiSourceSDE
public import LaguerreEvolution.Internal.JacobiMomentFlow
public import LaguerreEvolution.Internal.OrderedProbabilityMomentEmbedding
public import LaguerreEvolution.Internal.DegreeFlowSemigroup
import Mathlib.Tactic

/-! Fixed-time probability laws of actual singular Jacobi solutions on a given
faithful Brownian basis. Selection is from the proved source SDE constructor.
No measurability of the selection in its initial point is assumed. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

/-- The original filtered Brownian inputs, including the cross-driver hypotheses. -/
structure JacobiSourceBrownianBasis (n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) where
  B : Fin n → ℝ≥0 → Ω → ℝ
  brownian : ∀ i, IsBrownianReal (B i) P
  filtration : Filtration ℝ≥0 ‹MeasurableSpace Ω›
  adapted : ∀ i, StronglyAdapted filtration (B i)
  independent : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance)
      (filtration s) P
  cross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P
  joint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance)
      (filtration s) P

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]

/-- The full source construction contract, including its actual own-integrand
terminal residuals and positive-time strict order. -/
structure JacobiSourceSolution (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (x : orderedUnitCube n) where
  Y : ℝ≥0 → Ω → Fin n → ℝ
  J : ℝ≥0 → Ω → Fin n → ℝ
  initial : Y 0 =ᵐ[P] fun _ => x.val
  adapted : StronglyAdapted D.filtration Y
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)
  ordered : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ orderedUnitCube n
  strict : ∀ᵐ ω ∂P, ∀ t, 0 < t → StrictMono (Y t ω)
  noise_adapted : StronglyAdapted D.filtration J
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => J t ω)
  noise_integral : ∀ i, Martingale (fun t ω => J t ω i) D.filtration P ∧
    (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
    ∀ S, ∃ H : predictableL2Closure D.filtration P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i) =ᵐ[P] itoTerminalIsometry
        (D.brownian i).toIsPreBrownianReal D.filtration (D.adapted i) (D.independent i) H
  drift_integrable : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
    (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t
  source_identity : ∀ᵐ ω ∂P, ∀ t i, Y t ω i = Y 0 ω i + J t ω i +
    ∫ r in Ioc (0 : ℝ) (t : ℝ), jacobiItoDrift n a b θ (Y r.toNNReal ω) i
  residual_integral : ∀ i S, ∃ H : predictableL2Closure D.filtration P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
    (fun ω => Y S ω i - Y 0 ω i -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (Y r.toNNReal ω) i) =ᵐ[P]
        itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration
          (D.adapted i) (D.independent i) H
  separated_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
    Function.Injective (Y r.toNNReal ω)

lemma nonempty_jacobiSourceSolution (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedUnitCube n) : Nonempty (JacobiSourceSolution D a b θ x) := by
  obtain ⟨Y,J,h0,hA,hc,ho,hs,hJA,hJc,hJI,hd,he,hI,hsep⟩ :=
    exists_weak_start_jacobi_source_sde n D.B D.brownian D.filtration D.adapted
      D.independent D.cross D.joint a b θ ha hb hθ x
  exact ⟨⟨Y,J,h0,hA,hc,ho,hs,hJA,hJc,hJI,hd,he,hI,hsep⟩⟩

/-- Selection only from the actual source SDE existence theorem. -/
noncomputable def selectedJacobiSourceSolution (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedUnitCube n) : JacobiSourceSolution D a b θ x :=
  Classical.choice (nonempty_jacobiSourceSolution D a b θ ha hb hθ x)

namespace JacobiSourceSolution

variable {D : JacobiSourceBrownianBasis n Ω P} {a b θ : ℝ} {x : orderedUnitCube n}

lemma aemeasurable (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0) :
    AEMeasurable (S.Y T) P :=
  ((S.adapted T).mono (D.filtration.le T)).measurable.aemeasurable

lemma exists_orderedMarginalRV (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0) :
    ∃ Z : Ω → orderedUnitCube n, Measurable Z ∧
      (fun ω => (Z ω).val) =ᵐ[P] S.Y T := by
  obtain ⟨g,hg,hr,he⟩ := (S.aemeasurable T).exists_ae_eq_range_subset
    (S.ordered.mono fun _ h => h T) ⟨x.val,x.property⟩
  exact ⟨fun ω => ⟨g ω, hr (mem_range_self ω)⟩, hg.subtype_mk, he.symm⟩

/-- A genuinely ordered-cube-valued measurable version of the fixed-time state.
Only values on a null set are repaired. -/
noncomputable def orderedMarginalRV (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0) :
    Ω → orderedUnitCube n := Classical.choose (S.exists_orderedMarginalRV T)

lemma measurable_orderedMarginalRV (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0) :
    Measurable (S.orderedMarginalRV T) :=
  (Classical.choose_spec (S.exists_orderedMarginalRV T)).1

lemma orderedMarginalRV_ae_eq (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0) :
    (fun ω => (S.orderedMarginalRV T ω).val) =ᵐ[P] S.Y T :=
  (Classical.choose_spec (S.exists_orderedMarginalRV T)).2

lemma ae_ordered_law (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0) :
    ∀ᵐ y ∂P.map (S.Y T), y ∈ orderedUnitCube n :=
  (ae_map_iff (S.aemeasurable T) (isClosed_orderedUnitCube n).measurableSet).mpr
    (S.ordered.mono fun _ h => h T)

/-- The actual source marginal, restricted to its proved ordered-cube support. -/
noncomputable def law (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0) :
    ProbabilityMeasure (orderedUnitCube n) :=
  ⟨(P.map (S.Y T)).comap Subtype.val, by
    apply (MeasurableEmbedding.subtype_coe (isClosed_orderedUnitCube n).measurableSet).isProbabilityMeasure_comap
    simpa only [Subtype.range_coe] using S.ae_ordered_law T⟩

lemma law_map (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0) :
    (S.law T : Measure (orderedUnitCube n)).map Subtype.val = P.map (S.Y T) := by
  change ((P.map (S.Y T)).comap Subtype.val).map Subtype.val = _
  rw [map_comap_subtype_coe (isClosed_orderedUnitCube n).measurableSet,
    Measure.restrict_eq_self_of_ae_mem (S.ae_ordered_law T)]

lemma law_eq_map_orderedMarginalRV (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0) :
    (S.law T : Measure (orderedUnitCube n)) = P.map (S.orderedMarginalRV T) := by
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_orderedUnitCube n).measurableSet).map_injective
  rw [S.law_map, Measure.map_map measurable_subtype_coe (S.measurable_orderedMarginalRV T)]
  exact Measure.map_congr (S.orderedMarginalRV_ae_eq T).symm

lemma law_integral (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0)
    (p : MvPolynomial (Fin n) ℝ) :
    (∫ y, MvPolynomial.eval y.val p ∂(S.law T : Measure (orderedUnitCube n))) =
      ∫ ω, MvPolynomial.eval (S.Y T ω) p ∂P := by
  change (∫ y : orderedUnitCube n, MvPolynomial.eval y.val p
    ∂(P.map (S.Y T)).comap Subtype.val) = _
  rw [integral_subtype_comap (isClosed_orderedUnitCube n).measurableSet
      (fun y => MvPolynomial.eval y p),
    Measure.restrict_eq_self_of_ae_mem (S.ae_ordered_law T)]
  exact integral_map (S.aemeasurable T) p.continuous_eval.aestronglyMeasurable

lemma law_moment (S : JacobiSourceSolution D a b θ x) (T : ℝ≥0)
    (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y, MvPolynomial.eval y.val p.val ∂(S.law T : Measure (orderedUnitCube n))) =
      MvPolynomial.eval x.val
        (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)).val := by
  rw [S.law_integral]
  rw [jacobi_degree_moments_eq_flow n a b θ D.B D.brownian D.filtration D.adapted
    D.independent D.cross D.joint S.Y S.adapted S.continuous
    (S.ordered.mono fun _ h t => (h t).2) S.drift_integrable S.residual_integral
    S.separated_ae k p T]
  rw [integral_congr_ae (S.initial.mono fun _ h => congrArg
    (fun z => MvPolynomial.eval z
      (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)).val) h)]
  simp

/-- The marginal law is determined by the source equation, independently of
the solution and of the original filtered Brownian probability space. -/
lemma law_eq {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {E : JacobiSourceBrownianBasis n Ξ Q}
    (S : JacobiSourceSolution D a b θ x) (R : JacobiSourceSolution E a b θ x)
    (T : ℝ≥0) : S.law T = R.law T := by
  apply orderedProbabilityMomentMap_injective n
  funext p
  let q : symmetricDegreeSubmodule n p.val.totalDegree :=
    ⟨p.val, (mem_symmetricDegreeSubmodule n p.val.totalDegree p.val).mpr ⟨p.property, le_rfl⟩⟩
  exact (S.law_moment T _ q).trans (R.law_moment T _ q).symm

lemma law_zero (S : JacobiSourceSolution D a b θ x) :
    (S.law 0 : Measure (orderedUnitCube n)) = Measure.dirac x := by
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_orderedUnitCube n).measurableSet).map_injective
  rw [S.law_map, Measure.map_congr S.initial]
  simp

end JacobiSourceSolution

/-- The family consists of actual source SDE marginals for every initial state. -/
noncomputable def jacobiSourceTransitionFamily (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedUnitCube n) : ProbabilityMeasure (orderedUnitCube n) :=
  (selectedJacobiSourceSolution D a b θ ha hb hθ x).law T

lemma jacobiSourceTransitionFamily_moment (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedUnitCube n) (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y, MvPolynomial.eval y.val p.val
      ∂(jacobiSourceTransitionFamily D a b θ ha hb hθ T x : Measure (orderedUnitCube n))) =
      MvPolynomial.eval x.val
        (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)).val :=
  (selectedJacobiSourceSolution D a b θ ha hb hθ x).law_moment T k p

lemma jacobiSourceTransitionFamily_eq_law (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedUnitCube n)
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {E : JacobiSourceBrownianBasis n Ξ Q} (S : JacobiSourceSolution E a b θ x) :
    jacobiSourceTransitionFamily D a b θ ha hb hθ T x = S.law T :=
  (selectedJacobiSourceSolution D a b θ ha hb hθ x).law_eq S T

lemma jacobiSourceTransitionFamily_basis_independent
    (D : JacobiSourceBrownianBasis n Ω P)
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    (E : JacobiSourceBrownianBasis n Ξ Q)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedUnitCube n) :
    jacobiSourceTransitionFamily D a b θ ha hb hθ T x =
      jacobiSourceTransitionFamily E a b θ ha hb hθ T x :=
  jacobiSourceTransitionFamily_eq_law D a b θ ha hb hθ T x
    (selectedJacobiSourceSolution E a b θ ha hb hθ x)

lemma jacobiSourceTransitionFamily_zero (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedUnitCube n) :
    (jacobiSourceTransitionFamily D a b θ ha hb hθ 0 x : Measure (orderedUnitCube n)) =
      Measure.dirac x :=
  (selectedJacobiSourceSolution D a b θ ha hb hθ x).law_zero

/-- Compact symmetric-moment determinacy uniquely characterizes the constructed
source law; the moments here are proved outputs of actual source solutions. -/
lemma eq_jacobiSourceTransitionFamily_of_moments (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedUnitCube n) (μ : ProbabilityMeasure (orderedUnitCube n))
    (hμ : ∀ k (p : symmetricDegreeSubmodule n k),
      (∫ y, MvPolynomial.eval y.val p.val ∂(μ : Measure (orderedUnitCube n))) =
        MvPolynomial.eval x.val
          (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)).val) :
    μ = jacobiSourceTransitionFamily D a b θ ha hb hθ T x := by
  apply orderedProbabilityMomentMap_injective n
  funext p
  let q : symmetricDegreeSubmodule n p.val.totalDegree :=
    ⟨p.val, (mem_symmetricDegreeSubmodule n p.val.totalDegree p.val).mpr ⟨p.property, le_rfl⟩⟩
  exact (hμ _ q).trans (jacobiSourceTransitionFamily_moment D a b θ ha hb hθ T x _ q).symm

/-- Joint weak continuity follows from actual polynomial moments and compact
moment determinacy, without a jointly measurable selection of sample paths. -/
lemma continuous_jacobiSourceTransitionFamily (D : JacobiSourceBrownianBasis n Ω P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) :
    Continuous (fun z : ℝ≥0 × orderedUnitCube n =>
      jacobiSourceTransitionFamily D a b θ ha hb hθ z.1 z.2) := by
  apply (orderedProbabilityMomentMap_isClosedEmbedding n).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro p
  let q : symmetricDegreeSubmodule n p.val.totalDegree :=
    ⟨p.val, (mem_symmetricDegreeSubmodule n p.val.totalDegree p.val).mpr ⟨p.property, le_rfl⟩⟩
  have hc := continuous_degreeLinearFlow_evaluation n p.val.totalDegree
    (jacobiDegreeLinearMap n p.val.totalDegree a b θ) q
  have hz : Continuous (fun z : ℝ≥0 × orderedUnitCube n => ((z.1 : ℝ),z.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  exact (hc.comp hz).congr fun z =>
    (jacobiSourceTransitionFamily_moment D a b θ ha hb hθ z.1 z.2 _ q).symm

end LaguerreGeneral.Internal
