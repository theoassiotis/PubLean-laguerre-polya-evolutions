module

public import MatrixBougerol.ForcingPolynomialMomentsExtension
public import MatrixBougerol.JointNoiseEmbedding

/-! Zero extension of actual linear-input canonical SDEs into the common
independent W/B driver family. No moments or covariance conclusion is
supplied as a premise. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.LinearQuadraticLift
open MatrixBougerol.JointNoiseEmbedding MatrixBougerol.ContinuousMatrixItoProduct

namespace MatrixBougerol.ForcingPolynomialMoments

variable {η ι α Ω : Type*} [Fintype η] [Fintype ι] [Fintype α]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- An actual linear map, set to zero outside its driving block. -/
noncomputable def taggedLinear (tag : Bool)
    (S : α → (η → ℝ) →L[ℝ] (ι → ℝ)) (p : Bool × α) : (η → ℝ) →L[ℝ] (ι → ℝ) :=
  if p.1=tag then S p.2 else 0

omit [Fintype η] [Fintype ι] in
/-- The genuine common-family SDE for a linear coefficient originally
integrated against just one block. -/
theorem tagged_linear_sde
    (B : (Bool × α) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (tag : Bool) (S : α → (η → ℝ) →L[ℝ] (ι → ℝ))
    (Q : ℝ≥0 → Ω → η → ℝ) (F a : ℝ≥0 → Ω → ι → ℝ)
    (hQa : StronglyAdapted ℱ Q) (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hFI : ∀ i T, (fun ω => F T ω i-F 0 ω i-
      ∫ r in Ioc (0:ℝ) (T:ℝ), a r.toNNReal ω i) =ᵐ[P] fun ω =>
      ∑ u, continuousLocalIto (hB (tag,u)) ℱ (hBa (tag,u)) (hind (tag,u))
        (fun t ω => S u (Q t ω) i)
        (fun t => ((continuous_apply i).comp (S u).continuous).comp_stronglyMeasurable (hQa t))
        (hQc.mono fun _ hc => ((continuous_apply i).comp (S u).continuous).comp hc) T ω) :
    ∀ i T, (fun ω => F T ω i-F 0 ω i-
      ∫ r in Ioc (0:ℝ) (T:ℝ), a r.toNNReal ω i) =ᵐ[P] fun ω =>
      ∑ p, continuousLocalIto (hB p) ℱ (hBa p) (hind p)
        (fun t ω => taggedLinear tag S p (Q t ω) i)
        (fun t => ((continuous_apply i).comp (taggedLinear tag S p).continuous).comp_stronglyMeasurable (hQa t))
        (hQc.mono fun _ hc => ((continuous_apply i).comp (taggedLinear tag S p).continuous).comp hc) T ω := by
  intro i T
  let K := fun u t ω => S u (Q t ω) i
  have hKa u : StronglyAdapted ℱ (K u) := fun t =>
    ((continuous_apply i).comp (S u).continuous).comp_stronglyMeasurable (hQa t)
  have hKc u : ∀ᵐ ω ∂P, Continuous (fun t => K u t ω) :=
    hQc.mono fun _ hc => ((continuous_apply i).comp (S u).continuous).comp hc
  have h := tagged_sde B hB ℱ hBa hind tag K hKa hKc
    (fun t ω => F t ω i) (fun t ω => a t ω i) (hFI i) T
  apply h.trans
  apply Eventually.of_forall
  intro ω
  apply Finset.sum_congr rfl
  intro p _
  have he : taggedCoeff tag K p = fun t ω => taggedLinear tag S p (Q t ω) i := by
    funext t ω
    by_cases hp : p.1=tag <;> simp only [taggedCoeff,taggedLinear,hp,ite_true,ite_false,K]
    rfl
  exact congrFun (congrFun (continuousLocalIto_eq_of_integrand_eq (hB p) ℱ (hBa p) (hind p)
    _ _ _ _ _ _ he) T) ω

end MatrixBougerol.ForcingPolynomialMoments
