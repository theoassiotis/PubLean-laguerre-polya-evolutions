module

public import MatrixBougerol.LinearQuadraticLiftCoefficients
public import MatrixBougerol.ContinuousFiniteDriverItoProduct
public import MatrixBougerol.ContinuousMatrixItoProduct

/-! The actual quadratic tensor of a homogeneous linear SDE solves the
explicit lifted homogeneous linear SDE, with no moment assumptions. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousFiniteDriverItoProduct MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousLocalItoLinearity MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ContinuousMatrixItoProduct

namespace MatrixBougerol.LinearQuadraticLift

variable {ι α Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

omit [Fintype ι] [DecidableEq ι] in
lemma linearCoordinate_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (X : ℝ≥0 → Ω → ι → ℝ)
    (hXa : StronglyAdapted ℱ X) (i : ι) :
    StronglyAdapted ℱ (fun t ω => L (X t ω) i) :=
  fun t => (continuous_apply i).comp_stronglyMeasurable (L.continuous.comp_stronglyMeasurable (hXa t))

omit [Fintype ι] [DecidableEq ι] in
lemma linearCoordinate_continuous (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (X : ℝ≥0 → Ω → ι → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (i : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => L (X t ω) i) :=
  hXc.mono fun _ hx => (continuous_apply i).comp (L.continuous.comp hx)

omit [Fintype ι] [DecidableEq ι] in
lemma quadraticProcess_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (fun t ω => quadraticLift (X t ω)) :=
  fun t => continuous_quadraticLift.comp_stronglyMeasurable (hXa t)

omit [Fintype ι] [DecidableEq ι] in
lemma quadraticProcess_continuous (X : ℝ≥0 → Ω → ι → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => quadraticLift (X t ω)) :=
  hXc.mono fun _ hx => continuous_quadraticLift.comp hx

/-- Exact finite deterministic additivity of the actual canonical integral. -/
theorem canonical_integral_add [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (F G : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F) (hGa : StronglyAdapted ℱ G)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto hB ℱ hBa hind (fun t ω => F t ω+G t ω)
        (fun t => (hFa t).add (hGa t)) ((hFc.and hGc).mono fun _ h => h.1.add h.2) T ω =
      continuousLocalIto hB ℱ hBa hind F hFa hFc T ω+
        continuousLocalIto hB ℱ hBa hind G hGa hGc T ω := by
  let K := fun b : Bool => if b then F else G
  have hKa b : StronglyAdapted ℱ (K b) := by cases b <;> assumption
  have hKc b : ∀ᵐ ω ∂P, Continuous (fun t => K b t ω) := by cases b <;> assumption
  have he : finiteLinearProcess (fun _ : Bool => (1:ℝ)) K = fun t ω => F t ω+G t ω := by
    funext t ω
    simp [finiteLinearProcess,K]
  have hi := continuousLocalIto_eq_of_integrand_eq hB ℱ hBa hind
    (finiteLinearProcess (fun _ : Bool => (1:ℝ)) K) (fun t ω => F t ω+G t ω)
    (finiteLinearProcess_adapted ℱ _ K hKa) (fun t => (hFa t).add (hGa t))
    (finiteLinearProcess_continuous _ K hKc) ((hFc.and hGc).mono fun _ h => h.1.add h.2) he
  have h := continuousLocalIto_finite_linear hB ℱ hBa hind (fun _ : Bool => (1:ℝ)) K hKa hKc
  rw [hi] at h
  simpa only [Fintype.sum_bool,K,Bool.false_eq_true,ite_true,ite_false,one_mul] using h

/-- Actual closed quadratic-lift SDE. All coefficients are produced linear
maps, and all stochastic integrals remain the canonical local integrals. -/
theorem quadratic_lift_sde [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a c, a ≠ c → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B c t ω-B c s ω) P)
    (hjoint : ∀ a c, a ≠ c → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω-B a s ω,B c t ω-B c s ω)) inferInstance) (ℱ s) P)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (S : α → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (X : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXI : ∀ i T, (fun ω => X T ω i-X 0 ω i-
      ∫ r in Ioc (0:ℝ) (T:ℝ), A (X r.toNNReal ω) i) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => S a (X t ω) i)
        (linearCoordinate_adapted ℱ (S a) X hXa i) (linearCoordinate_continuous (S a) X hXc i) T ω) :
    ∀ p T, (fun ω => quadraticLift (X T ω) p-quadraticLift (X 0 ω) p-
      ∫ r in Ioc (0:ℝ) (T:ℝ), liftDrift A S (quadraticLift (X r.toNNReal ω)) p) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => liftDiffusion S a (quadraticLift (X t ω)) p)
        (linearCoordinate_adapted ℱ (liftDiffusion S a) _ (quadraticProcess_adapted ℱ X hXa) p)
        (linearCoordinate_continuous (liftDiffusion S a) _ (quadraticProcess_continuous X hXc) p) T ω := by
  intro p T
  let Xi := fun t ω => X t ω p.1
  let Xj := fun t ω => X t ω p.2
  have hia : StronglyAdapted ℱ Xi := fun t => (continuous_apply p.1).comp_stronglyMeasurable (hXa t)
  have hja : StronglyAdapted ℱ Xj := fun t => (continuous_apply p.2).comp_stronglyMeasurable (hXa t)
  have hic := hXc.mono fun _ hx => (continuous_apply p.1).comp hx
  have hjc := hXc.mono fun _ hx => (continuous_apply p.2).comp hx
  have ha i : ∀ᵐ ω ∂P, ∀ u v, IntervalIntegrable (fun r : ℝ => A (X r.toNNReal ω) i) volume u v :=
    (linearCoordinate_continuous A X hXc i).mono fun _ hx u v =>
      (hx.comp continuous_real_toNNReal).intervalIntegrable u v
  have hp := continuous_finite_driver_product_ito B hB ℱ hBa hind hcross hjoint Xi Xj
    (fun t ω => A (X t ω) p.1) (fun t ω => A (X t ω) p.2)
    hia hja hic hjc (ha p.1) (ha p.2)
    (fun a t ω => S a (X t ω) p.1) (fun a t ω => S a (X t ω) p.2)
    (fun a => linearCoordinate_adapted ℱ (S a) X hXa p.1)
    (fun a => linearCoordinate_adapted ℱ (S a) X hXa p.2)
    (fun a => linearCoordinate_continuous (S a) X hXc p.1)
    (fun a => linearCoordinate_continuous (S a) X hXc p.2) (hXI p.1) (hXI p.2)
  have hlin a := canonical_integral_add (hB a) ℱ (hBa a) (hind a)
    (fun t ω => Xi t ω*S a (X t ω) p.2) (fun t ω => Xj t ω*S a (X t ω) p.1)
    (fun t => (hia t).mul (linearCoordinate_adapted ℱ (S a) X hXa p.2 t))
    (fun t => (hja t).mul (linearCoordinate_adapted ℱ (S a) X hXa p.1 t))
    ((hic.and (linearCoordinate_continuous (S a) X hXc p.2)).mono fun _ h => h.1.mul h.2)
    ((hjc.and (linearCoordinate_continuous (S a) X hXc p.1)).mono fun _ h => h.1.mul h.2)
  have hInt a : continuousLocalIto (hB a) ℱ (hBa a) (hind a)
      (fun t ω => liftDiffusion S a (quadraticLift (X t ω)) p)
      (linearCoordinate_adapted ℱ (liftDiffusion S a) _ (quadraticProcess_adapted ℱ X hXa) p)
      (linearCoordinate_continuous (liftDiffusion S a) _ (quadraticProcess_continuous X hXc) p) =
      continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => Xi t ω*S a (X t ω) p.2+Xj t ω*S a (X t ω) p.1)
        (fun t => ((hia t).mul (linearCoordinate_adapted ℱ (S a) X hXa p.2 t)).add
          ((hja t).mul (linearCoordinate_adapted ℱ (S a) X hXa p.1 t)))
        ((((hic.and (linearCoordinate_continuous (S a) X hXc p.2)).mono fun _ h => h.1.mul h.2).and
          ((hjc.and (linearCoordinate_continuous (S a) X hXc p.1)).mono fun _ h => h.1.mul h.2)).mono
          fun _ h => h.1.add h.2) :=
    continuousLocalIto_eq_of_integrand_eq (hB a) ℱ (hBa a) (hind a) _ _ _ _ _ _
      (funext fun t => funext fun ω => liftDiffusion_quadraticLift S a (X t ω) p)
  filter_upwards [hp,ae_all_iff.mpr hlin] with ω hp hl
  have he := hp T
  simp only [Xi,Xj] at he
  simp_rw [hInt,hl]
  rw [Finset.sum_add_distrib]
  have hd : (fun r : ℝ => liftDrift A S (quadraticLift (X r.toNNReal ω)) p) =
      fun r => X r.toNNReal ω p.1*A (X r.toNNReal ω) p.2+
        X r.toNNReal ω p.2*A (X r.toNNReal ω) p.1+
        ∑a, S a (X r.toNNReal ω) p.1*S a (X r.toNNReal ω) p.2 :=
    funext fun r => liftDrift_quadraticLift A S (X r.toNNReal ω) p
  rw [hd]
  change X T ω p.1*X T ω p.2-X 0 ω p.1*X 0 ω p.2-_ = _
  change X T ω p.1*X T ω p.2-X 0 ω p.1*X 0 ω p.2 = _ at he
  dsimp only [weightedLocalIto] at he
  dsimp only [Xi,Xj]
  linarith only [he]

end MatrixBougerol.LinearQuadraticLift
