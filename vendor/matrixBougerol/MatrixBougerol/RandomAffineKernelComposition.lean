module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Joint independent random-affine composition gives the actual integrated
Chapman–Kolmogorov identity. All product integrability is proved from the
bounded continuous test; no transition or independence identity is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace MatrixBougerol.RandomAffineKernelComposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev AffinePair (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] E) × E

noncomputable def applyPair (q : AffinePair E) (x : E) : E := q.1 x+q.2

noncomputable def composePair (q r : AffinePair E) : AffinePair E :=
  (q.1.comp r.1,q.1 r.2+q.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma apply_composePair (q r : AffinePair E) (x : E) :
    applyPair (composePair q r) x = applyPair q (applyPair r x) := by
  simp only [composePair,applyPair,ContinuousLinearMap.comp_apply,map_add]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_applyPair (x : E) : Continuous (fun q : AffinePair E => applyPair q x) :=
  (continuous_fst.clm_apply continuous_const).add continuous_snd

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_composePair : Continuous (fun p : AffinePair E × AffinePair E => composePair p.1 p.2) :=
  (continuous_fst.fst.clm_comp continuous_snd.fst).prodMk
    ((continuous_fst.fst.clm_apply continuous_snd.snd).add continuous_fst.snd)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_double_apply (x : E) :
    Continuous (fun p : AffinePair E × AffinePair E => applyPair p.1 (applyPair p.2 x)) :=
  (continuous_fst.fst.clm_apply ((continuous_snd.fst.clm_apply continuous_const).add continuous_snd.snd)).add
    continuous_fst.snd

noncomputable def expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : Ω → AffinePair E) (f : E → ℝ) (x : E) : ℝ := ∫ ω, f (applyPair (R ω) x) ∂P

/-- A continuous bounded test yields a genuinely measurable integrable
affine observable, with no moment condition on the random affine map. -/
lemma integrable_applyPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (R : Ω → AffinePair E) (hR : Measurable R) (f : E → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (x : E) :
    Integrable (fun ω => f (applyPair (R ω) x)) P :=
  (integrable_const C).mono'
    ((hf.comp (continuous_applyPair x)).measurable.comp hR).aestronglyMeasurable
    (Eventually.of_forall fun _ω => hC _)

lemma continuous_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (R : Ω → AffinePair E) (hR : Measurable R) (f : E → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Continuous (expectation P R f) := by
  apply continuous_of_dominated
    (fun x => ((hf.comp (continuous_applyPair x)).measurable.comp hR).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun _ω => hC _) (integrable_const C)
  exact Eventually.of_forall fun ω => hf.comp ((R ω).1.continuous.add_const (R ω).2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_expectation_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Ω → AffinePair E) (f : E → ℝ) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (x : E) :
    ‖expectation P R f x‖ ≤ C := by
  simpa only [expectation,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall fun ω => hC (applyPair (R ω) x))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Genuine joint law: the actual independent pair has the law of the
product-space pair, using the full future-pair law, not marginal laws. -/
theorem joint_pair_identDistrib
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Rs Rfuture : Ω → AffinePair E) (Rt : Ω' → AffinePair E)
    (hRs : Measurable Rs) (hRf : Measurable Rfuture) (hRt : Measurable Rt)
    (hLaw : IdentDistrib Rfuture Rt P Q) (hInd : IndepFun Rs Rfuture P) :
    IdentDistrib (fun ω => (Rs ω,Rfuture ω)) (fun p : Ω × Ω' => (Rs p.1,Rt p.2)) P (P.prod Q) := by
  refine ⟨(hRs.prodMk hRf).aemeasurable,
    ((hRs.comp measurable_fst).prodMk (hRt.comp measurable_snd)).aemeasurable,?_⟩
  rw [hInd.map_prod_eq_prod_map_map hRs.aemeasurable hRf.aemeasurable,hLaw.map_eq]
  exact Measure.map_prod_map P Q hRs hRt

/-- Actual expectation composition, in the order P_t(P_s f). The cocycle is
an ordinary almost-sure identity of actual random affine pairs. -/
theorem expectation_comp_of_joint_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Rs Rst Rfuture : Ω → AffinePair E) (Rt : Ω' → AffinePair E)
    (hRs : Measurable Rs) (_hRst : Measurable Rst) (hRf : Measurable Rfuture) (hRt : Measurable Rt)
    (hLaw : IdentDistrib Rfuture Rt P Q) (hInd : IndepFun Rs Rfuture P)
    (hCocycle : Rst =ᵐ[P] fun ω => composePair (Rs ω) (Rfuture ω))
    (f : E → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (x : E) :
    expectation P Rst f x = expectation Q Rt (expectation P Rs f) x := by
  have hj := joint_pair_identDistrib Rs Rfuture Rt hRs hRf hRt hLaw hInd
  have hh := hj.comp (hf.comp (continuous_double_apply x)).measurable
  have hi : Integrable (fun p : Ω × Ω' => f (applyPair (Rs p.1) (applyPair (Rt p.2) x))) (P.prod Q) :=
    (integrable_const C).mono'
      (((hf.comp (continuous_double_apply x)).measurable.comp
        ((hRs.comp measurable_fst).prodMk (hRt.comp measurable_snd))).aestronglyMeasurable)
      (Eventually.of_forall fun p => hC _)
  calc
    _ = ∫ ω, f (applyPair (Rs ω) (applyPair (Rfuture ω) x)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hCocycle] with ω h
      rw [h,apply_composePair]
    _ = ∫ p : Ω × Ω', f (applyPair (Rs p.1) (applyPair (Rt p.2) x)) ∂P.prod Q := hh.integral_eq
    _ = _ := integral_prod_symm _ hi

/-- Integrated Chapman–Kolmogorov for the actual push-forward laws of random
affine maps, derived from full joint independence and the actual cocycle. -/
theorem integrated_chapmanKolmogorov
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Rs Rst Rfuture : Ω → AffinePair E) (Rt : Ω' → AffinePair E)
    (hRs : Measurable Rs) (hRst : Measurable Rst) (hRf : Measurable Rfuture) (hRt : Measurable Rt)
    (hLaw : IdentDistrib Rfuture Rt P Q) (hInd : IndepFun Rs Rfuture P)
    (hCocycle : Rst =ᵐ[P] fun ω => composePair (Rs ω) (Rfuture ω))
    (f : E → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (x : E) :
    (∫ z, f z ∂P.map (fun ω => applyPair (Rst ω) x)) =
      ∫ y, (∫ z, f z ∂P.map (fun ω => applyPair (Rs ω) y))
        ∂Q.map (fun ω => applyPair (Rt ω) x) := by
  have hInner y : (∫ z, f z ∂P.map (fun ω => applyPair (Rs ω) y)) = expectation P Rs f y :=
    integral_map ((continuous_applyPair y).measurable.comp hRs).aemeasurable hf.aestronglyMeasurable
  simp_rw [hInner]
  have hMapst : (∫ z, f z ∂P.map (fun ω => applyPair (Rst ω) x)) = expectation P Rst f x :=
    integral_map ((continuous_applyPair x).measurable.comp hRst).aemeasurable hf.aestronglyMeasurable
  have hMapt : (∫ y, expectation P Rs f y ∂Q.map (fun ω => applyPair (Rt ω) x)) =
      expectation Q Rt (expectation P Rs f) x :=
    integral_map ((continuous_applyPair x).measurable.comp hRt).aemeasurable
      (continuous_expectation Rs hRs f hf C hC).aestronglyMeasurable
  rw [hMapst,hMapt]
  exact expectation_comp_of_joint_law Rs Rst Rfuture Rt hRs hRst hRf hRt hLaw hInd hCocycle f hf C hC x

/-- Bounded-continuous-function convenience form of the actual integrated identity. -/
theorem integrated_chapmanKolmogorov_bcf
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Rs Rst Rfuture : Ω → AffinePair E) (Rt : Ω' → AffinePair E)
    (hRs : Measurable Rs) (hRst : Measurable Rst) (hRf : Measurable Rfuture) (hRt : Measurable Rt)
    (hLaw : IdentDistrib Rfuture Rt P Q) (hInd : IndepFun Rs Rfuture P)
    (hCocycle : Rst =ᵐ[P] fun ω => composePair (Rs ω) (Rfuture ω)) (f : E →ᵇ ℝ) (x : E) :
    (∫ z, f z ∂P.map (fun ω => applyPair (Rst ω) x)) =
      ∫ y, (∫ z, f z ∂P.map (fun ω => applyPair (Rs ω) y))
        ∂Q.map (fun ω => applyPair (Rt ω) x) :=
  integrated_chapmanKolmogorov Rs Rst Rfuture Rt hRs hRst hRf hRt hLaw hInd hCocycle f f.continuous
    ‖f‖ f.norm_coe_le_norm x

end MatrixBougerol.RandomAffineKernelComposition
