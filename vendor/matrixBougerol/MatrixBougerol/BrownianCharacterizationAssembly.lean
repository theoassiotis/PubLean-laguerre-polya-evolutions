module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import Mathlib.Tactic

/-! # Finite-vector Gaussian and Brownian characterization adapters

These conditional probability lemmas assemble actual laws and independence.
They do not assume that scalar coordinate Gaussianity implies joint Gaussianity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology

namespace MatrixBougerol.BrownianCharacterizationAssembly

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def linearProjection (θ : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, (θ i) • ContinuousLinearMap.proj i

omit [DecidableEq ι] in
lemma linearProjection_apply (θ x : ι → ℝ) : linearProjection θ x = ∑ i, θ i * x i := by
  simp [linearProjection]

lemma dual_eq_linearProjection (L : StrongDual ℝ (ι → ℝ)) :
    L = linearProjection (fun i => L (Pi.single i 1)) := by
  ext x
  rw [linearProjection_apply, ← ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι => ℝ) L x]
  apply Finset.sum_congr rfl
  intro i _
  have he : (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i) (x i) =
      (x i) • (Pi.single i (1 : ℝ)) := by ext j; simp [Pi.single_apply]
  rw [ContinuousLinearMap.comp_apply, he, map_smul, smul_eq_mul, mul_comm]

/-- Finite-dimensional Cramér–Wold uniqueness, also for restricted finite
measures whose total mass need not be one. -/
lemma measure_ext_of_linearProjection_map_eq
    (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ θ, μ.map (linearProjection θ) = ν.map (linearProjection θ)) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    dual_eq_linearProjection L, h]

lemma hasGaussianLaw_of_linearProjections
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (X : Ω → ι → ℝ)
    (hX : AEMeasurable X P)
    (h : ∀ θ : ι → ℝ, HasGaussianLaw (fun ω => ∑ i, θ i * X ω i) P) : HasGaussianLaw X P := by
  refine ⟨hX, isGaussian_of_isGaussian_map fun L => ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hX]
  rw [dual_eq_linearProjection L]
  simpa only [Function.comp_def, linearProjection_apply] using (h (fun i => L (Pi.single i 1))).isGaussian_map

omit [DecidableEq ι] in
/-- The product Gaussian's linear projection has the variance required by
Cramér–Wold, retaining the complete coefficient vector. -/
lemma map_linearProjection_pi_gaussianReal (θ : ι → ℝ) (v : ℝ≥0) :
    (Measure.pi (fun _ : ι => gaussianReal 0 v)).map (linearProjection θ) =
      gaussianReal 0 (v * (∑ i, θ i ^ 2).toNNReal) := by
  let G := Measure.pi (fun _ : ι => gaussianReal 0 v)
  have hproj : (linearProjection θ : (ι → ℝ) → ℝ) = (fun x => ∑ i, θ i * x i) :=
    funext (linearProjection_apply θ)
  have hl (i : ι) : HasLaw (fun x : ι → ℝ => x i) (gaussianReal 0 v) G :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 v) i).hasLaw
  have hl' (i : ι) := gaussianReal_const_mul (hl i) (θ i)
  have hind : iIndepFun (fun i (x : ι → ℝ) => θ i * x i) G :=
    (iIndepFun_pi (fun _ : ι => (measurable_id.aemeasurable :
      AEMeasurable (id : ℝ → ℝ) (gaussianReal 0 v)))).comp
      (fun i x => θ i * x) (fun _ => by fun_prop)
  have hgauss : HasGaussianLaw (linearProjection θ) G := by
    simpa only [hproj] using iIndepFun.hasGaussianLaw_fun_sum (fun i => (hl' i).hasGaussianLaw) hind
  have hm : G[linearProjection θ] = 0 := by
    simp only [linearProjection_apply]
    rw [integral_finsetSum _ (fun i _ => (hl' i).hasGaussianLaw.integrable)]
    apply Finset.sum_eq_zero
    intro i _
    rw [(hl' i).integral_eq, integral_id_gaussianReal]
    simp
  have hv : Var[linearProjection θ; G] = (v : ℝ) * ∑ i, θ i ^ 2 := by
    rw [show (linearProjection θ : (ι → ℝ) → ℝ) = (fun x => ∑ i, θ i * x i) from
      funext (linearProjection_apply θ)]
    have hh := variance_sum_pi (μ := fun _ : ι => gaussianReal 0 v)
      (X := fun i x => θ i * x) (fun i =>
        ((gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 v)) (θ i)).hasGaussianLaw.memLp_two))
    have hh' : Var[(fun x : ι → ℝ => ∑ i, θ i * x i); G] =
        ∑ i, Var[(fun x : ℝ => θ i * x); gaussianReal 0 v] := by
      have hefun : (∑ i : ι, fun x : ι → ℝ => θ i * x i) =
          (fun x => ∑ i, θ i * x i) := by funext x; simp only [Finset.sum_apply]
      rw [hefun] at hh
      exact hh
    rw [hh']
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hvar := (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 v)) (θ i)).variance_eq
    simpa only [id_eq, variance_id_gaussianReal, NNReal.coe_mul, NNReal.coe_mk, mul_comm] using hvar
  rw [hgauss.map_eq_gaussianReal, hm, hv]
  congr 1
  rw [Real.toNNReal_mul v.coe_nonneg, Real.toNNReal_coe]

lemma map_eq_pi_gaussianReal_of_linearProjections
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (X : Ω → ι → ℝ) (hX : AEMeasurable X P) (v : ℝ≥0)
    (h : ∀ θ : ι → ℝ, HasLaw (fun ω => ∑ i, θ i * X ω i)
      (gaussianReal 0 (v * (∑ i, θ i ^ 2).toNNReal)) P) :
    P.map X = Measure.pi (fun _ : ι => gaussianReal 0 v) := by
  apply measure_ext_of_linearProjection_map_eq
  intro θ
  rw [AEMeasurable.map_map_of_aemeasurable (linearProjection θ).measurable.aemeasurable hX,
    map_linearProjection_pi_gaussianReal]
  simpa only [Function.comp_def, linearProjection_apply] using (h θ).map_eq

/-- Conditional Cramér–Wold: full vector laws on a restricted event are
produced from every scalar projection law, including non-unit event mass. -/
lemma map_restrict_eq_smul_pi_gaussianReal_of_linearProjections
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (X : Ω → ι → ℝ) (hX : AEMeasurable X P) (v : ℝ≥0) (A : Set Ω)
    (h : ∀ θ : ι → ℝ, (P.restrict A).map (fun ω => ∑ i, θ i * X ω i) =
      (P A) • gaussianReal 0 (v * (∑ i, θ i ^ 2).toNNReal)) :
    (P.restrict A).map X = (P A) • Measure.pi (fun _ : ι => gaussianReal 0 v) := by
  have : IsFiniteMeasure ((P A) • Measure.pi (fun _ : ι => gaussianReal 0 v)) := by
    constructor
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact measure_lt_top P A
  apply measure_ext_of_linearProjection_map_eq
  intro θ
  rw [AEMeasurable.map_map_of_aemeasurable (linearProjection θ).measurable.aemeasurable hX.restrict,
    Measure.map_smul, map_linearProjection_pi_gaussianReal]
  · simpa only [Function.comp_def, linearProjection_apply] using h θ
  · exact (linearProjection θ).measurable.aemeasurable

omit [Fintype ι] [DecidableEq ι] in
lemma indep_of_map_restrict_eq_smul_map (m : MeasurableSpace Ω)
    {E : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (X : Ω → E) (hX : Measurable X)
    (h : ∀ A, MeasurableSet[m] A → (P.restrict A).map X = (P A) • P.map X) :
    Indep (MeasurableSpace.comap X inferInstance) m P := by
  apply (indep_iff_forall_indepSet P).mpr
  intro S A hS hA
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  apply (indepSet_iff_measure_inter_eq_mul (hX hD) (hm _ hA) P).mpr
  have he := congrArg (fun μ : Measure E => μ D) (h A hA)
  rw [Measure.map_apply hX hD, Measure.restrict_apply (hX hD), Measure.smul_apply,
    Measure.map_apply hX hD] at he
  simpa only [smul_eq_mul, mul_comm] using he

lemma gaussianLaw_and_indep_of_projection_event_laws (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) (X : Ω → ι → ℝ) (hX : Measurable X) (v : ℝ≥0)
    (h : ∀ θ : ι → ℝ, ∀ A, MeasurableSet[m] A →
      (P.restrict A).map (fun ω => ∑ i, θ i * X ω i) =
        (P A) • gaussianReal 0 (v * (∑ i, θ i ^ 2).toNNReal)) :
    HasLaw X (Measure.pi (fun _ : ι => gaussianReal 0 v)) P ∧
      Indep (MeasurableSpace.comap X inferInstance) m P := by
  have hr (A) (hA : MeasurableSet[m] A) :=
    map_restrict_eq_smul_pi_gaussianReal_of_linearProjections X hX.aemeasurable v A (fun θ => h θ A hA)
  have hl : P.map X = Measure.pi (fun _ : ι => gaussianReal 0 v) := by
    simpa only [Measure.restrict_univ, measure_univ, one_smul] using hr univ MeasurableSet.univ
  refine ⟨⟨hX.aemeasurable, hl⟩, indep_of_map_restrict_eq_smul_map m hm X hX ?_⟩
  intro A hA
  rw [hl]
  exact hr A hA

omit [Fintype ι] [DecidableEq ι] in
/-- Adaptedness and independence of each entire future increment from the
filtration past produce independence of every finite sequence of increments. -/
lemma hasIndepIncrements_of_indep_past
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → E) (hZa : StronglyAdapted ℱ Z)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance) (ℱ s) P) :
    HasIndepIncrements Z P := by
  intro n t ht
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro sets _; simp
  | insert a S hmax ih =>
    intro sets hsets
    have haS : a ∉ S := fun ha => (hmax a ha).false
    have hprev : MeasurableSet[ℱ (t a.castSucc)]
        (⋂ i ∈ S, (fun ω => Z (t i.succ) ω - Z (t i.castSucc) ω) ⁻¹' sets i) := by
      apply MeasurableSet.biInter S.countable_toSet
      intro i hi
      have hi' : i.succ ≤ a.castSucc :=
        Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp (hmax i hi)))
      have hfirst : StronglyMeasurable[ℱ (t a.castSucc)] (Z (t i.succ)) :=
        (hZa _).mono (ℱ.mono (ht hi'))
      have hsecond : StronglyMeasurable[ℱ (t a.castSucc)] (Z (t i.castSucc)) :=
        (hZa _).mono (ℱ.mono (ht ((Fin.castSucc_le_succ i).trans hi')))
      exact (hfirst.sub hsecond).measurable (hsets i (Finset.mem_insert_of_mem hi))
    have hlast : MeasurableSet[MeasurableSpace.comap
        (fun ω => Z (t a.succ) ω - Z (t a.castSucc) ω) inferInstance]
        ((fun ω => Z (t a.succ) ω - Z (t a.castSucc) ω) ⁻¹' sets a) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨sets a, hsets a (Finset.mem_insert_self _ _), rfl⟩
    have he := ((hind _ _ (ht (Fin.castSucc_le_succ a))).indepSet_of_measurableSet
      hlast hprev).measure_inter_eq_mul
    rw [Finset.prod_insert haS]
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
    rw [he, ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi))]

/-- Complete process assembly from actual isotropic vector increment laws
and independence from the full filtration past. This is a conditional
probability theorem, ready for a characteristic-martingale producer. -/
theorem brownian_family_of_gaussian_increments
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ι → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (hZ0 : Z 0 =ᵐ[P] 0)
    (hlaw : ∀ s t, s ≤ t → HasLaw (fun ω => Z t ω - Z s ω)
      (Measure.pi (fun _ : ι => gaussianReal 0 (t - s))) P)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance) (ℱ s) P) :
    IsGaussianProcess (fun p : Σ _ : ι, ℝ≥0 => fun ω => Z p.2 ω p.1) P ∧
      (∀ i, IsBrownianReal (fun t ω => Z t ω i) P) ∧
      iIndepFun (fun i ω t => Z t ω i) P := by
  have hI := hasIndepIncrements_of_indep_past ℱ Z hZa hind
  have hL (t : ℝ≥0) : HasLaw (Z t) (Measure.pi (fun _ : ι => gaussianReal 0 t)) P := by
    have hz : (Z t) =ᵐ[P] (fun ω => Z t ω - Z 0 ω) := hZ0.mono fun ω h => by simp [h]
    simpa only [tsub_zero] using (hlaw 0 t bot_le).congr hz
  have hLi (i : ι) (t : ℝ≥0) : HasLaw (fun ω => Z t ω i) (gaussianReal 0 t) P :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 t) i).hasLaw.comp (hL t)
  have h2 (i : ι) (t : ℝ≥0) : MemLp (fun ω => Z t ω i) 2 P := (hLi i t).hasGaussianLaw.memLp_two
  have hB (i : ι) : IsBrownianReal (fun t ω => Z t ω i) P :=
    ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw (hLi i) (hI.map (ContinuousLinearMap.proj (R := ℝ) i)),
      hZc.mono fun _ h => (continuous_apply i).comp h⟩
  have hpi (t : ℝ≥0) : IsGaussian (Measure.pi (fun _ : ι => gaussianReal 0 t)) := by
    apply isGaussian_of_map_eq_gaussianReal
    intro L
    refine ⟨0, t * (∑ i, L (Pi.single i 1) ^ 2).toNNReal, ?_⟩
    have hp := map_linearProjection_pi_gaussianReal (fun i => L (Pi.single i 1)) t
    rwa [← dual_eq_linearProjection L] at hp
  have hvec : IsGaussianProcess Z P := hI.isGaussianProcess
    (fun t => have := hpi t; (hL t).hasGaussianLaw) hZ0
  have hG : IsGaussianProcess (fun p : Σ _ : ι, ℝ≥0 => fun ω => Z p.2 ω p.1) P := by
    apply hvec.of_isGaussianProcess
    intro p
    refine ⟨{p.2},
      { toFun x := x ⟨p.2, by simp⟩ p.1
        map_add' x y := rfl
        map_smul' r x := rfl
        cont := by fun_prop }, fun _ => rfl⟩
  have hpoint (t : ℝ≥0) : iIndepFun (fun i ω => Z t ω i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hLi i t).aemeasurable)).mpr
    rw [(hL t).map_eq]
    congr 1
    funext i
    exact (hLi i t).map_eq.symm
  have hcovLE (i j : ι) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) :
      cov[fun ω => Z s ω i, fun ω => Z t ω j; P] = 0 := by
    have hf : IndepFun (fun ω => Z t ω - Z s ω) (Z s) P :=
      indep_of_indep_of_le_right (hind s t hst) (hZa s).measurable.comap_le
    have hfc : IndepFun (fun ω => Z t ω j - Z s ω j) (fun ω => Z s ω i) P :=
      hf.comp (measurable_pi_apply j) (measurable_pi_apply i)
    have hz1 := ((hpoint s).indepFun hij).covariance_eq_zero (h2 i s) (h2 j s)
    have hz2 := hfc.symm.covariance_eq_zero (h2 i s) ((h2 j t).sub (h2 j s))
    have he : (fun ω => Z t ω j) = (fun ω => Z s ω j) + (fun ω => Z t ω j - Z s ω j) := by
      funext ω
      simp
    have hdiff : MemLp (fun ω => Z t ω j - Z s ω j) 2 P := (h2 j t).sub (h2 j s)
    rw [he, covariance_add_right (h2 i s) (h2 j s) hdiff, hz1, hz2, add_zero]
  refine ⟨hG, hB, ?_⟩
  apply hG.iIndepFun_of_covariance_eq_zero
  · intro i t
    exact ((hZa t).mono (ℱ.le t)).measurable.aemeasurable.eval i
  · intro i j hij s t
    by_cases hst : s ≤ t
    · exact hcovLE i j hij s t hst
    · rw [covariance_comm]
      exact hcovLE j i hij.symm t s (le_of_not_ge hst)

/-- Direct all-projection conditional-increment interface for Lévy-type
characterization. The hypotheses are actual restricted probability laws. -/
theorem brownian_family_of_projection_event_laws
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ι → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (hZ0 : Z 0 =ᵐ[P] 0)
    (h : ∀ s t, s ≤ t → ∀ θ : ι → ℝ, ∀ A, MeasurableSet[ℱ s] A →
      (P.restrict A).map (fun ω => ∑ i, θ i * (Z t ω i - Z s ω i)) =
        (P A) • gaussianReal 0 ((t - s) * (∑ i, θ i ^ 2).toNNReal)) :
    IsGaussianProcess (fun p : Σ _ : ι, ℝ≥0 => fun ω => Z p.2 ω p.1) P ∧
      (∀ i, IsBrownianReal (fun t ω => Z t ω i) P) ∧
      iIndepFun (fun i ω t => Z t ω i) P := by
  have hi (s t : ℝ≥0) (hst : s ≤ t) :=
    gaussianLaw_and_indep_of_projection_event_laws (ℱ s) (ℱ.le s)
      (fun ω => Z t ω - Z s ω)
      (((hZa t).mono (ℱ.le t)).sub ((hZa s).mono (ℱ.le s))).measurable
      (t - s) (h s t hst)
  exact brownian_family_of_gaussian_increments ℱ Z hZa hZc hZ0
    (fun s t hst => (hi s t hst).1) (fun s t hst => (hi s t hst).2)

end MatrixBougerol.BrownianCharacterizationAssembly
