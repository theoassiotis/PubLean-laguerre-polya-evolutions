module

public import GLNSpde.Finite.MatrixGLSpectralChartRotationAlgebra
public import MatrixBougerol.ScalarRotationExponential
public import MatrixBougerol.CharacteristicIncrementLaw
public import MatrixBougerol.BrownianCharacterizationAssembly
public import MatrixBougerol.ContinuousLocalItoLinearity

/-! Construct the actual finite Brownian stochastic rotation from continuous
adapted orthonormal coefficient rows. Brownian laws and joint independence
are derived from the checked scalar Itô characteristic martingales. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteLinearItoAssembly MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.ScalarRotationExponential MatrixBougerol.CharacteristicIncrementLaw
open MatrixBougerol.BrownianCharacterizationAssembly

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde.SpectralChartRotation

variable {ι α Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (F s) P)
    (K : ι → α → ℝ≥0 → Ω → ℝ) (hKa : ∀ i a, StronglyAdapted F (K i a))
    (hKc : ∀ i a, ∀ᵐ ω ∂P, Continuous (fun t => K i a t ω))

/-- Literal sum of the checked canonical scalar stochastic integrals. -/
noncomputable def coordinate (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ a, continuousLocalIto (hB a) F (hBa a) (hind a) (K i a) (hKa i a) (hKc i a) t ω

theorem coordinate_adapted (i : ι) :
    StronglyAdapted F (coordinate B hB F hBa hind K hKa hKc i) := by
  intro t
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ =>
    (continuousLocalIto_spec (hB a) F (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)).1 t

theorem coordinate_continuous (i : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => coordinate B hB F hBa hind K hKa hKc i t ω) := by
  filter_upwards [ae_all_iff.mpr fun a =>
    (continuousLocalIto_spec (hB a) F (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)).2.1] with ω hc
  exact continuous_finsetSum _ fun a _ => hc a

theorem coordinate_zero (i : ι) : coordinate B hB F hBa hind K hKa hKc i 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr fun a =>
    continuousLocalIto_zero_time (hB a) F (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)] with ω hz
  simp only [coordinate, hz, Finset.sum_const_zero, Pi.zero_apply]

noncomputable def vector (t : ℝ≥0) (ω : Ω) (i : ι) : ℝ :=
  coordinate B hB F hBa hind K hKa hKc i t ω

theorem vector_spec : StronglyAdapted F (vector B hB F hBa hind K hKa hKc) ∧
    (∀ᵐ ω ∂P, Continuous (fun t => vector B hB F hBa hind K hKa hKc t ω)) ∧
    vector B hB F hBa hind K hKa hKc 0 =ᵐ[P] 0 := by
  constructor
  · intro t
    let : MeasurableSpace Ω := F t
    exact (Measurable.of_eval fun i => (coordinate_adapted B hB F hBa hind K hKa hKc i t).measurable).stronglyMeasurable
  constructor
  · filter_upwards [ae_all_iff.mpr fun i => coordinate_continuous B hB F hBa hind K hKa hKc i] with ω hc
    exact continuous_pi hc
  · filter_upwards [ae_all_iff.mpr fun i => coordinate_zero B hB F hBa hind K hKa hKc i] with ω hz
    exact funext hz

noncomputable def projection (η : ι → ℝ) : ℝ≥0 → Ω → ℝ :=
  finiteLinearProcess η (coordinate B hB F hBa hind K hKa hKc)

noncomputable def projectedCoefficient (η : ι → ℝ) (a : α) : ℝ≥0 → Ω → ℝ :=
  finiteLinearProcess η (fun i => K i a)

include hKa in
theorem projectedCoefficient_adapted (η : ι → ℝ) (a : α) :
    StronglyAdapted F (projectedCoefficient K η a) :=
  finiteLinearProcess_adapted F η _ (fun i => hKa i a)

include hKc in
theorem projectedCoefficient_continuous (η : ι → ℝ) (a : α) :
    ∀ᵐ ω ∂P, Continuous (fun t => projectedCoefficient K η a t ω) :=
  finiteLinearProcess_continuous η _ (fun i => hKc i a)

theorem projection_adapted (η : ι → ℝ) :
    StronglyAdapted F (projection B hB F hBa hind K hKa hKc η) :=
  finiteLinearProcess_adapted F η _ (coordinate_adapted B hB F hBa hind K hKa hKc)

theorem projection_continuous (η : ι → ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t => projection B hB F hBa hind K hKa hKc η t ω) :=
  finiteLinearProcess_continuous η _ (coordinate_continuous B hB F hBa hind K hKa hKc)

theorem projection_zero (η : ι → ℝ) :
    projection B hB F hBa hind K hKa hKc η 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr (coordinate_zero B hB F hBa hind K hKa hKc)] with ω hz
  simp only [projection,finiteLinearProcess,hz,Pi.zero_apply,mul_zero,Finset.sum_const_zero]

/-- Finite deterministic linearity identifies the actual projection's
canonical integral representation on one all-time probability-one event. -/
theorem projection_residual (η : ι → ℝ) : ∀ᵐ ω ∂P, ∀ T,
    projection B hB F hBa hind K hKa hKc η T ω - projection B hB F hBa hind K hKa hKc η 0 ω =
      ∑ a, continuousLocalIto (hB a) F (hBa a) (hind a) (projectedCoefficient K η a)
        (projectedCoefficient_adapted F K hKa η a) (projectedCoefficient_continuous K hKc η a) T ω := by
  have hlin a := continuousLocalIto_finite_linear (hB a) F (hBa a) (hind a) η
    (fun i => K i a) (fun i => hKa i a) (fun i => hKc i a)
  filter_upwards [projection_zero B hB F hBa hind K hKa hKc η,ae_all_iff.mpr hlin] with ω hz hl
  intro T
  rw [hz,Pi.zero_apply,sub_zero]
  simp only [projection,finiteLinearProcess,coordinate,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact (hl a T).symm

noncomputable def variance (η : ι → ℝ) : ℝ≥0 :=
  ⟨∑ i, (η i)^2,Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

theorem variance_eq_toNNReal (η : ι → ℝ) : variance η = (∑ i, (η i)^2).toNNReal := by
  apply NNReal.eq
  exact (Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

theorem variance_scale (η : ι → ℝ) (z : ℝ) :
    (variance (fun i => z*η i) : ℝ) = z^2*(variance η : ℝ) := by
  change (∑ i, (z*η i)^2) = z^2*∑ i, (η i)^2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem projection_scale (η : ι → ℝ) (z : ℝ) :
    projection B hB F hBa hind K hKa hKc (fun i => z*η i) =
      fun t ω => z*projection B hB F hBa hind K hKa hKc η t ω := by
  funext t ω
  simp only [projection,finiteLinearProcess,Finset.mul_sum,mul_assoc]

variable (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)
    (hGram : ∀ᵐ ω ∂P, ∀ t i j, (∑ a, K i a t ω*K j a t ω) = if i=j then 1 else 0)

include hcross hjoint hGram in
/-- Actual scalar Itô calculus yields the complete characteristic
martingales for every frequency of every finite vector projection. -/
theorem projection_trig_martingales (η : ι → ℝ) (z : ℝ) :
    Martingale (fun (t : ℝ≥0) ω => Real.exp (z^2*(variance η:ℝ)*(t:ℝ)/2) *
      Real.cos (z*projection B hB F hBa hind K hKa hKc η t ω)) F P ∧
    Martingale (fun (t : ℝ≥0) ω => Real.exp (z^2*(variance η:ℝ)*(t:ℝ)/2) *
      Real.sin (z*projection B hB F hBa hind K hKa hKc η t ω)) F P := by
  classical
  let θ := fun i => z*η i
  let C : ℝ≥0 := ⟨∑ i, |θ i|,Finset.sum_nonneg fun _ _ => abs_nonneg _⟩
  have hb (a : α) : ∀ᵐ ω ∂P, ∀ t, ‖projectedCoefficient K θ a t ω‖ ≤ (C:ℝ) :=
    hGram.mono fun ω hh t => by
      change ‖∑ i, θ i*K i a t ω‖ ≤ ∑ i, |θ i|
      rw [Real.norm_eq_abs]
      exact projection_bound (fun i a => K i a t ω) (hh t) θ a
  have henergy : ∀ᵐ ω ∂P, ∀ t, ∑ a, (projectedCoefficient K θ a t ω)^2 = (variance θ : ℝ) :=
    hGram.mono fun ω hh t => projection_energy (fun i a => K i a t ω) (hh t) θ
  have h := cos_sin_exponential_martingales B hB F hBa hind hcross hjoint
    (projection B hB F hBa hind K hKa hKc θ) (projection_adapted B hB F hBa hind K hKa hKc θ)
    (projection_continuous B hB F hBa hind K hKa hKc θ)
    (projectedCoefficient K θ) (projectedCoefficient_adapted F K hKa θ)
    (projectedCoefficient_continuous K hKc θ) (fun _ => C) hb
    (fun T => (projection_residual B hB F hBa hind K hKa hKc θ).mono fun _ hh => hh T)
    (projection_zero B hB F hBa hind K hKa hKc θ) (variance θ:ℝ) (variance θ).coe_nonneg henergy
  have he (g : ℝ → ℝ) :
      (fun (t : ℝ≥0) ω => Real.exp ((variance θ:ℝ)/2*(t:ℝ))*g (projection B hB F hBa hind K hKa hKc θ t ω)) =
      (fun (t : ℝ≥0) ω => Real.exp (z^2*(variance η:ℝ)*(t:ℝ)/2)*g (z*projection B hB F hBa hind K hKa hKc η t ω)) := by
    funext t ω
    rw [projection_scale,variance_scale]
    congr 2
    ring
  exact ⟨by rw [← he Real.cos]; exact h.1,by rw [← he Real.sin]; exact h.2.1⟩

include hcross hjoint hGram in
/-- The constructed vector increment has its full isotropic Gaussian law
and is independent of the entire supplied filtration past. -/
theorem vector_increment_law_and_indep {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => vector B hB F hBa hind K hKa hKc t ω -
      vector B hB F hBa hind K hKa hKc s ω)
      (Measure.pi (fun _ : ι => gaussianReal 0 (t-s))) P ∧
    Indep (MeasurableSpace.comap (fun ω => vector B hB F hBa hind K hKa hKc t ω -
      vector B hB F hBa hind K hKa hKc s ω) inferInstance) (F s) P := by
  have ha := (vector_spec B hB F hBa hind K hKa hKc).1
  apply gaussianLaw_and_indep_of_projection_event_laws (F s) (F.le s) _
    (((ha t).mono (F.le t)).sub ((ha s).mono (F.le s))).measurable (t-s)
  intro η A hA
  have hh := map_restrict_increment_of_trig_martingales F
    (projection B hB F hBa hind K hKa hKc η) (projection_adapted B hB F hBa hind K hKa hKc η)
    (variance η)
    (fun z => (projection_trig_martingales B hB F hBa hind K hKa hKc hcross hjoint hGram η z).1)
    (fun z => (projection_trig_martingales B hB F hBa hind K hKa hKc hcross hjoint hGram η z).2) hst A hA
  simpa only [projection,finiteLinearProcess,vector,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
    variance_eq_toNNReal,mul_comm] using hh

include hcross hjoint hGram in
/-- Each rotated coordinate increment is independent of the complete
original filtration past, so integration in that same filtration is sound. -/
theorem coordinate_increment_indep (i : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => coordinate B hB F hBa hind K hKa hKc i t ω -
      coordinate B hB F hBa hind K hKa hKc i s ω) inferInstance) (F s) P := by
  have hv := (vector_increment_law_and_indep B hB F hBa hind K hKa hKc hcross hjoint hGram hst).2
  apply indep_of_indep_of_le_left hv
  have hc : Measurable[MeasurableSpace.comap (fun ω =>
      vector B hB F hBa hind K hKa hKc t ω - vector B hB F hBa hind K hKa hKc s ω) inferInstance]
      (fun ω => vector B hB F hBa hind K hKa hKc t ω - vector B hB F hBa hind K hKa hKc s ω) :=
    Measurable.of_comap_le le_rfl
  have hm : Measurable[MeasurableSpace.comap (fun ω =>
      vector B hB F hBa hind K hKa hKc t ω - vector B hB F hBa hind K hKa hKc s ω) inferInstance]
      (fun ω => coordinate B hB F hBa hind K hKa hKc i t ω -
        coordinate B hB F hBa hind K hKa hKc i s ω) :=
    (measurable_pi_apply i).comp hc
  exact hm.comap_le

include hcross hjoint hGram in
/-- Restricted-event increment laws prove the joint Brownian law and
whole-path coordinate independence of the actual canonical rotation. -/
theorem brownian_family :
    IsGaussianProcess (fun p : Σ _ : ι, ℝ≥0 => fun ω => vector B hB F hBa hind K hKa hKc p.2 ω p.1) P ∧
    (∀ i, IsBrownianReal (fun t ω => vector B hB F hBa hind K hKa hKc t ω i) P) ∧
      iIndepFun (fun i ω t => vector B hB F hBa hind K hKa hKc t ω i) P := by
  obtain ⟨ha,hc,hz⟩ := vector_spec B hB F hBa hind K hKa hKc
  apply brownian_family_of_projection_event_laws F _ ha hc hz
  intro s t hst η A hA
  have hh := map_restrict_increment_of_trig_martingales F
    (projection B hB F hBa hind K hKa hKc η) (projection_adapted B hB F hBa hind K hKa hKc η)
    (variance η)
    (fun z => (projection_trig_martingales B hB F hBa hind K hKa hKc hcross hjoint hGram η z).1)
    (fun z => (projection_trig_martingales B hB F hBa hind K hKa hKc hcross hjoint hGram η z).2) hst A hA
  simpa only [projection,finiteLinearProcess,vector,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
    variance_eq_toNNReal,mul_comm] using hh

end GLNSpde.SpectralChartRotation
