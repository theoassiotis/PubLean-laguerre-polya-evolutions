module

public import HuaPickrell.SDE
public import MatrixBougerol.BrownianCharacterizationAssembly
public import MatrixBougerol.BrownianRotationSubstitution
public import MatrixBougerol.CharacteristicIncrementLaw
public import MatrixBougerol.ContinuousLocalItoLinearity
public import MatrixBougerol.ScalarRotationExponential

/-! A finite predictable orthonormal rotation of the canonical Brownian
integrals yields independent Brownian drivers on the same filtration. -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory

namespace ISDE

open LaguerreGeneral.Internal
open MatrixBougerol.BrownianCharacterizationAssembly
open MatrixBougerol.CharacteristicIncrementLaw
open MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ScalarRotationExponential

variable {Ω α : Type*} [Fintype α] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
  (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
  (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun w => B a t w - B a s w) inferInstance) (ℱ s) P)
  (K : Fin n → α → ℝ≥0 → Ω → ℝ)
  (hKa : ∀ i a, StronglyAdapted ℱ (K i a))
  (hKc : ∀ i a, ∀ᵐ w ∂P, Continuous (fun t => K i a t w))

/-- Each rotated coordinate is the literal sum of the canonical integrals. -/
noncomputable def finiteBrownianRotation (i : Fin n) (t : ℝ≥0) (w : Ω) : ℝ :=
  ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a) t w

local notation "R" => finiteBrownianRotation B hB ℱ hBa hind K hKa hKc

theorem finiteBrownianRotation_adapted (i : Fin n) : StronglyAdapted ℱ (R i) := fun t =>
  Finset.stronglyMeasurable_fun_sum _ (fun a _ =>
    (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)).1 t)

theorem finiteBrownianRotation_continuous :
    ∀ᵐ w ∂P, ∀ i, Continuous (fun t => R i t w) := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun a =>
    (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)).2.1]
    with w hw i
  exact continuous_finsetSum _ fun a _ => hw i a

theorem finiteBrownianRotation_zero_time : ∀ᵐ w ∂P, ∀ i, R i 0 w = 0 := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun a =>
    continuousLocalIto_zero_time (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)]
    with w hw i
  simp [finiteBrownianRotation, hw]

variable
  (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
    IndepFun (fun w => B a t w - B a s w) (fun w => B b t w - B b s w) P)
  (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun w => (B a t w - B a s w, B b t w - B b s w))
      inferInstance) (ℱ s) P)
  (hGram : ∀ᵐ w ∂P, ∀ t i j, (∑ a, K i a t w * K j a t w) = if i = j then 1 else 0)

omit [IsProbabilityMeasure P] in
include hGram in
private theorem norm_coeff_le_one (i : Fin n) (a : α) :
    ∀ᵐ w ∂P, ∀ t, ‖K i a t w‖ ≤ 1 := by
  filter_upwards [hGram] with w hw t
  have h := Finset.single_le_sum (fun a' (_ : a' ∈ (univ : Finset α)) =>
    mul_self_nonneg (K i a' t w)) (mem_univ a)
  rw [hw t i i, ite_eq_left rfl] at h
  rw [Real.norm_eq_abs]
  nlinarith only [h, sq_abs (K i a t w), abs_nonneg (K i a t w)]

local notation "projection" => finiteLinearProcess
local notation "coeff" => fun θ a => finiteLinearProcess θ (fun i => K i a)

omit [IsProbabilityMeasure P] in
include hGram in
private theorem projection_coeff_bound (θ : Fin n → ℝ) (a : α) :
    ∀ᵐ w ∂P, ∀ t, ‖coeff θ a t w‖ ≤ ∑ i, ‖θ i‖ := by
  filter_upwards [ae_all_iff.mpr fun i => norm_coeff_le_one K hGram i a] with w hw t
  change ‖∑ i, θ i * K i a t w‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simpa only [norm_mul, mul_one] using mul_le_mul_of_nonneg_left (hw i t) (norm_nonneg (θ i))

omit [IsProbabilityMeasure P] in
include hGram in
private theorem projection_coeff_energy (θ : Fin n → ℝ) :
    ∀ᵐ w ∂P, ∀ t, (∑ a, (coeff θ a t w) ^ 2) = ∑ i, θ i ^ 2 := by
  filter_upwards [hGram] with w hw t
  change (∑ a, (∑ i, θ i * K i a t w) ^ 2) = _
  calc
    _ = ∑ a, ∑ i, ∑ j, (θ i * K i a t w) * (θ j * K j a t w) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ a, (θ i * K i a t w) * (θ j * K j a t w) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, (θ i * θ j) * (if i = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← hw t i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_mul_mul_comm (θ i) (K i a t w) (θ j) (K j a t w)
    _ = _ := by simp [mul_ite, pow_two]

private theorem projection_zero (θ : Fin n → ℝ) :
    projection θ R 0 =ᵐ[P] 0 := by
  filter_upwards [finiteBrownianRotation_zero_time B hB ℱ hBa hind K hKa hKc] with w hw
  simp [finiteLinearProcess, hw]

private theorem projection_canonical_residual (θ : Fin n → ℝ) (T : ℝ≥0) :
    (fun w => projection θ R T w - projection θ R 0 w) =ᵐ[P]
      fun w => ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (coeff θ a)
        (finiteLinearProcess_adapted ℱ θ _ (fun i => hKa i a))
        (finiteLinearProcess_continuous θ _ (fun i => hKc i a)) T w := by
  have hlin (a : α) := continuousLocalIto_finite_linear
    (hB a) ℱ (hBa a) (hind a) θ (fun i => K i a) (fun i => hKa i a) (fun i => hKc i a)
  filter_upwards [projection_zero B hB ℱ hBa hind K hKa hKc θ, ae_all_iff.mpr hlin] with w h0 hl
  change projection θ R 0 w = 0 at h0
  rw [h0, sub_zero]
  simp only [finiteLinearProcess, finiteBrownianRotation, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (hl a T).symm

include hcross hjoint hGram in
private theorem projection_trig_martingales [DecidableEq α] (θ : Fin n → ℝ) (v : ℝ) :
    Martingale (fun (t : ℝ≥0) w =>
      Real.exp (v ^ 2 * (∑ i, θ i ^ 2) * (t : ℝ) / 2) * Real.cos (v * projection θ R t w))
      ℱ P ∧
    Martingale (fun (t : ℝ≥0) w =>
      Real.exp (v ^ 2 * (∑ i, θ i ^ 2) * (t : ℝ) / 2) * Real.sin (v * projection θ R t w))
      ℱ P := by
  let ψ (i : Fin n) := v * θ i
  let C : ℝ≥0 := ⟨∑ i, ‖ψ i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _⟩
  have hM := cos_sin_exponential_martingales B hB ℱ hBa hind hcross hjoint
    (projection ψ R)
    (finiteLinearProcess_adapted ℱ ψ R (finiteBrownianRotation_adapted B hB ℱ hBa hind K hKa hKc))
    (finiteLinearProcess_continuous ψ R (ae_all_iff.mp
      (finiteBrownianRotation_continuous B hB ℱ hBa hind K hKa hKc)))
    (fun a => coeff ψ a)
    (fun a => finiteLinearProcess_adapted ℱ ψ _ (fun i => hKa i a))
    (fun a => finiteLinearProcess_continuous ψ _ (fun i => hKc i a))
    (fun _ => C) (projection_coeff_bound K hGram ψ)
    (projection_canonical_residual B hB ℱ hBa hind K hKa hKc ψ)
    (projection_zero B hB ℱ hBa hind K hKa hKc ψ) (∑ i, ψ i ^ 2)
    (Finset.sum_nonneg fun i _ => sq_nonneg _) (projection_coeff_energy K hGram ψ)
  have hscale (t : ℝ≥0) (w : Ω) :
      projection ψ R t w = v * projection θ R t w := by
    simp only [finiteLinearProcess, ψ, Finset.mul_sum, mul_assoc]
  have hQ : (∑ i, ψ i ^ 2) = v ^ 2 * (∑ i, θ i ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [ψ, mul_pow]
  have he (G : ℝ → ℝ) :
      (fun (t : ℝ≥0) w => Real.exp ((∑ i, ψ i ^ 2) / 2 * (t : ℝ)) *
        G (projection ψ R t w)) =
      (fun (t : ℝ≥0) w => Real.exp (v ^ 2 * (∑ i, θ i ^ 2) * (t : ℝ) / 2) *
        G (v * projection θ R t w)) := by
    funext t w
    rw [hscale, hQ]
    congr 2
    ring
  rw [← he Real.cos, ← he Real.sin]
  exact ⟨hM.1, hM.2.1⟩

include hcross hjoint hGram in
private theorem projection_event_law (θ : Fin n → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun w => ∑ i, θ i * (R i t w - R i s w)) =
      P A • gaussianReal 0 ((t - s) * (∑ i, θ i ^ 2).toNNReal) := by
  classical
  let q := (∑ i, θ i ^ 2).toNNReal
  have hq : (q : ℝ) = ∑ i, θ i ^ 2 := Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h := map_restrict_increment_of_trig_martingales ℱ (projection θ R)
    (finiteLinearProcess_adapted ℱ θ R (finiteBrownianRotation_adapted B hB ℱ hBa hind K hKa hKc)) q
    (fun v => by rw [hq]; exact (projection_trig_martingales B hB ℱ hBa hind K hKa hKc
      hcross hjoint hGram θ v).1)
    (fun v => by rw [hq]; exact (projection_trig_martingales B hB ℱ hBa hind K hKa hKc
      hcross hjoint hGram θ v).2) hst A hA
  have he : (fun w => projection θ R t w - projection θ R s w) =
      (fun w => ∑ i, θ i * (R i t w - R i s w)) := by
    funext w
    simp [finiteLinearProcess, mul_sub, Finset.sum_sub_distrib]
  rw [he, mul_comm q] at h
  exact h

include hcross hjoint hGram in
/-- The full rotated increment is an independent standard Gaussian increment
in the original filtration. -/
theorem finiteBrownianRotation_increment_law_and_indep {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun w i => R i t w - R i s w) (Measure.pi (fun _ : Fin n => gaussianReal 0 (t - s))) P ∧
      Indep (MeasurableSpace.comap (fun w i => R i t w - R i s w) inferInstance) (ℱ s) P := by
  have hMeas : Measurable (fun w i => R i t w - R i s w) := measurable_pi_iff.mpr fun i =>
    (((finiteBrownianRotation_adapted B hB ℱ hBa hind K hKa hKc i t).mono (ℱ.le t)).sub
      ((finiteBrownianRotation_adapted B hB ℱ hBa hind K hKa hKc i s).mono (ℱ.le s))).measurable
  exact gaussianLaw_and_indep_of_projection_event_laws (ℱ s) (ℱ.le s) _ hMeas (t - s)
    (fun θ A hA => projection_event_law B hB ℱ hBa hind K hKa hKc hcross hjoint hGram θ hst A hA)

include hcross hjoint hGram in
/-- Orthonormal predictable finite stochastic rotations supply the
Hua–Pickrell Brownian basis without changing the source filtration. -/
noncomputable def finiteBrownianRotationBasis : HuaPickrell.BrownianBasis n Ω P := by
  let Z (t : ℝ≥0) (w : Ω) (i : Fin n) := R i t w
  have hZa : StronglyAdapted ℱ Z := by
    intro t
    have hi (i : Fin n) : StronglyMeasurable[ℱ t] (fun w => R i t w) :=
      finiteBrownianRotation_adapted B hB ℱ hBa hind K hKa hKc i t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => (hi i).measurable).stronglyMeasurable
  have hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w) :=
    (finiteBrownianRotation_continuous B hB ℱ hBa hind K hKa hKc).mono
      (fun _ hw => continuous_pi hw)
  have hZ0 : Z 0 =ᵐ[P] 0 :=
    (finiteBrownianRotation_zero_time B hB ℱ hBa hind K hKa hKc).mono (fun _ hw => funext hw)
  have hIncrement := fun s t hst =>
    finiteBrownianRotation_increment_law_and_indep B hB ℱ hBa hind K hKa hKc hcross hjoint hGram
      (s := s) (t := t) hst
  have hFamily := brownian_family_of_gaussian_increments ℱ Z hZa hZc hZ0
    (fun s t hst => (hIncrement s t hst).1) (fun s t hst => (hIncrement s t hst).2)
  refine ⟨ℱ, R, hFamily.2.1, finiteBrownianRotation_adapted B hB ℱ hBa hind K hKa hKc,
    hFamily.2.2, fun s t hst => (hIncrement s t hst).2, ?_⟩
  intro i s t hst
  let f (w : Ω) (i : Fin n) := R i t w - R i s w
  have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
  exact indep_of_indep_of_le_left (hIncrement s t hst).2 ((measurable_pi_apply i).comp hf).comap_le

@[simp]
theorem finiteBrownianRotationBasis_filtration :
    (finiteBrownianRotationBasis B hB ℱ hBa hind K hKa hKc hcross hjoint hGram).filtration = ℱ := rfl

@[simp]
theorem finiteBrownianRotationBasis_B :
    (finiteBrownianRotationBasis B hB ℱ hBa hind K hKa hKc hcross hjoint hGram).B = R := rfl

include hcross hjoint hGram in
/-- Integration against a rotated Brownian motion agrees with the sum of
integrals against the original Brownian motions, at all times on one event. -/
theorem finiteBrownianRotationBasis_integral_substitution
    (i : Fin n) (F : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted ℱ F)
    (hFc : ∀ᵐ w ∂P, Continuous (fun t => F t w)) :
    let D := finiteBrownianRotationBasis B hB ℱ hBa hind K hKa hKc hcross hjoint hGram
    ∀ᵐ w ∂P, ∀ T,
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.coordinateIncrementIndependent i)
        F hFa hFc T w =
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t w => F t w * K i a t w)
        (fun t => (hFa t).mul (hKa i a t))
        ((hFc.and (hKc i a)).mono fun _ h => h.1.mul h.2) T w := by
  let D := finiteBrownianRotationBasis B hB ℱ hBa hind K hKa hKc hcross hjoint hGram
  have hGI (T : ℝ≥0) : (fun w => D.B i T w - D.B i 0 w) =ᵐ[P]
      fun w => ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (K i a) (hKa i a) (hKc i a) T w := by
    filter_upwards [finiteBrownianRotation_zero_time B hB ℱ hBa hind K hKa hKc] with w hw
    change R i T w - R i 0 w = R i T w
    rw [hw i, sub_zero]
  exact MatrixBougerol.BrownianRotationSubstitution.integral_substitution
    B hB ℱ hBa hind (D.B i) (D.brownian i) (D.adapted i) (D.coordinateIncrementIndependent i)
    (K i) (hKa i) (hKc i) (fun _ => 1) (norm_coeff_le_one K hGram i) hGI F hFa hFc

end ISDE
