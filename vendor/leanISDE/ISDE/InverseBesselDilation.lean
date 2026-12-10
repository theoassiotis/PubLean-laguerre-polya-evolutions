import ISDE.EquilibriumDilation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Dilation of inverse-Bessel factorial-moment laws, for arbitrary kernel scales. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE

private noncomputable def particleDilation (c : ℝ≥0) (hc : 0 < c) : WPlus ≃ᵐ WPlus where
  toFun := dilateParticles c
  invFun := dilateParticles c⁻¹
  left_inv x := Subtype.ext (funext fun i => by
    change (c : ℝ)⁻¹ * ((c : ℝ) * x.val i) = x.val i
    rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_pos.mpr hc).ne', one_mul])
  right_inv x := Subtype.ext (funext fun i => by
    change (c : ℝ) * ((c : ℝ)⁻¹ * x.val i) = x.val i
    rw [← mul_assoc, mul_inv_cancel₀ (NNReal.coe_pos.mpr hc).ne', one_mul])
  measurable_toFun := (continuous_dilateParticles c).measurable
  measurable_invFun := (continuous_dilateParticles c⁻¹).measurable

noncomputable def inverseBesselKernelAt (a η x y : ℝ) : ℝ :=
  a / (x * y) * besselKernel η (a / x) (a / y)

noncomputable def inverseBesselCorrelationAt {n : ℕ} (a η : ℝ) (y : Fin n → ℝ) : ℝ :=
  Matrix.det (fun i j => inverseBesselKernelAt a η (y i) (y j))

/-- Factorial-moment specification for the inverse-Bessel kernel at scale a. -/
def IsInverseBesselAt (a η : ℝ) (ν : ProbabilityMeasure WPlus) : Prop :=
  (∀ᵐ x ∂ν.toMeasure, IsStrict x ∧ Tendsto x.val atTop (𝓝 0)) ∧
  ∀ n : ℕ,
    let v := volume.restrict {y : Fin (n + 1) → ℝ | ∀ i, 0 < y i}
    (∀ᵐ y ∂v, 0 ≤ inverseBesselCorrelationAt a η y) ∧
    ∀ (f : (Fin (n + 1) → ℝ) → ℝ≥0∞), Measurable f →
      (∫⁻ x : WPlus, ∑' e : Fin (n + 1) ↪ ℕ, f (fun i => x.val (e i)) ∂ν.toMeasure) =
        ∫⁻ y, f y * ENNReal.ofReal (inverseBesselCorrelationAt a η y) ∂v

theorem isInverseBesselAt_four_iff (η : ℝ) (ν : ProbabilityMeasure WPlus) :
    IsInverseBesselAt 4 η ν ↔ IsInverseBessel η ν := Iff.rfl

theorem inverseBesselKernelAt_mul (a η c x y : ℝ) (hc : 0 < c) :
    inverseBesselKernelAt (c * a) η (c * x) (c * y) =
      c⁻¹ * inverseBesselKernelAt a η x y := by
  by_cases hx : x = 0
  · simp [hx, inverseBesselKernelAt]
  by_cases hy : y = 0
  · simp [hy, inverseBesselKernelAt]
  have h (z : ℝ) (hz : z ≠ 0) : c * a / (c * z) = a / z := by field_simp
  rw [inverseBesselKernelAt, inverseBesselKernelAt, h x hx, h y hy]
  field_simp

theorem inverseBesselCorrelationAt_smul {n : ℕ} (a η c : ℝ) (hc : 0 < c)
    (y : Fin n → ℝ) :
    inverseBesselCorrelationAt (c * a) η (c • y) =
      (c⁻¹) ^ n * inverseBesselCorrelationAt a η y := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => inverseBesselKernelAt a η (y i) (y j)
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => inverseBesselKernelAt (c * a) η ((c • y) i) ((c • y) j)
  have hBA : B = c⁻¹ • A :=
    Matrix.ext fun i j => inverseBesselKernelAt_mul a η c (y i) (y j) hc
  change B.det = _ * A.det
  rw [hBA, Matrix.det_smul, Fintype.card_fin]

private theorem map_smul_positiveOrthantVolume {n : ℕ} {c : ℝ} (hc : 0 < c) :
    let v := volume.restrict {y : Fin n → ℝ | ∀ i, 0 < y i}
    v.map (c • ·) = ENNReal.ofReal ((c⁻¹) ^ n) • v := by
  intro v
  have hs : MeasurableSet {y : Fin n → ℝ | ∀ i, 0 < y i} := by
    rw [show {y : Fin n → ℝ | ∀ i, 0 < y i} = ⋂ i, {y | 0 < y i} from by ext y; simp]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioi
  have hp : (c • ·) ⁻¹' {y : Fin n → ℝ | ∀ i, 0 < y i} =
      {y : Fin n → ℝ | ∀ i, 0 < y i} := by
    ext y
    change (∀ i, 0 < c * y i) ↔ ∀ i, 0 < y i
    simp [mul_pos_iff_of_pos_left hc]
  change (volume.restrict _).map (c • ·) = _
  rw [← hp, ← Measure.restrict_map (measurable_const_smul c) hs,
    Measure.map_addHaar_smul _ hc.ne', Measure.restrict_smul]
  rw [Module.finrank_pi, Fintype.card_fin, abs_of_pos (inv_pos.mpr (pow_pos hc n)), inv_pow]

/-- A positive rescaling of the points multiplies the scale parameter of the
inverse-Bessel kernel by the same factor. -/
theorem isInverseBesselAt_map_dilate {a η : ℝ} {ν : ProbabilityMeasure WPlus}
    (h : IsInverseBesselAt a η ν) (c : ℝ≥0) (hc : 0 < c) :
    IsInverseBesselAt ((c : ℝ) * a) η (ν.map (dilateParticles c)) := by
  let r : ℝ := c
  have hr : 0 < r := NNReal.coe_pos.mpr hc
  constructor
  · exact (particleDilation c hc).measurableEmbedding.ae_map_iff.mpr <|
      h.1.mono fun x hx => ⟨
        ⟨fun _ _ hij => mul_lt_mul_of_pos_left (hx.1.1 hij) hr,
          fun i => mul_pos hr (hx.1.2 i)⟩,
        by
          change Tendsto (fun i => r * x.val i) atTop (𝓝 0)
          simpa using tendsto_const_nhds.mul (a := r) hx.2⟩
  · intro n
    let v := volume.restrict {y : Fin (n + 1) → ℝ | ∀ i, 0 < y i}
    let e : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (LinearEquiv.smulOfNeZero ℝ (Fin (n + 1) → ℝ) r hr.ne').toContinuousLinearEquiv
        |>.toHomeomorph.toMeasurableEquiv
    have he (y : Fin (n + 1) → ℝ) : e y = r • y :=
      LinearEquiv.smulOfNeZero_apply ℝ (Fin (n + 1) → ℝ) r hr.ne' y
    let j : ℝ≥0∞ := ENNReal.ofReal (r⁻¹ ^ (n + 1))
    have hp : 0 < r⁻¹ ^ (n + 1) := pow_pos (inv_pos.mpr hr) _
    have hj : j ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hjt : j ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmap : v.map e = j • v := by
      have : (e : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) = (r • ·) := funext he
      rw [this]
      exact map_smul_positiveOrthantVolume hr
    have hd (y : Fin (n + 1) → ℝ) :
        inverseBesselCorrelationAt (r * a) η (e y) =
          (r⁻¹ ^ (n + 1)) * inverseBesselCorrelationAt a η y := by
      rw [he, inverseBesselCorrelationAt_smul a η r hr]
    obtain ⟨hpos, htest⟩ := h.2 n
    constructor
    · change ∀ᵐ y ∂v, 0 ≤ inverseBesselCorrelationAt (r * a) η y
      rw [← Measure.ae_ennreal_smul_measure_eq hj, ← hmap, e.measurableEmbedding.ae_map_iff]
      exact hpos.mono fun y hy => by rw [hd]; exact mul_nonneg hp.le hy
    · intro f hf
      let G (y : Fin (n + 1) → ℝ) :=
        f y * ENNReal.ofReal (inverseBesselCorrelationAt (r * a) η y)
      change (∫⁻ x : WPlus, ∑' b : Fin (n + 1) ↪ ℕ, f (fun i => x.val (b i))
          ∂((ν.map (dilateParticles c)).toMeasure)) = ∫⁻ y, G y ∂v
      change (∫⁻ x : WPlus, ∑' b : Fin (n + 1) ↪ ℕ, f (fun i => x.val (b i))
          ∂(ν.toMeasure.map (particleDilation c hc))) = ∫⁻ y, G y ∂v
      rw [(particleDilation c hc).measurableEmbedding.lintegral_map
        (fun x : WPlus => ∑' b : Fin (n + 1) ↪ ℕ, f (fun i => x.val (b i)))]
      have ht := htest (f ∘ e) (hf.comp e.measurable)
      have hsource :
          (∫⁻ x : WPlus, ∑' b : Fin (n + 1) ↪ ℕ,
            f (fun i => (dilateParticles c x).val (b i)) ∂ν.toMeasure) =
            ∫⁻ y, f (e y) * ENNReal.ofReal (inverseBesselCorrelationAt a η y) ∂v := by
        have hargs (x : WPlus) (b : Fin (n + 1) ↪ ℕ) :
            (fun i => (dilateParticles c x).val (b i)) = e (fun i => x.val (b i)) := by
          rw [he]
          funext i
          rfl
        simp_rw [hargs]
        exact ht
      change (∫⁻ x : WPlus, ∑' b : Fin (n + 1) ↪ ℕ,
        f (fun i => (dilateParticles c x).val (b i)) ∂ν.toMeasure) = _
      rw [hsource]
      have hchange :
          j * (∫⁻ y, f (e y) * ENNReal.ofReal (inverseBesselCorrelationAt a η y) ∂v) =
            j * (∫⁻ y, G y ∂v) := by
        calc
          _ = ∫⁻ y, j * (f (e y) * ENNReal.ofReal (inverseBesselCorrelationAt a η y)) ∂v :=
            (lintegral_const_mul' j _ hjt).symm
          _ = ∫⁻ y, G (e y) ∂v := by
            apply lintegral_congr
            intro y
            simp only [G, hd, ENNReal.ofReal_mul hp.le, j]
            ac_rfl
          _ = ∫⁻ y, G y ∂(v.map e) := (e.measurableEmbedding.lintegral_map G).symm
          _ = _ := by rw [hmap, lintegral_smul_measure]; rfl
      simpa only [ENNReal.inv_mul_cancel_left hj hjt] using congrArg (j⁻¹ * ·) hchange

end ISDE
