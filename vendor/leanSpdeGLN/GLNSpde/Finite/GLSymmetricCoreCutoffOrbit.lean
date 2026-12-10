import GLNSpde.Finite.GLSymmetricCoreCutoff

/-! Local identification of the GL generator on symmetric C²
representatives of finite semigroup orbit graph elements. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology ZeroAtInfty
open LaguerreGeneral.Internal
open ISDE ISDE.Finite

namespace GLNSpde
open Draft

variable {n : ℕ}

private theorem tendsto_glGenerator_apply (θ : ℝ) (x : WPlus (n + 1))
    {v g : C₀(WPlus (n + 1), ℝ)}
    (hg : HasGeneratorValue (glFiniteISDESemigroup_isFeller θ n).operator v g) :
    Tendsto (fun t : Draft.Time => (t : ℝ)⁻¹ *
      ((glFiniteISDESemigroup_isFeller θ n).operator t v x - v x))
      (𝓝[>] (0 : Draft.Time)) (𝓝 (g x)) := by
  have hEval : Continuous (fun f : C₀(WPlus (n + 1), ℝ) => f x) := by
    apply (LipschitzWith.of_dist_le_mul ?_ : LipschitzWith 1
      (fun f : C₀(WPlus (n + 1), ℝ) => f x)).continuous
    intro f h
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (f - h).toBCF.norm_coe_le_norm x
  exact (hEval.tendsto g).comp hg

private theorem glSymmetricGenerator_one (θ : ℝ) (z : Fin (n + 1) → ℝ) :
    glSymmetricGenerator θ (fun _ => 1) z = 0 := by
  simp [glSymmetricGenerator, glSymmetricDividedGradient, vectorPartial, vectorSecondPartial]

private theorem norm_glOperator_cutoff_remainder (θ : ℝ) (t : Draft.Time)
    (x : WPlus (n + 1)) (v h c : C₀(WPlus (n + 1), ℝ))
    (hχ : ∀ y, h y = c y * v y) (hχle : ∀ y, c y ≤ 1) :
    let F := glFiniteISDESemigroup_isFeller θ n
    ‖F.operator t v x - F.operator t h x‖ ≤ ‖v‖ * (1 - F.operator t c x) := by
  let F := glFiniteISDESemigroup_isFeller θ n
  let μ := closedGLTransitionKernel (n := n + 1) θ t x
  let : IsProbabilityMeasure μ := inferInstance
  have hvI : Integrable (fun y => v y) μ := v.toBCF.integrable (μ := μ)
  have hhI : Integrable (fun y => h y) μ := h.toBCF.integrable (μ := μ)
  have hcI : Integrable (fun y => c y) μ := c.toBCF.integrable (μ := μ)
  have hbound (y : WPlus (n + 1)) : ‖v y - h y‖ ≤ ‖v‖ * (1 - c y) := by
    rw [hχ, show v y - c y * v y = v y * (1 - c y) by ring,
      norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hχle y)),
      ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact mul_le_mul_of_nonneg_right (v.toBCF.norm_coe_le_norm y) (sub_nonneg.mpr (hχle y))
  change ‖F.operator t v x - F.operator t h x‖ ≤ ‖v‖ * (1 - F.operator t c x)
  rw [F.operator_apply, F.operator_apply, F.operator_apply]
  change ‖(∫ y, v y ∂μ) - ∫ y, h y ∂μ‖ ≤ ‖v‖ * (1 - ∫ y, c y ∂μ)
  rw [← integral_sub hvI hhI]
  calc
    _ ≤ ∫ y, ‖v y - h y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖v‖ * (1 - c y) ∂μ := integral_mono_ae (hvI.sub hhI).norm
      (((integrable_const (1 : ℝ)).sub hcI).const_mul _) (Eventually.of_forall hbound)
    _ = _ := by rw [integral_const_mul, integral_sub (integrable_const 1) hcI]; simp

/-- The graph value of an ambient symmetric C² representative is the
GL differential generator. This is pointwise on the whole closed chamber. -/
theorem glSymmetricOrbit_generator_eq (θ : ℝ)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin (n + 1))) z, u (z ∘ σ) = u z)
    {v g : C₀(WPlus (n + 1), ℝ)} (hv : ∀ z, v z = u z.val)
    (hgen : HasGeneratorValue (glFiniteISDESemigroup_isFeller θ n).operator v g)
    (x : WPlus (n + 1)) : g x = glSymmetricGenerator θ u x.val := by
  let F := glFiniteISDESemigroup_isFeller θ n
  obtain ⟨r, hr, hnear⟩ := exists_glSymmetricCore_radialCutoff_eq_one_on_compact
    (isCompact_singleton (x := x.val))
  let χ : (Fin (n + 1) → ℝ) → ℝ := orbitRadialCutoff r
  have hχnear : χ =ᶠ[𝓝 x.val] (fun _ => 1) := hnear x.val rfl
  have hχ : ContDiff ℝ 2 χ := (contDiff_orbitRadialCutoff r).of_le (by simp)
  have hχS (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → ℝ) : χ (z ∘ σ) = χ z :=
    orbitRadialCutoff_symmetric r σ z
  have hχK := hasCompactSupport_orbitRadialCutoff (N := n + 1) hr.ne'
  let q := fun z => χ z * u z
  have hq : ContDiff ℝ 2 q := hχ.mul hu
  have hqS (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → ℝ) : q (z ∘ σ) = q z := by
    simp only [q, hχS, huS]
  have hqK : HasCompactSupport q := hχK.mul_right
  let c : C₀(WPlus (n + 1), ℝ) := finiteSymmetricTestC0 χ hχ.continuous hχK
  let h : C₀(WPlus (n + 1), ℝ) := finiteSymmetricTestC0 q hq.continuous hqK
  let gc := glSymmetricGeneratorC0 θ χ hχ hχS hχK
  let gh := glSymmetricGeneratorC0 θ q hq hqS hqK
  have hcx : c x = 1 := hχnear.eq_of_nhds
  have hhx : h x = v x := by
    change χ x.val * u x.val = v x
    rw [show χ x.val = 1 from hcx, one_mul, hv x]
  have hgc : gc x = 0 := by
    change glSymmetricGenerator θ χ x.val = 0
    rw [glSymmetricGenerator_congr_of_eventuallyEq θ hχ contDiff_const hχS
      (fun _ _ => rfl) hχnear, glSymmetricGenerator_one]
  have hqnear : q =ᶠ[𝓝 x.val] u := hχnear.mono fun z hz => by
    change χ z * u z = u z
    rw [show χ z = 1 from hz, one_mul]
  have hghx : gh x = glSymmetricGenerator θ u x.val :=
    glSymmetricGenerator_congr_of_eventuallyEq θ hq hu hqS huS hqnear
  have hprod (y : WPlus (n + 1)) : h y = c y * v y := by
    change χ y.val * u y.val = χ y.val * v y
    rw [hv y]
  have hχle (y : WPlus (n + 1)) : c y ≤ 1 := orbitRadialCutoff_le_one r y.val
  have htA := ((tendsto_glGenerator_apply θ x hgen).sub
    (tendsto_glGenerator_apply θ x (glFiniteISDESemigroup_hasGeneratorValue_symmetric_C2 θ
      hq hqS hqK))).norm
  have htB := ((tendsto_glGenerator_apply θ x (glFiniteISDESemigroup_hasGeneratorValue_symmetric_C2 θ
    hχ hχS hχK)).neg).const_mul ‖v‖
  change Tendsto (fun t : Draft.Time => ‖(t : ℝ)⁻¹ * (F.operator t v x - v x) -
    (t : ℝ)⁻¹ * (F.operator t h x - h x)‖) (𝓝[>] (0 : Draft.Time)) (𝓝 ‖g x - gh x‖) at htA
  change Tendsto (fun t : Draft.Time => ‖v‖ * (-((t : ℝ)⁻¹ * (F.operator t c x - c x))))
    (𝓝[>] (0 : Draft.Time)) (𝓝 (‖v‖ * (-gc x))) at htB
  rw [hgc, neg_zero, mul_zero] at htB
  have hzero := le_of_tendsto_of_tendsto htA htB (by
    filter_upwards with t
    rw [hhx, hcx, ← mul_sub, sub_sub_sub_cancel_right, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr t.coe_nonneg)]
    calc
      _ ≤ (t : ℝ)⁻¹ * (‖v‖ * (1 - F.operator t c x)) :=
        mul_le_mul_of_nonneg_left (norm_glOperator_cutoff_remainder θ t x v h c hprod hχle)
          (inv_nonneg.mpr t.coe_nonneg)
      _ = _ := by ring)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).trans hghx

end GLNSpde
