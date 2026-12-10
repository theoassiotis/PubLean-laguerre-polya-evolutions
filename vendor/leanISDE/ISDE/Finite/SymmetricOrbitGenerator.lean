import ISDE.Finite.SymmetricC2GraphMollification
import ISDE.Finite.SymmetricOrbitRadialCutoff

/-! Pointwise identification of the finite Feller generator on a bounded
symmetric ambient orbit. -/

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology ZeroAtInfty

namespace ISDE.Finite

variable {N : ℕ}

private theorem norm_finiteTest_apply_le (v : C₀(WFin N, ℝ)) (x : WFin N) : ‖v x‖ ≤ ‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact v.toBCF.norm_coe_le_norm x

private theorem tendsto_generator_apply (η : ℝ) (x : WFin N) {v g : C₀(WFin N, ℝ)}
    (hg : HasGeneratorValue (isFeller_finiteMatrixEigenvalueSemigroup η N).operator v g) :
    Tendsto (fun t : Time => (t : ℝ)⁻¹ *
      ((isFeller_finiteMatrixEigenvalueSemigroup η N).operator t v x - v x))
      (𝓝[>] (0 : Time)) (𝓝 (g x)) := by
  have hEval : Continuous (fun v : C₀(WFin N, ℝ) => v x) := by
    refine (LipschitzWith.of_dist_le_mul ?_ : LipschitzWith 1 (fun v : C₀(WFin N, ℝ) => v x)).continuous
    intro f g
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact norm_finiteTest_apply_le (f - g) x
  exact (hEval.tendsto g).comp hg

private theorem exists_pos_orbitCutoff_eq_one (x : Fin N → ℝ) :
    ∃ r > 0, orbitRadialCutoff r =ᶠ[𝓝 x] (fun _ => 1) := by
  let q (r : ℝ) := ∑ i, (r * x i)^2
  have hq : Continuous q := continuous_finsetSum _ fun i _ => (continuous_id.mul continuous_const).pow 2
  have hzero : q 0 = 0 := by simp [q]
  have ht : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [hzero] using (hq.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), q r < 1 := ht.eventually (gt_mem_nhds zero_lt_one)
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hsmall⟩ := (hp.and hs).exists
  exact ⟨r, hr, orbitRadialCutoff_eventuallyEq_one r x hsmall⟩

private theorem symmetricGeneratorExtension_one (η : ℝ) (x : Fin N → ℝ) :
    symmetricGeneratorExtension η (fun _ => 1) x = 0 := by
  rw [symmetricGeneratorExtension_eq_jets η (q := fun _ : Fin N → ℝ => 1)
    contDiff_const (fun _ _ => rfl)]
  simp [LaguerreGeneral.Internal.vectorPartial, LaguerreGeneral.Internal.vectorSecondPartial]

private theorem norm_operator_cutoff_remainder (η : ℝ) (t : Time) (x : WFin N)
    (v h c : C₀(WFin N, ℝ)) (hχ : ∀ y, h y = c y * v y)
    (hχle : ∀ y, c y ≤ 1) :
    let F := isFeller_finiteMatrixEigenvalueSemigroup η N
    ‖F.operator t v x - F.operator t h x‖ ≤ ‖v‖ * (1 - F.operator t c x) := by
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  let μ := (finiteMatrixEigenvalueSemigroup η N).kernel t x
  letI := (finiteMatrixEigenvalueSemigroup η N).markov t
  letI : IsProbabilityMeasure μ := inferInstance
  have hvI : Integrable (fun y => v y) μ := v.toBCF.integrable (μ := μ)
  have hhI : Integrable (fun y => h y) μ := h.toBCF.integrable (μ := μ)
  have hcI : Integrable (fun y => c y) μ := c.toBCF.integrable (μ := μ)
  have hbound (y : WFin N) : ‖v y - h y‖ ≤ ‖v‖ * (1 - c y) := by
    rw [hχ, show v y - c y * v y = v y * (1 - c y) by ring,
      norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hχle y))]
    exact mul_le_mul_of_nonneg_right (norm_finiteTest_apply_le v y) (sub_nonneg.mpr (hχle y))
  change ‖F.operator t v x - F.operator t h x‖ ≤ ‖v‖ * (1 - F.operator t c x)
  rw [F.operator_apply, F.operator_apply, F.operator_apply, ← integral_sub hvI hhI]
  change ‖∫ y, v y - h y ∂μ‖ ≤ ‖v‖ * (1 - ∫ y, c y ∂μ)
  calc
    _ ≤ ∫ y, ‖v y - h y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖v‖ * (1 - c y) ∂μ := integral_mono_ae (hvI.sub hhI).norm
      (((integrable_const (1 : ℝ)).sub hcI).const_mul _) (Eventually.of_forall hbound)
    _ = _ := by rw [integral_const_mul, integral_sub (integrable_const 1) hcI]; simp

/-- The physical generator also acts by the differential expression on
compactly supported symmetric C² ambient tests. -/
theorem finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric_C2 (η : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) z, f (z ∘ σ) = f z) (hfK : HasCompactSupport f) :
    HasGeneratorValue (isFeller_finiteMatrixEigenvalueSemigroup η N).operator
      (finiteSymmetricTestC0 f hf.continuous hfK) (symmetricGeneratorC0 η f hf hfS hfK) := by
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  let A := generatorGraph F.operator
  let v := finiteSymmetricTestC0 f hf.continuous hfK
  let g := symmetricGeneratorC0 η f hf hfS hfK
  have hclosed : IsClosed (A : Set (C₀(WFin N, ℝ) × C₀(WFin N, ℝ))) :=
    F.generatorResolvent_one.isClosed_graph
  change (v, g) ∈ A
  rw [← SetLike.mem_coe, ← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q, hq, hqS, hqK, hv, hg⟩ := exists_symmetricCore_graph_mollification_C2 η hf hfS hfK hε
  let vq := finiteSymmetricTestC0 q hq.continuous hqK
  let gq := symmetricGeneratorC0 η q (hq.of_le (by norm_num)) hqS hqK
  refine ⟨(vq, gq), finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric η hq hqS hqK, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨hv, hg⟩

/-- A generator-domain function with a symmetric C² ambient extension has
the differential generator of that extension, including at every tie. -/
theorem symmetricOrbit_generator_eq (η : ℝ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    {v g : C₀(WFin N, ℝ)} (hv : ∀ x, v x = u x.val)
    (hgen : HasGeneratorValue (isFeller_finiteMatrixEigenvalueSemigroup η N).operator v g)
    (x : WFin N) : g x = symmetricGeneratorExtension η u x.val := by
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  obtain ⟨r, hr, hnear⟩ := exists_pos_orbitCutoff_eq_one x.val
  let χ : (Fin N → ℝ) → ℝ := orbitRadialCutoff r
  have hχ : ContDiff ℝ 2 χ := (contDiff_orbitRadialCutoff r).of_le (by norm_num)
  have hχS := orbitRadialCutoff_symmetric (N := N) r
  have hχK := hasCompactSupport_orbitRadialCutoff (N := N) hr.ne'
  let q := fun z => χ z * u z
  have hq : ContDiff ℝ 2 q := hχ.mul hu
  have hqS (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ) : q (z ∘ σ) = q z := by
    simp only [q, χ, hχS, huS]
  have hqK : HasCompactSupport q := hχK.mul_right
  let c := finiteSymmetricTestC0 χ hχ.continuous hχK
  let h := finiteSymmetricTestC0 q hq.continuous hqK
  let gc := symmetricGeneratorC0 η χ hχ hχS hχK
  let gh := symmetricGeneratorC0 η q hq hqS hqK
  have hcx : c x = 1 := hnear.eq_of_nhds
  have hhx : h x = v x := by
    change χ x.val * u x.val = v x
    rw [show χ x.val = 1 from hcx, one_mul, hv x]
  have hgc : gc x = 0 := by
    change symmetricGeneratorExtension η χ x.val = 0
    rw [symmetricGeneratorExtension_congr_of_eventuallyEq η hχ contDiff_const hχS
      (fun _ _ => rfl) hnear, symmetricGeneratorExtension_one]
  have hqnear : q =ᶠ[𝓝 x.val] u := hnear.mono fun z hz => by
    change χ z * u z = u z
    rw [show χ z = 1 from hz, one_mul]
  have hghx : gh x = symmetricGeneratorExtension η u x.val :=
    symmetricGeneratorExtension_congr_of_eventuallyEq η hq hu hqS huS hqnear
  have hprod (y : WFin N) : h y = c y * v y := by
    change χ y.val * u y.val = χ y.val * v y
    rw [hv y]
  have hχle (y : WFin N) : c y ≤ 1 := orbitRadialCutoff_le_one r y.val
  have htA := ((tendsto_generator_apply η x hgen).sub
    (tendsto_generator_apply η x (finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric_C2 η
      hq hqS hqK))).norm
  have htB := ((tendsto_generator_apply η x (finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric_C2 η
    hχ hχS hχK)).neg).const_mul ‖v‖
  change Tendsto (fun t : Time => ‖(t : ℝ)⁻¹ * (F.operator t v x - v x) -
    (t : ℝ)⁻¹ * (F.operator t h x - h x)‖) (𝓝[>] (0 : Time)) (𝓝 ‖g x - gh x‖) at htA
  change Tendsto (fun t : Time => ‖v‖ * (-((t : ℝ)⁻¹ * (F.operator t c x - c x))))
    (𝓝[>] (0 : Time)) (𝓝 (‖v‖ * (-gc x))) at htB
  rw [hgc, neg_zero, mul_zero] at htB
  have hzero := le_of_tendsto_of_tendsto htA htB (by
    filter_upwards with t
    rw [hhx, hcx, ← mul_sub, sub_sub_sub_cancel_right, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr t.coe_nonneg)]
    calc
      _ ≤ (t : ℝ)⁻¹ * (‖v‖ * (1 - F.operator t c x)) :=
        mul_le_mul_of_nonneg_left (norm_operator_cutoff_remainder η t x v h c hprod hχle)
          (inv_nonneg.mpr t.coe_nonneg)
      _ = _ := by ring)
  have he := sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  exact he.trans hghx

end ISDE.Finite
