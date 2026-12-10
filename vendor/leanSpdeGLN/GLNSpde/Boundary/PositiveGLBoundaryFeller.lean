module

public import GLNSpde.Boundary.PositiveGLBoundaryKernel
public import GLNSpde.Boundary.PositiveOrbitalEscape
public import GLNSpde.Finite.ClosedGLFeller

/-! The positive boundary semigroup is Feller on functions vanishing at infinity. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ZeroAtInfty BoundedContinuousFunction

namespace GLNSpde
open Draft
open OrbitalBeta.Foundations

private def firstProjectionCutoff (D : ℝ) : WPlus 1 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (1 - max 0 (x.val 0 - D)), by
      have hc : Continuous (fun x : WPlus 1 => x.val 0) := (continuous_apply 0).comp continuous_subtype_val
      exact continuous_const.max (continuous_const.sub (continuous_const.max (hc.sub continuous_const)))⟩ 1 (by
      intro x y
      rw [Real.dist_eq, abs_le]
      have hg (z : WPlus 1) : max 0 (1 - max 0 (z.val 0 - D)) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (le_max_left _ _))⟩
      change -(1 : ℝ) ≤ max 0 (1 - max 0 (x.val 0 - D)) - max 0 (1 - max 0 (y.val 0 - D)) ∧
        max 0 (1 - max 0 (x.val 0 - D)) - max 0 (1 - max 0 (y.val 0 - D)) ≤ 1
      exact ⟨by linarith [(hg x).1, (hg y).2], by linarith [(hg x).2, (hg y).1]⟩)

private theorem firstProjectionCutoff_mem (D : ℝ) (x : WPlus 1) :
    firstProjectionCutoff D x ∈ Icc (0 : ℝ) 1 := by
  change max 0 (1 - max 0 (x.val 0 - D)) ∈ Icc (0 : ℝ) 1
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (le_max_left _ _))⟩

private theorem firstProjectionCutoff_eq_one {D : ℝ} {x : WPlus 1} (h : x.val 0 ≤ D) :
    firstProjectionCutoff D x = 1 := by
  change max 0 (1 - max 0 (x.val 0 - D)) = 1
  rw [max_eq_left (sub_nonpos.mpr h), sub_zero, max_eq_right zero_le_one]

private theorem firstProjectionCutoff_eq_zero {D : ℝ} {x : WPlus 1} (h : D + 1 ≤ x.val 0) :
    firstProjectionCutoff D x = 0 := by
  change max 0 (1 - max 0 (x.val 0 - D)) = 0
  rw [max_eq_right (show 0 ≤ x.val 0 - D by linarith), max_eq_left (by linarith)]

private theorem integral_firstProjectionCutoff_mem (D : ℝ) (μ : Measure (WPlus 1))
    [IsProbabilityMeasure μ] : (∫ x, firstProjectionCutoff D x ∂μ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (firstProjectionCutoff_mem D x).1), ?_⟩
  have h := integral_mono_of_nonneg (ae_of_all μ fun x => (firstProjectionCutoff_mem D x).1)
    (integrable_const (1 : ℝ)) (ae_of_all μ fun x => (firstProjectionCutoff_mem D x).2)
  simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using h

private theorem integral_kernel_comp_bcf {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    (P : Kernel X Y) (Q : Kernel Y Z) [IsMarkovKernel P] [IsMarkovKernel Q]
    (f : Z →ᵇ ℝ) (x : X) :
    (∫ z, f z ∂(Q ∘ₖ P) x) = ∫ y, (∫ z, f z ∂Q y) ∂P x := by
  apply Kernel.integral_comp
  exact (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
    (ae_of_all _ fun z => f.norm_coe_le_norm z)

private theorem firstProjectionCutoff_integral_ge (v : UpsilonPlus) {R : ℝ} (hR : 0 ≤ R)
    (hv : v.val.2 ≤ R) :
    1 / 2 ≤ ∫ x, firstProjectionCutoff (2 * R + 1) x ∂glPositiveOrbitalBoundaryLink 0 v := by
  let μ := glPositiveOrbitalBoundaryLink 0 v
  let D := 2 * R + 1
  have hD : 0 < D := by dsimp [D]; linarith
  have hmeas : Measurable (fun x : WPlus 1 => x.val 0) := (measurable_pi_apply 0).comp measurable_subtype_coe
  have hLp := memLp_two_id_finiteDiagonalLaw glOrbitalTheta (positiveOrbitalParameter v)
  have hi' : Integrable id (μ.map (fun x => x.val 0)) := by
    rw [glPositiveOrbital_firstLaw]
    exact hLp.integrable (by norm_num)
  have hi : Integrable (fun x : WPlus 1 => x.val 0) μ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hmeas.aemeasurable).mp hi'
  have hmean : (∫ x, x.val 0 ∂μ) = v.val.2 := by
    have he := integral_map (μ := μ) (f := id) hmeas.aemeasurable measurable_id.aestronglyMeasurable
    rw [glPositiveOrbital_firstLaw] at he
    simp only [id_eq] at he
    rw [← he]
    exact integral_id_finiteDiagonalLaw glOrbitalTheta (positiveOrbitalParameter v)
  let E : Set (WPlus 1) := {x | D < x.val 0}
  have hE : MeasurableSet E := hmeas measurableSet_Ioi
  have htail : μ.real E ≤ 1 / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x => x.property.2 0) hi D
    rw [hmean] at ht
    have he := measureReal_mono (μ := μ) (show E ⊆ {x | D ≤ x.val 0} from
      fun x hx => (show D < x.val 0 from hx).le) (measure_ne_top _ _)
    have h' := (mul_le_mul_of_nonneg_left he hD.le).trans (ht.trans hv)
    nlinarith [measureReal_nonneg (μ := μ) (s := E)]
  have hcomp : (1 / 2 : ℝ) ≤ μ.real Eᶜ := by
    rw [measureReal_compl hE, show μ.real univ = 1 by simp [measureReal_def]]
    linarith
  refine hcomp.trans ?_
  have hf : Integrable (firstProjectionCutoff D) μ := (integrable_const (1 : ℝ)).mono'
    (firstProjectionCutoff D).continuous.measurable.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (firstProjectionCutoff_mem D x).1]
      exact (firstProjectionCutoff_mem D x).2)
  have htest : (∫ x, Eᶜ.indicator (fun _ => (1 : ℝ)) x ∂μ) ≤ ∫ x, firstProjectionCutoff D x ∂μ := by
    apply integral_mono ((integrable_const _).indicator hE.compl) hf
    intro x
    by_cases hx : x ∈ Eᶜ
    · rw [indicator_of_mem hx, firstProjectionCutoff_eq_one (le_of_not_gt hx)]
    · rw [indicator_of_notMem hx]
      exact (firstProjectionCutoff_mem D x).1
  simpa only [integral_indicator_const (1 : ℝ) hE.compl, smul_eq_mul, mul_one] using htest

private theorem boundaryFeller_massDomination (R : ℝ) (hR : 0 ≤ R)
    (ν : Measure UpsilonPlus) [IsProbabilityMeasure ν] :
    (1 / 2 : ℝ) * ν.real {v | v.val.2 ≤ R} ≤
      ∫ v, (∫ x, firstProjectionCutoff (2 * R + 1) x ∂glPositiveOrbitalBoundaryLink 0 v) ∂ν := by
  let E : Set UpsilonPlus := {v | v.val.2 ≤ R}
  have hE : MeasurableSet E := (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const).measurableSet
  let f := firstProjectionCutoff (2 * R + 1)
  let g (v : UpsilonPlus) := ∫ x, f x ∂glPositiveOrbitalBoundaryLink 0 v
  have hgm : Continuous g := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuous_glPositiveOrbitalBoundaryLink 0)
  have hg (v : UpsilonPlus) : g v ∈ Icc (0 : ℝ) 1 :=
    integral_firstProjectionCutoff_mem _ (glPositiveOrbitalBoundaryLink 0 v)
  have hi : Integrable g ν := (integrable_const (1 : ℝ)).mono' hgm.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg x).1]; exact (hg x).2)
  have h := integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hE) hi (fun v => by
    by_cases hv : v ∈ E
    · rw [indicator_of_mem hv]
      exact firstProjectionCutoff_integral_ge v hR hv
    · rw [indicator_of_notMem hv]
      exact (hg v).1)
  rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm] at h
  exact h

/-- The boundary transition mass of a bounded enhanced mass sublevel
vanishes at infinity, uniformly over every bounded time interval. -/
theorem glPositiveBoundaryKernel_uniformCompactMass (θ : ℝ) (T : Time) (R : ℝ) (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : UpsilonPlus in cocompact UpsilonPlus, ∀ t ≤ T,
      (glPositiveBoundaryKernel θ t v).real {w | w.val.2 ≤ R} < ε := by
  let D := 2 * R + 1
  let f := firstProjectionCutoff D
  obtain ⟨S, hS⟩ := closedGLTransitionAction_uniformTail θ f T (denseRange_strictWPlus_val _)
    (fun δ hδ => ⟨D+1, fun y hy => by rw [firstProjectionCutoff_eq_zero hy.le, norm_zero]; exact hδ⟩)
    (ε / 4) (by positivity)
  let K : Set (WPlus 1) := {x | x.val 0 ≤ S}
  have hKm : MeasurableSet K := (isClosed_le ((continuous_apply 0).comp continuous_subtype_val) continuous_const).measurableSet
  have hK := glPositiveOrbitalBoundaryLink_compact_escape 0 (compact_GL_largestSublevel (n := 0) S)
  filter_upwards [(tendsto_order.mp hK).2 (ε / 4) (by positivity)] with v hv
  intro t ht
  let Q := glPositiveBoundaryKernel θ t v
  have hdom := boundaryFeller_massDomination R hR Q
  have hEq : (∫ w, (∫ x, f x ∂glPositiveOrbitalBoundaryLink 0 w) ∂Q) =
      ∫ a, closedGLTransitionAction θ t f a ∂glPositiveOrbitalBoundaryLink 0 v := by
    rw [← integral_kernel_comp_bcf (glPositiveBoundaryKernel θ t) (glPositiveOrbitalBoundaryLink 0) f,
      glPositiveBoundaryKernel_intertwines, integral_kernel_comp_bcf]
    simp_rw [closedGLTransitionKernel_integral]
  rw [hEq] at hdom
  let g := closedGLTransitionAction θ t f
  have hg (a : WPlus 1) : g a ∈ Icc (0 : ℝ) 1 := by
    change closedGLTransitionAction θ t f a ∈ Icc (0 : ℝ) 1
    rw [← closedGLTransitionKernel_integral]
    exact integral_firstProjectionCutoff_mem _ (closedGLTransitionKernel θ t a)
  have hgi : Integrable g (glPositiveOrbitalBoundaryLink 0 v) := (integrable_const (1 : ℝ)).mono'
    (continuous_closedGLTransitionAction θ t f).measurable.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg x).1]; exact (hg x).2)
  have hI := integral_mono hgi ((integrable_const (ε / 4)).add ((integrable_const (1 : ℝ)).indicator hKm))
    (fun x => show g x ≤ (ε / 4 + K.indicator (fun _ => (1 : ℝ)) x) from by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        linarith [(hg x).2]
      · rw [indicator_of_notMem hx, add_zero]
        have hh := hS x t ht (lt_of_not_ge hx)
        change ‖g x‖ < ε / 4 at hh
        rw [Real.norm_of_nonneg (hg x).1] at hh
        exact hh.le)
  have hs : (∫ x, (ε / 4 + K.indicator (fun _ => (1 : ℝ)) x) ∂glPositiveOrbitalBoundaryLink 0 v) =
      ε / 4 + (glPositiveOrbitalBoundaryLink 0 v).real K := by
    rw [integral_add (f := fun _ => ε / 4) (integrable_const _) ((integrable_const (1 : ℝ)).indicator hKm),
      integral_indicator_const _ hKm, integral_const]
    simp [measureReal_def]
  have hI' : (∫ x, g x ∂glPositiveOrbitalBoundaryLink 0 v) ≤
      ε / 4 + (glPositiveOrbitalBoundaryLink 0 v).real K := hI.trans_eq hs
  change (glPositiveOrbitalBoundaryLink 0 v).real K < ε / 4 at hv
  linarith only [hdom, hI', hv]

private theorem glBoundaryFunction_tail (f : C₀(UpsilonPlus, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v : UpsilonPlus, R < v.val.2 → ‖f v‖ < ε := by
  have h := (Metric.tendsto_nhds.mp (zero_at_infty f)) ε hε
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp h
  have hc : Continuous (fun v : UpsilonPlus => v.val.2) := continuous_snd.comp continuous_subtype_val
  obtain ⟨r, hr⟩ := (hK.image hc).bddAbove
  refine ⟨max 0 r, le_max_left _ _, fun v hv => ?_⟩
  have hx : v ∈ Kᶜ := fun h' => (not_lt_of_ge ((hr (mem_image_of_mem _ h')).trans (le_max_right _ _))) hv
  have hh := hsub hx
  change dist (f v) 0 < ε at hh
  rwa [dist_zero_right] at hh

private def glBoundaryAction (θ : ℝ) (t : Time) (f : C₀(UpsilonPlus, ℝ)) (v : UpsilonPlus) : ℝ :=
  ∫ w, f w ∂glPositiveBoundaryKernel θ t v

private theorem glBoundaryAction_joint (θ : ℝ) (f : C₀(UpsilonPlus, ℝ)) :
    Continuous (fun q : Time × UpsilonPlus => glBoundaryAction θ q.1 f q.2) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.toBCF).comp
    (glPositiveBoundaryKernel_joint θ)

private theorem glBoundaryAction_zero (θ : ℝ) (f : C₀(UpsilonPlus, ℝ)) (v : UpsilonPlus) :
    glBoundaryAction θ 0 f v = f v := by
  unfold glBoundaryAction
  rw [glPositiveBoundaryKernel_zero, Kernel.id_apply]
  exact integral_dirac (fun w => f w) v

private theorem glBoundaryAction_uniformTail (θ : ℝ) (f : C₀(UpsilonPlus, ℝ)) (T : Time)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : UpsilonPlus in cocompact UpsilonPlus, ∀ t ≤ T, ‖glBoundaryAction θ t f v‖ < ε := by
  obtain ⟨R, hR, htail⟩ := glBoundaryFunction_tail f (half_pos hε)
  let C := ‖f‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hlim := glPositiveBoundaryKernel_uniformCompactMass θ T R hR (div_pos hε (by positivity : 0 < 4 * C))
  filter_upwards [hlim] with v hv
  intro t ht
  let Q := glPositiveBoundaryKernel θ t v
  let K : Set UpsilonPlus := {w | w.val.2 ≤ R}
  have hK : MeasurableSet K := (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const).measurableSet
  have hi : Integrable (fun w => ‖f w‖) Q := (integrable_const ‖f‖).mono'
    f.continuous.norm.measurable.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (f.toBCF.norm_coe_le_norm x))
  have hb : (∫ w, ‖f w‖ ∂Q) ≤ ∫ w, ε / 2 + K.indicator (fun _ => C) w ∂Q := by
    apply integral_mono hi ((integrable_const _).add ((integrable_const C).indicator hK))
    intro w
    change ‖f w‖ ≤ ε / 2 + K.indicator (fun _ => C) w
    by_cases hw : w ∈ K
    · rw [indicator_of_mem hw]
      have hn : ‖f w‖ ≤ ‖f‖ := f.toBCF.norm_coe_le_norm w
      exact hn.trans (by dsimp [C]; linarith only [hε])
    · rw [indicator_of_notMem hw, add_zero]
      exact (htail w (lt_of_not_ge hw)).le
  have he : (∫ w, ε / 2 + K.indicator (fun _ => C) w ∂Q) = ε / 2 + Q.real K * C := by
    rw [integral_add (f := fun _ => ε / 2) (integrable_const _) ((integrable_const C).indicator hK),
      integral_const, integral_indicator_const _ hK]
    simp [measureReal_def]
  rw [he] at hb
  have hm : Q.real K * C < ε / 4 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp (hv t ht)
    change Q.real K * (4 * C) < ε at h
    linarith only [h]
  exact (norm_integral_le_integral_norm _).trans_lt (hb.trans_lt (by linarith only [hm, hε]))

/-- The actual boundary semigroup. Its finite projections are the literal
closed finite Gaussian Doob evolutions linked by Haar corners. -/
def glPositiveBoundarySemigroup (θ : ℝ) : HuaPickrell.MarkovSemigroup UpsilonPlus where
  kernel := glPositiveBoundaryKernel θ
  isMarkov := glPositiveBoundaryKernel_markov θ
  zero := glPositiveBoundaryKernel_zero θ
  add s t := (glPositiveBoundaryKernel_comp θ s t).symm

set_option maxHeartbeats 900000 in
attribute [local irreducible] glPositiveBoundaryKernel in
/-- The constructed positive GL boundary semigroup is strongly continuous
in the uniform norm on continuous functions vanishing at infinity. -/
theorem glPositiveBoundarySemigroup_isFeller (θ : ℝ) : HuaPickrell.IsFeller (glPositiveBoundarySemigroup θ) := by
  intro f
  let g (t : Time) : C₀(UpsilonPlus, ℝ) :=
    ⟨⟨glBoundaryAction θ t f, (glBoundaryAction_joint θ f).comp (continuous_const.prodMk continuous_id)⟩, by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [glBoundaryAction_uniformTail θ f t hε] with v hv
      rw [dist_zero_right]
      exact hv t le_rfl⟩
  refine ⟨g, fun _ _ => rfl, ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (Metric.tendstoUniformly_iff.mpr ?_)⟩
  intro ε hε
  have hu := glBoundaryAction_uniformTail θ f 1 (show 0 < ε / 4 by positivity)
  obtain ⟨K, hK, htail⟩ := mem_cocompact.mp hu
  have hc : Continuous (fun q : Time × UpsilonPlus => glBoundaryAction θ q.1 f q.2 - f q.2) :=
    (glBoundaryAction_joint θ f).sub (f.continuous.comp continuous_snd)
  have he : ∀ᶠ t : Time in 𝓝 0, ∀ v ∈ K, ‖glBoundaryAction θ t f v - f v‖ < ε / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro v _
    have ht0 : ‖glBoundaryAction θ 0 f v - f v‖ < ε / 2 := by
      rw [glBoundaryAction_zero, sub_self, norm_zero]
      exact half_pos hε
    exact hc.norm.continuousAt.tendsto.eventually (Iio_mem_nhds ht0)
  filter_upwards [he, Iio_mem_nhds (by norm_num : (0 : Time) < 1)] with t ht ht1
  intro v
  rw [dist_comm, dist_eq_norm]
  change ‖glBoundaryAction θ t f v - f v‖ < ε
  by_cases hv : v ∈ K
  · exact (ht v hv).trans (half_lt_self hε)
  · have ha := htail hv t ht1.le
    have hb := htail hv 0 (by norm_num)
    rw [glBoundaryAction_zero] at hb
    exact (norm_sub_le _ _).trans_lt (by linarith only [ha, hb, hε])

end GLNSpde
