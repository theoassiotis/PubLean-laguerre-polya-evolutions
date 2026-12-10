module

public import GLNSpde.Boundary.PositiveGLFixedTimeUniform
import GLNSpde.Boundary.PositiveOrbitalEscape
import GLNSpde.Finite.ClosedGLFeller
import OrbitalBeta.Foundations.DirichletTraceBranching

/-! Exact scalar Dirichlet traces of all finite positive Haar projections.
This supplies the scalar reduction for finite compact escape in the
generator-approximation input to Proposition 2.4. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology BoundedContinuousFunction ZeroAtInfty

namespace GLNSpde
open Draft OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

/-- Taking a Dirichlet trace of a positive Haar corner gives the trace
of the original upper row, with the weights at the upper rank. -/
theorem glPositiveFiniteOrbital_dirichletTrace (k m : ℕ) (x : WPlus (k+m+1)) :
    (dirichletTraceKernel glOrbitalTheta k).comap glOrbitalRow continuous_glOrbitalRow.measurable ∘ₘ
      glPositiveDownRowKernel k m x =
      dirichletTraceKernel glOrbitalTheta (k+m) (glOrbitalRow x) := by
  let μ := glPositiveDownRowKernel k m x
  let K := dirichletTraceKernel glOrbitalTheta k
  change μ.bind (fun y => K (glOrbitalRow y)) = _
  have he := Measure.bind_map (m := μ) (g := K)
    continuous_glOrbitalRow.measurable.aemeasurable K.aemeasurable
  refine he.symm.trans ?_
  change K ∘ₘ (glPositiveDownRowKernel k m x).map glOrbitalRow = _
  rw [glPositiveDownRowKernel_map_signed]
  change (dirichletTraceKernel glOrbitalTheta k ∘ₖ
    downRowKernel (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) k m) (glOrbitalRow x) = _
  rw [dirichletTraceKernel_comp_downRowKernel]

/-- A finite positive projected row with bounded top entry forces its
Dirichlet trace into the same upper half-line. -/
theorem glPositiveFiniteOrbital_top_le_trace (k m : ℕ) (x : WPlus (k+m+1)) (R : ℝ) :
    glPositiveDownRowKernel k m x {y | y.val 0 ≤ R} ≤
      dirichletTraceKernel glOrbitalTheta (k+m) (glOrbitalRow x) (Iic R) := by
  have hE : MeasurableSet {y : WPlus (k+1) | y.val 0 ≤ R} :=
    (isClosed_le ((continuous_apply (0 : Fin (k+1))).comp continuous_subtype_val)
      continuous_const).measurableSet
  let K := (dirichletTraceKernel glOrbitalTheta k).comap glOrbitalRow
    continuous_glOrbitalRow.measurable
  rw [← glPositiveFiniteOrbital_dirichletTrace k m x, Measure.bind_apply measurableSet_Iic
    (Kernel.aemeasurable _), ← lintegral_indicator_one hE]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ {y : WPlus (k+1) | y.val 0 ≤ R}
  · rw [indicator_of_mem hy]
    change 1 ≤ K y (Iic R)
    have hsupport : ∀ᵐ z ∂K y, z ≤ R := by
      change ∀ᵐ z ∂dirichletTraceKernel glOrbitalTheta k (glOrbitalRow y), z ≤ R
      rw [dirichletTraceKernel_apply]
      exact (dirichletTrace_ae_mem_Icc glOrbitalTheta k (glOrbitalRow y)).mono
        (fun z hz => hz.2.trans hy)
    exact le_of_eq ((mem_ae_iff_prob_eq_one measurableSet_Iic).mp hsupport).symm
  · rw [indicator_of_notMem hy]
    exact zero_le

/-- At rank one the row projection itself is the upper-row scalar
Dirichlet trace. -/
theorem glPositiveFiniteOrbital_firstTrace (m : ℕ) (x : WPlus (0+m+1)) :
    (glPositiveDownRowKernel 0 m x).map (fun y => y.val 0) =
      dirichletTraceKernel glOrbitalTheta (0+m) (glOrbitalRow x) := by
  rw [← glPositiveFiniteOrbital_dirichletTrace 0 m x]
  let g (y : WPlus 1) := y.val 0
  have hm : Measurable g := (measurable_pi_apply 0).comp measurable_subtype_coe
  rw [← Measure.bind_dirac_eq_map _ hm]
  apply Measure.bind_congr_right
  filter_upwards [] with y
  change Measure.dirac (g y) = dirichletTraceKernel glOrbitalTheta 0 (glOrbitalRow y)
  rw [dirichletTraceKernel_apply, ← finiteBottomKernel_dirichlet, finiteBottomKernel_zero]
  rfl

/-- The finite Dirichlet trace is homogeneous under nonnegative dilation. -/
theorem glPositiveFiniteOrbital_trace_dilation {m : ℕ} (x : WPlus (m+1))
    (c : ℝ) (hc : 0 ≤ c) :
    let y : WPlus (m+1) := ⟨fun i => c * x.val i,
      fun _ _ h => mul_le_mul_of_nonneg_left (x.property.1 h) hc,
      fun i => mul_nonneg hc (x.property.2 i)⟩
    dirichletTraceKernel glOrbitalTheta m (glOrbitalRow y) =
      (dirichletTraceKernel glOrbitalTheta m (glOrbitalRow x)).map (fun v => c * v) := by
  intro y
  rw [dirichletTraceKernel_apply, dirichletTraceKernel_apply]
  have hm : Measurable (fun v : ℝ => c * v) := measurable_const.mul measurable_id
  rw [Measure.map_map hm (measurable_weightedTrace (glOrbitalRow x).val)]
  congr 1
  funext w
  simp only [weightedTrace, glOrbitalRow, Function.comp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private def rankOneCutoff (R : ℝ) : WPlus 1 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => max 0 (min 1 (R + 1 - y.val 0)))
    (continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val))))
    1 (fun y => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))

private theorem rankOneCutoff_lower (R : ℝ) (y : WPlus 1) :
    ({a : WPlus 1 | a.val 0 ≤ R}).indicator (fun _ => (1 : ℝ)) y ≤ rankOneCutoff R y := by
  by_cases h : y ∈ {a : WPlus 1 | a.val 0 ≤ R}
  · rw [indicator_of_mem h]
    change 1 ≤ max 0 (min 1 (R + 1 - y.val 0))
    change y.val 0 ≤ R at h
    exact (le_min le_rfl (by linarith)).trans (le_max_right _ _)
  · rw [indicator_of_notMem h]
    exact le_max_left _ _

private theorem rankOneCutoff_upper (R : ℝ) (y : WPlus 1) :
    rankOneCutoff R y ≤ ({a : WPlus 1 | a.val 0 ≤ R + 1}).indicator (fun _ => (1 : ℝ)) y := by
  by_cases h : y ∈ {a : WPlus 1 | a.val 0 ≤ R + 1}
  · rw [indicator_of_mem h]
    exact max_le zero_le_one (min_le_left _ _)
  · rw [indicator_of_notMem h]
    change max 0 (min 1 (R + 1 - y.val 0)) ≤ 0
    change ¬ y.val 0 ≤ R + 1 at h
    exact max_le le_rfl ((min_le_right _ _).trans (by linarith))

private theorem leftTrace_measure_le_cutoff (R : ℝ) (μ : Measure (WPlus 1)) [IsProbabilityMeasure μ] :
    μ.real {y | y.val 0 ≤ R} ≤ ∫ y, rankOneCutoff R y ∂μ := by
  have hE : MeasurableSet {y : WPlus 1 | y.val 0 ≤ R} :=
    (isClosed_le ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val) continuous_const).measurableSet
  have h := integral_mono ((integrable_const (1 : ℝ)).indicator hE) ((rankOneCutoff R).integrable μ)
    (rankOneCutoff_lower R)
  simpa only [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one] using h

private theorem cutoff_integral_le_leftTrace (R : ℝ) (μ : Measure (WPlus 1)) [IsProbabilityMeasure μ] :
    (∫ y, rankOneCutoff R y ∂μ) ≤ μ.real {y | y.val 0 ≤ R + 1} := by
  have hE : MeasurableSet {y : WPlus 1 | y.val 0 ≤ R + 1} :=
    (isClosed_le ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val) continuous_const).measurableSet
  have h := integral_mono ((rankOneCutoff R).integrable μ) ((integrable_const (1 : ℝ)).indicator hE)
    (rankOneCutoff_upper R)
  simpa only [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one] using h

set_option maxHeartbeats 800000 in
/-- Uniform escape of high-rank scalar Haar traces when normalized mass
escapes. Scale down to a fixed mass shell and apply compact-uniform
convergence to the rank-one boundary link there. -/
theorem glPositiveFiniteOrbital_trace_escape {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, ∀ x : WPlus (j+1), M ≤ (glFiniteEnhancedRow x).val.2 →
      (dirichletTraceKernel glOrbitalTheta j (glOrbitalRow x)).real (Iic R) < ε := by
  let E : Set (WPlus 1) := {y | y.val 0 ≤ R + 1}
  have hE : IsCompact E := compact_GL_largestSublevel (n := 0) _
  obtain ⟨K, hK, hKS⟩ := mem_cocompact.mp
    ((tendsto_order.mp (glPositiveOrbitalBoundaryLink_compact_escape 0 hE)).2 _ (half_pos hε))
  obtain ⟨B, hB⟩ := (hK.image (continuous_snd.comp continuous_subtype_val)).bddAbove
  let M := max 1 (B + 1)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨M, ?_⟩
  filter_upwards [glPositiveFiniteOrbitalLaw_uniform_mass 0 (rankOneCutoff R) M (ε/2) (half_pos hε)] with j hj
  have hLocal : ∀ x : WPlus (0+j+1), M ≤ (glFiniteEnhancedRow x).val.2 →
      (dirichletTraceKernel glOrbitalTheta (0+j) (glOrbitalRow x)).real (Iic R) < ε := by
    intro x hx
    let C := (glFiniteEnhancedRow x).val.2
    have hC : 0 < C := hM.trans_le hx
    let c := M / C
    have hc : 0 ≤ c := (div_pos hM hC).le
    have hc₁ : c ≤ 1 := (div_le_one₀ hC).mpr hx
    let y : WPlus (0+j+1) := ⟨fun i => c * x.val i,
      fun _ _ h => mul_le_mul_of_nonneg_left (x.property.1 h) hc,
      fun i => mul_nonneg hc (x.property.2 i)⟩
    have hmass : (glFiniteEnhancedRow y).val.2 = M := by
      change (∑ i, (c * x.val i) / ((0+j+1 : ℕ) : ℝ)) = M
      rw [show (∑ i, (c * x.val i) / ((0+j+1 : ℕ) : ℝ)) = c * C by
        change _ = c * (∑ i : Fin (0+j+1), x.val i / ((0+j+1 : ℕ) : ℝ))
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => mul_div_assoc c (x.val i) _)]
      exact div_mul_cancel₀ _ hC.ne'
    have hOut : glFiniteEnhancedRow y ∉ K := by
      intro hmem
      have hb := hB (mem_image_of_mem _ hmem)
      change (glFiniteEnhancedRow y).val.2 ≤ B at hb
      rw [hmass] at hb
      linarith [le_max_right 1 (B+1)]
    have hb := (cutoff_integral_le_leftTrace R (glPositiveOrbitalBoundaryLink 0 (glFiniteEnhancedRow y))).trans_lt (hKS hOut)
    have hclose := hj y hmass.le
    have hY := leftTrace_measure_le_cutoff R (glPositiveDownRowKernel 0 j y)
    change |(∫ z, rankOneCutoff R z ∂glPositiveDownRowKernel 0 j y) -
      (∫ z, rankOneCutoff R z ∂glPositiveOrbitalBoundaryLink 0 (glFiniteEnhancedRow y))| < ε/2 at hclose
    have hsmall : (glPositiveDownRowKernel 0 j y).real {z | z.val 0 ≤ R} < ε := by
      linarith only [hY, hb, (abs_lt.mp hclose).2]
    have he : (dirichletTraceKernel glOrbitalTheta (0+j) (glOrbitalRow y)).real (Iic R) =
        (glPositiveDownRowKernel 0 j y).real {z | z.val 0 ≤ R} := by
      have hm : Measurable (fun z : WPlus 1 => z.val 0) :=
        (measurable_pi_apply 0).comp measurable_subtype_coe
      rw [← glPositiveFiniteOrbital_firstTrace, measureReal_def, measureReal_def,
        Measure.map_apply hm measurableSet_Iic]
      rfl
    have hcomp : (dirichletTraceKernel glOrbitalTheta (0+j) (glOrbitalRow x)).real (Iic R) ≤
        (dirichletTraceKernel glOrbitalTheta (0+j) (glOrbitalRow y)).real (Iic R) := by
      rw [show dirichletTraceKernel glOrbitalTheta (0+j) (glOrbitalRow y) =
          (dirichletTraceKernel glOrbitalTheta (0+j) (glOrbitalRow x)).map (fun v => c * v) from
        glPositiveFiniteOrbital_trace_dilation x c hc]
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (show Measurable (fun v : ℝ => c * v) from measurable_const.mul measurable_id)
          measurableSet_Iic]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun z hz =>
        (mul_le_mul_of_nonneg_left hz hc).trans (mul_le_of_le_one_left hR hc₁)))
    exact hcomp.trans_lt (he ▸ hsmall)
  exact (congrArg (fun l : ℕ => ∀ x : WPlus (l+1), M ≤ (glFiniteEnhancedRow x).val.2 →
    (dirichletTraceKernel glOrbitalTheta l (glOrbitalRow x)).real (Iic R) < ε) (Nat.zero_add j)).mp hLocal

set_option maxHeartbeats 800000 in
/-- The all-start uniform approximation of the finite projection by the
enhanced positive projection, for a test vanishing at infinity. -/
theorem glPositiveFiniteOrbitalLaw_uniform_C0 (k : ℕ) (f : C₀(WPlus (k+1), ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x : WPlus (k+m+1),
      |(∫ y, f y ∂glPositiveDownRowKernel k m x) -
        (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x))| < ε := by
  let δ := ε / (8 * (‖f.toBCF‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hz : Tendsto (fun y => ‖f y‖) (cocompact (WPlus (k+1))) (𝓝 0) := by
    simpa only [norm_zero] using (zero_at_infty f).norm
  obtain ⟨K, hK, hKf⟩ := mem_cocompact.mp ((tendsto_order.mp hz).2 _ (by positivity : 0 < ε/8))
  have htest (μ : Measure (WPlus (k+1))) [IsProbabilityMeasure μ] (hμ : μ.real K < δ) :
      ‖∫ y, f y ∂μ‖ < ε/2 := by
    have hi : ‖∫ y in K, f y ∂μ‖ ≤ ‖f.toBCF‖ * μ.real K :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun y _ => f.toBCF.norm_coe_le_norm y)
    have ho : ‖∫ y in Kᶜ, f y ∂μ‖ ≤ ε/8 := by
      exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
        (fun y hy => (hKf hy).le)).trans
        ((mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)).trans_eq (mul_one _))
    have hd : ‖f.toBCF‖ * δ ≤ ε/8 := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [norm_nonneg f.toBCF]
    rw [← integral_add_compl hK.measurableSet (show Integrable (fun y => f y) μ from f.toBCF.integrable μ)]
    exact (norm_add_le _ _).trans (add_le_add (hi.trans
      ((mul_le_mul_of_nonneg_left hμ.le (norm_nonneg _)).trans hd)) ho) |>.trans_lt (by linarith)
  have hc : Continuous (fun y : WPlus (k+1) => y.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  obtain ⟨r, hr⟩ := (hK.image hc).bddAbove
  let R := max 0 r
  obtain ⟨M, hM⟩ := glPositiveFiniteOrbital_trace_escape (le_max_left 0 r) hδ
  obtain ⟨L, hL, hTail⟩ := mem_cocompact.mp
    ((tendsto_order.mp (glPositiveOrbitalBoundaryLink_compact_escape k hK)).2 _ hδ)
  obtain ⟨B, hB⟩ := (hL.image (continuous_snd.comp continuous_subtype_val)).bddAbove
  let A := max M B
  have hRanks : Tendsto (fun m : ℕ => k+m) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat k
  have hF := hRanks.eventually hM
  filter_upwards [hF, glPositiveFiniteOrbitalLaw_uniform_mass k f.toBCF A ε hε] with m hm ha
  intro x
  by_cases hx : (glFiniteEnhancedRow x).val.2 ≤ A
  · exact ha x hx
  · have hmass : M ≤ (glFiniteEnhancedRow x).val.2 := (le_max_left _ _).trans (le_of_not_ge hx)
    have hOut : glFiniteEnhancedRow x ∉ L := fun hmem =>
      hx ((hB (mem_image_of_mem _ hmem)).trans (le_max_right _ _))
    have hsub : K ⊆ {y : WPlus (k+1) | y.val 0 ≤ R} :=
      fun y hy => (hr (mem_image_of_mem _ hy)).trans (le_max_right _ _)
    have hfirst := (measureReal_mono hsub).trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (glPositiveFiniteOrbital_top_le_trace k m x R))
    have hfin := htest (glPositiveDownRowKernel k m x) (hfirst.trans_lt (hm x hmass))
    have hlim := htest (glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x)) (hTail hOut)
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans_lt (by linarith only [hfin, hlim])

end GLNSpde
