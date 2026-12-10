module

public import GLNSpde.Finite.MatrixGLSpectralExitProbability
public import GLNSpde.Finite.MatrixGLSpectralLocalCouplingExists
public import GLNSpde.Finite.ClosedGLMarkov

/-! Remove the spectral compact clocks in law. The comparison process
may vary with the stratum because its exact strict log law is fixed. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal

namespace GLNSpde
open Draft

private theorem matrix_map_apply_le_add_exception
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) {U V : Ω → E} (hU : Measurable U) (hV : Measurable V)
    {B : Set Ω} (h : ∀ᵐ ω ∂P, ω ∉ B → U ω = V ω)
    {A : Set E} (hA : MeasurableSet A) :
    P.map U A ≤ P.map V A + P B := by
  rw [Measure.map_apply hU hA, Measure.map_apply hV hA]
  refine (measure_mono_ae (t := V ⁻¹' A ∪ B) ?_).trans (measure_union_le _ _)
  filter_upwards [h] with ω hw hω
  by_cases hb : ω ∈ B
  · exact Or.inr hb
  · exact Or.inl (by change V ω ∈ A; rw [← hw hb]; exact hω)

private theorem matrix_clipPathLaw_tendsto {n : ℕ} (μ : PathLaw (WPlus n)) :
    Tendsto (fun k : ℕ => μ.map (clipContinuousPath (k : Time))) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp_rw [ProbabilityMeasure.toMeasure_map,
    integral_map (clipContinuousPath_continuous _).measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro k
    exact (f.continuous.measurable.comp (clipContinuousPath_continuous k).measurable).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all _ fun p => f.norm_coe_le_norm (clipContinuousPath k p)
  · apply ae_of_all
    intro p
    apply f.continuous.continuousAt.tendsto.comp
    rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK U _ hp
    obtain ⟨z, hz⟩ := hK.bddAbove
    obtain ⟨k, hk⟩ := exists_nat_ge z
    filter_upwards [eventually_ge_atTop k] with l hl t ht
    rw [clipContinuousPath_apply, min_eq_left ((hz ht).trans (hk.trans (by exact_mod_cast hl)))]
    exact hp ht

private theorem matrix_clipPathLaw_eq {n : ℕ} {μ ν : PathLaw (WPlus n)}
    (h : ∀ S : Time, μ.map (clipContinuousPath S) = ν.map (clipContinuousPath S)) :
    μ = ν := tendsto_nhds_unique (matrix_clipPathLaw_tendsto μ)
  ((matrix_clipPathLaw_tendsto ν).congr (fun k => (h k).symm))

private theorem matrix_clip_on_coupled_prefix
    {n : ℕ} {Ω : Type} (M : Ω → Path (ComplexMatrix n)) (m : ℕ) (S : Time)
    (ω : Ω) (Y : Path (StrictY n))
    (hzero : glGramCoordinates (fun t ω => M ω t) 0 ω ∈ spectralChartCompactStratum n m)
    (hcmp : ∀ t : Time, t/4 ≤ spectralChartStratumExit (fun t ω => M ω t) m (S/4) ω →
      spectralChartEdgeLogProcess (fun t ω => M ω t) t ω = (Y t).val)
    (hexit : spectralChartStratumExit (fun t ω => M ω t) m (S/4) ω = S/4) :
    clipContinuousPath S (glMatrix_edgeSpectrumPath (M ω)) =
      clipContinuousPath S (expReverseLogPath Y) := by
  ext t i
  rw [clipContinuousPath_apply, clipContinuousPath_apply]
  let s := min t S
  have ht : s/4 ≤ spectralChartStratumExit (fun t ω => M ω t) m (S/4) ω := by
    rw [hexit]
    exact div_le_div_of_nonneg_right (min_le_right t S) (by norm_num)
  have hc := congrFun (hcmp s ht) i.rev
  simp only [spectralChartEdgeLogProcess, spectralChartLogEdgePath, Fin.rev_rev] at hc
  change Real.exp (-(n : ℝ)*(s : ℝ)/2) * (glMatrix_sortedGram (M ω (s/4))).val i =
    Real.exp ((Y s).val i.rev)
  rw [← hc, Real.exp_sub, Real.exp_log
    ((spectralChartStratumExit_prefix_simple_positive (fun t ω => M ω t) m (S/4)
      ω (M ω).continuous hzero (s/4) ht).2 i)]
  rw [show -(n : ℝ) * (s : ℝ) / 2 = -((n : ℝ) * (s : ℝ) / 2) by ring, Real.exp_neg]
  ring

/-- Actual global identification on the original matrix probability
space from a simple positive start, with the source quarter time and edge
factor unchanged. -/
theorem glMatrix_edgeSpectrumLaw_eq_strict_of_actual
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (θ : ℝ) (x : StrictY n)
    (F : Filtration Time mΩ) (M : Ω → Path (ComplexMatrix n)) (hM : Measurable M)
    (hMa : StronglyAdapted F (fun t ω => M ω t))
    (B : MatrixDriver n → Ω → Path ℝ) (hB : isBrownianFamily P F B)
    (hinit : ∀ᵐ ω ∂P, spectralChartEdgeLogProcess (fun t ω => M ω t) 0 ω = x.val)
    (hzero : ∀ᶠ m in atTop, ∀ᵐ ω ∂P,
      glGramCoordinates (fun t ω => M ω t) 0 ω ∈ spectralChartCompactStratum n m)
    (hMI : ∀ i j T, TendstoInMeasure P (fun k => matrixItoSum M B i j T k) atTop
      (fun ω => M ω T i j - M ω 0 i j - timeIntegral (fun t => (θ : ℂ)*M ω t i j) T)) :
    P.map (glMatrix_edgeSpectrumPath ∘ M) = strictCanonicalPhysicalLaw θ x := by
  let q : Ω → Path (WPlus n) := glMatrix_edgeSpectrumPath ∘ M
  have hq : Measurable q := continuous_glMatrix_edgeSpectrumPath.measurable.comp hM
  let μ : PathLaw (WPlus n) := ⟨P.map q, by infer_instance⟩
  let ν := strictCanonicalPhysicalLaw θ x
  let ρ : Measure (Path (StrictY n)) := strictLogPathLaw θ x
  have hν : (ν : Measure (Path (WPlus n))) = ρ.map expReverseLogPath := by
    unfold ν ρ strictCanonicalPhysicalLaw strictLogPathLaw
    exact (Measure.map_map (measurable_expReverseLogPath n) strictLogPath_measurable).symm
  suffices μ = ν by exact congrArg ProbabilityMeasure.toMeasure this
  apply matrix_clipPathLaw_eq
  intro S
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  let f : Ω → Path (WPlus n) := clipContinuousPath S ∘ q
  let g : Path (StrictY n) → Path (WPlus n) := clipContinuousPath S ∘ expReverseLogPath
  have hf : Measurable f := (clipContinuousPath_continuous S).measurable.comp hq
  have hg : Measurable g := (clipContinuousPath_continuous S).measurable.comp
    (measurable_expReverseLogPath n)
  change (P.map q).map (clipContinuousPath S) A =
    (ν : Measure (Path (WPlus n))).map (clipContinuousPath S) A
  rw [hν, Measure.map_map (clipContinuousPath_continuous S).measurable hq,
    Measure.map_map (clipContinuousPath_continuous S).measurable (measurable_expReverseLogPath n)]
  change P.map f A = ρ.map g A
  have hbound : ∀ᶠ m in atTop,
      P.map f A ≤ ρ.map g A + ρ (matrixSpectralReferenceGood n m (S/4))ᶜ ∧
        ρ.map g A ≤ P.map f A + ρ (matrixSpectralReferenceGood n m (S/4))ᶜ := by
    filter_upwards [hzero] with m hm
    let R : Process Ω (ComplexMatrix n) := fun t ω => M ω t
    have hMI' : ∀ i j T, TendstoInMeasure P
        (fun k => rawGLMatrixItoSum R (fun a t ω => B a ω t) i j T k) atTop
        (fun ω => R T ω i j - R 0 ω i j - timeIntegral (fun t => (θ : ℂ)*R t ω i j) T) := by
      intro i j T
      have hsum (k : ℕ) : rawGLMatrixItoSum R (fun a t ω => B a ω t) i j T k =
          matrixItoSum M B i j T k := funext (rawGLMatrixItoSum_eq M B i j T k)
      simpa only [hsum, R] using hMI i j T
    obtain ⟨G, hG, hfull, Y, hYm, hYlaw, hcmp⟩ :=
      glMatrix_actualEdgeLog_exists_strictReference_onCompactPrefix
        (fun a t ω => B a ω t) hB.2.2.1 F (isBrownianFamily_stronglyAdapted hB)
        (isBrownianFamily_increment_indep hB) R hMa (fun ω => (M ω).continuous) m (S/4)
        (fun _ _ hab s t _ => isBrownianFamily_cross_increment_indep hB hab s t)
        (fun a b _ => isBrownianFamily_joint_increment_indep hB a b)
        θ x hm hinit hMI'
    let Q := P.comap (Subtype.val : G → Ω)
    change Q.map Y = ρ at hYlaw
    let E : Set G := Y ⁻¹' (matrixSpectralReferenceGood n m (S/4))ᶜ
    have hMP := fullMeasureTrace_inclusion P G hG hfull
    have hE : Q E = ρ (matrixSpectralReferenceGood n m (S/4))ᶜ := by
      rw [← hYlaw, Measure.map_apply hYm
        (isOpen_matrixSpectralReferenceGood n m (S/4)).measurableSet.compl]
    have h1 : Q.map (f ∘ Subtype.val) = P.map f := by
      rw [← Measure.map_map hf measurable_subtype_coe, hMP.map_eq]
    have h2 : Q.map (g ∘ Y) = ρ.map g := by
      rw [← Measure.map_map hg hYm, hYlaw]
    have heq : ∀ᵐ ω ∂Q, ω ∉ E → (f ∘ Subtype.val) ω = (g ∘ Y) ω := by
      filter_upwards [hcmp, hMP.quasiMeasurePreserving.ae hm] with ω hc hz
      intro he
      have hgood : Y ω ∈ matrixSpectralReferenceGood n m (S/4) := by
        simpa only [E, mem_preimage, mem_compl_iff, not_not] using he
      have hexit := spectralChartStratumExit_eq_horizon_of_logReference_bounds R m (S/4)
        ω.val (M ω.val).continuous hz (Y ω) hc
        (fun t ht => (hgood t ht).1) (fun t ht => (hgood t ht).2.1)
        (fun t ht => (hgood t ht).2.2)
      exact matrix_clip_on_coupled_prefix M m S ω.val (Y ω) hz hc hexit
    have hp := matrix_map_apply_le_add_exception Q (hf.comp measurable_subtype_coe)
      (hg.comp hYm) heq hA
    have hq' := matrix_map_apply_le_add_exception Q (hg.comp hYm)
      (hf.comp measurable_subtype_coe) (heq.mono fun _ h hb => (h hb).symm) hA
    simpa only [h1, h2, hE] using And.intro hp hq'
  have hlim := matrixSpectralReferenceBad_probability_tendsto_zero ρ (S/4)
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hlim)
      (hbound.mono fun _ h => h.1))
    (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hlim)
      (hbound.mono fun _ h => h.2))

end GLNSpde
