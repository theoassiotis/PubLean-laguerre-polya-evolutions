import ISDE.Theorem1_3Reduction
import ISDE.Finite.Proposition3_7
import ISDE.Approximation.UniformSplineProof

/-! The coherent finite initial laws and path-law limit for a random
enhanced start in the proof of Theorem 1.9, arXiv:2408.00717v2,
using the links and dense tests of Theorem 2.22 and Lemma 2.4. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

open ISDE.Finite ISDE.Approximation

/-- The coherent unscaled row law `m Λ⁽∞⁾ₙ` of the source proof. -/
noncomputable def coherentFiniteInitialLaw (m : ProbabilityMeasure OmegaPlus) (n : ℕ) :
    ProbabilityMeasure (WFin (n+1)) :=
  (positiveOrbitalProbabilityBoundary.identify m).val n

/-- The finite initial coordinates for the scaled equation (10). -/
noncomputable def coherentFiniteScaledInitialLaw (m : ProbabilityMeasure OmegaPlus) (n : ℕ) :
    ProbabilityMeasure (WFin (n+1)) := (coherentFiniteInitialLaw m n).map scaleFiniteRow

@[simp] theorem coe_coherentFiniteInitialLaw (m : ProbabilityMeasure OmegaPlus) (n : ℕ) :
    (coherentFiniteInitialLaw m n : Measure (WFin (n+1))) = positiveBoundaryLink n ∘ₘ m.toMeasure :=
  positiveOrbitalProbabilityBoundary.identify_apply m n

/-- The rows are consistent through every finite corner. -/
theorem positiveFiniteDACorner_comp_coherentFiniteInitialLaw (m : ProbabilityMeasure OmegaPlus)
    (k n : ℕ) (hkn : k ≤ n) :
    positiveFiniteDACorner k n hkn ∘ₘ (coherentFiniteInitialLaw m n).toMeasure =
      (coherentFiniteInitialLaw m k).toMeasure := by
  rw [coe_coherentFiniteInitialLaw, coe_coherentFiniteInitialLaw, Measure.comp_assoc,
    positiveFiniteDACorner_comp_boundary]

/-- Weak convergence of the embedded coherent finite rows to the mixed
boundary law, with its enhanced mass coordinate. -/
theorem tendsto_coherentFiniteInitialLaw_embedUnscaled (m : ProbabilityMeasure OmegaPlus) :
    Tendsto (fun n => (coherentFiniteInitialLaw m n).map embedUnscaled) atTop (𝓝 m) := by
  let ν n := (coherentFiniteInitialLaw m n).map embedUnscaled
  let B := positiveOrbitalProbabilityBoundary
  let D := Submodule.span ℝ (B.linkTests preservesC0_positiveBoundaryLink)
  apply probability_tendsto_of_integral_c0
  intro f
  apply probability_integral_tendsto_of_dense D dense_positiveBoundaryLinkTests _ f
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, u, rfl⟩ := hg
    let g := c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k) u
    let h (n : ℕ) := Nat.le_add_left k n
    let gN n := pullbackUnscaled (Nat.succ_pos (n+k)) g
    let uN n := c0Kernel (positiveFiniteDACorner k (n+k) (h n))
      (preservesC0_positiveFiniteDACorner k (n+k) (h n)) u
    have hgs (n : ℕ) : (∫ x, g x ∂(ν (n+k) : Measure OmegaPlus)) =
        integralC0 (coherentFiniteInitialLaw m (n+k)).toMeasure (gN n) := by
      change (∫ x, g x ∂((coherentFiniteInitialLaw m (n+k)).map embedUnscaled).toMeasure) = _
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map continuous_embedUnscaled.measurable.aemeasurable g.continuous.aestronglyMeasurable
    have hgm : (∫ x, g x ∂m.toMeasure) = ∫ x, u x ∂(coherentFiniteInitialLaw m k).toMeasure := by
      rw [coe_coherentFiniteInitialLaw]
      exact integral_c0Kernel_measure_comp (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k) m u
    have hum (n : ℕ) : integralC0 (coherentFiniteInitialLaw m (n+k)).toMeasure (uN n) =
        ∫ x, u x ∂(coherentFiniteInitialLaw m k).toMeasure := by
      change (∫ x, uN n x ∂(coherentFiniteInitialLaw m (n+k)).toMeasure) = _
      rw [← positiveFiniteDACorner_comp_coherentFiniteInitialLaw m k (n+k) (h n)]
      exact integral_c0Kernel_measure_comp (positiveFiniteDACorner k (n+k) (h n))
        (preservesC0_positiveFiniteDACorner k (n+k) (h n)) (coherentFiniteInitialLaw m (n+k)) u
    have hnorm : Tendsto (fun n => ‖uN n - gN n‖) atTop (𝓝 0) :=
      tendsto_positiveDACorner_c0_norm_thetaOne k u
    have htest : Tendsto (fun n => ∫ x, g x ∂(ν (n+k) : Measure OmegaPlus)) atTop
        (𝓝 (∫ x, g x ∂m.toMeasure)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hnorm.eventually (gt_mem_nhds hε)] with n hn
      rw [dist_eq_norm, hgs n, hgm, ← hum n, ← map_sub]
      exact (norm_integralC0_apply_le _ _).trans_lt (by rwa [norm_sub_rev])
    have ht := htest.comp (tendsto_sub_atTop_nat k)
    change Tendsto (fun n => ∫ x, g x ∂(ν n : Measure OmegaPlus)) atTop (𝓝 (∫ x, g x ∂m.toMeasure))
    apply ht.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn]
  | zero =>
    simp only [ZeroAtInftyContinuousMap.zero_apply, integral_zero]
    exact tendsto_const_nhds
  | add g h _ _ hg hh =>
    have hplus (ρ : ProbabilityMeasure OmegaPlus) :
        (∫ x, (g+h) x ∂ρ.toMeasure) = (∫ x, g x ∂ρ.toMeasure) + ∫ x, h x ∂ρ.toMeasure :=
      integral_add (g.toBCF.integrable (μ := ρ.toMeasure)) (h.toBCF.integrable (μ := ρ.toMeasure))
    simp only [hplus]
    exact hg.add hh
  | smul r g _ hg =>
    simp only [ZeroAtInftyContinuousMap.smul_apply]
    simpa only [← integral_smul] using hg.const_smul r

/-- The two coordinate conventions yield exactly the same initial law in
`Ω₊`, with a single division by the rank. -/
theorem coherentFiniteScaledInitialLaw_embedScaled_eq (m : ProbabilityMeasure OmegaPlus) (n : ℕ) :
    (coherentFiniteScaledInitialLaw m n).map embedScaled = (coherentFiniteInitialLaw m n).map embedUnscaled := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((coherentFiniteInitialLaw m n).toMeasure.map scaleFiniteRow).map embedScaled = _
  rw [Measure.map_map continuous_embedScaled.measurable continuous_scaleFiniteRow.measurable]
  rfl

/-- The embedded mixed finite process, run from the coherent row. -/
noncomputable def coherentFiniteEmbeddedPathLaw (η : ℝ) (m : ProbabilityMeasure OmegaPlus) (n : ℕ) :
    ProbabilityMeasure (Path OmegaPlus) :=
  finiteMatrixEmbeddedPathLaw η n (coherentFiniteInitialLaw m n)

/-- The initial marginal of the finite process is the coherently sampled
row embedded in `Ω₊`. -/
theorem timeLaw_zero_coherentFiniteEmbeddedPathLaw (η : ℝ)
    (m : ProbabilityMeasure OmegaPlus) (n : ℕ) :
    timeLaw (coherentFiniteEmbeddedPathLaw η m n) 0 =
      (coherentFiniteInitialLaw m n).map embedUnscaled := by
  let Q := finiteMatrixSpectralPathFamily η (n+1)
  let μ := pathLaw Q (coherentFiniteInitialLaw m n)
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.toMeasure.map embedUnscaledPath).map (fun p : Path OmegaPlus => p 0) = _
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) measurable_embedUnscaledPath]
  change μ.toMeasure.map (embedUnscaled ∘ fun p : Path (WFin (n+1)) => p 0) = _
  rw [← Measure.map_map continuous_embedUnscaled.measurable (ContinuousMap.measurable_eval 0)]
  change (timeLaw μ 0).toMeasure.map embedUnscaled = _
  rw [timeLaw_zero_of_pathLaw]
  rfl



theorem coherentFiniteEmbeddedPathLaw_apply (η : ℝ) (F : FiniteSystem η)
    (m : ProbabilityMeasure OmegaPlus) (n : ℕ) (S : Set (Path OmegaPlus)) (hS : MeasurableSet S) :
    (coherentFiniteEmbeddedPathLaw η m n).toMeasure S =
      ∫⁻ x, (scaledPathLaw F n (scaleFiniteRow x)).toMeasure S ∂(coherentFiniteInitialLaw m n).toMeasure := by
  let Q := finiteMatrixSpectralPathFamily η (n+1)
  have hMap : Measurable (fun x => (Q.kernel x).map embedUnscaledPath) :=
    (Measure.measurable_map _ measurable_embedUnscaledPath).comp Q.kernel.measurable
  change (Measure.map embedUnscaledPath (Q.kernel ∘ₘ (coherentFiniteInitialLaw m n).toMeasure)) S = _
  rw [Measure.map_bind (Kernel.aemeasurable _) measurable_embedUnscaledPath.aemeasurable,
    Measure.bind_apply hS hMap.aemeasurable]
  simp_rw [scaledPathLaw_eq_finiteMatrixEmbedded_pointLaw]
  rfl



theorem tendsto_coherentFiniteEmbeddedPathLaw (η : ℝ) (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (m : ProbabilityMeasure OmegaPlus) :
    Tendsto (coherentFiniteEmbeddedPathLaw η m) atTop (𝓝 (pathLaw Q m)) := by
  let hCore := fun n => finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric η (n+1)
  let R := inverseLaguerreBoundaryPathFamily η hCore
  have h (a : OmegaPlus) : pointLaw Q a = pointLaw R a := by
    let x := approximateUnscaled a
    have hx : Tendsto (fun n => embedUnscaled (x n)) atTop (𝓝 a) :=
      tendsto_embedUnscaled_approximateUnscaled a
    have hw := (hScale a (fun n => scaleFiniteRow (x n)) hx).1
    simp only [scaledPathLaw_eq_finiteMatrixEmbedded_pointLaw] at hw
    exact tendsto_nhds_unique hw (tendsto_finiteMatrixEmbedded_pointLaws_to_boundaryPath η hCore a x hx)
  have hK : Q.kernel = R.kernel := by
    ext a S hS
    exact congrArg (fun μ : ProbabilityMeasure (Path OmegaPlus) => μ.toMeasure S) (h a)
  have hM : pathLaw Q m = pathLaw R m := by
    apply ProbabilityMeasure.toMeasure_injective
    change Q.kernel ∘ₘ m.toMeasure = R.kernel ∘ₘ m.toMeasure
    rw [hK]
  rw [hM]
  exact tendsto_finiteMatrixEmbeddedPathLaw_to_boundaryPath η hCore (coherentFiniteInitialLaw m)
    (tendsto_coherentFiniteInitialLaw_embedUnscaled m)

/-- The same coherent approximants admit the compact-time particle `ℓ²`
coupling used in the drift and residual argument. -/
theorem hasL2Coupling_coherentFiniteEmbeddedPathLaw (η : ℝ) (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (m : ProbabilityMeasure OmegaPlus) :
    HasL2Coupling (coherentFiniteEmbeddedPathLaw η m) (pathLaw Q m) := by
  let _ := polishSpace_path OmegaPlus
  obtain ⟨c,hν,hμ,hc⟩ := Skorokhod.exists_coupling_of_weak_tendsto _ _
    (tendsto_coherentFiniteEmbeddedPathLaw η F Q hScale m)
  exact hasL2Coupling_of_path_tendsto c hν hμ hc

end ISDE
