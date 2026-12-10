module

public import HuaPickrell.FiniteFeller
public import HuaPickrell.FinitePaths
public import OrbitalBeta.Foundations.DixonAndersonDensity
public import OrbitalBeta.Foundations.WeightedTrace
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! Actual beta-two Dixon–Anderson links in ascending coordinates.
The links use the bundled OrbitalBeta library. 
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology BoundedContinuousFunction ZeroAtInfty

namespace HuaPickrell.SpectralLink
open OrbitalBeta.Draft
set_option backward.isDefEq.respectTransparency false

def rowHomeomorph (n : ℕ) : Row n ≃ₜ Chamber n where
  toFun x := ⟨fun i => x.val i.rev, x.property.comp Fin.rev_anti⟩
  invFun y := ⟨fun i => y.val i.rev, y.property.comp_antitone Fin.rev_anti⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (Fin.rev_rev i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.val (Fin.rev_rev i))
  continuous_toFun := (continuous_pi fun i =>
    (continuous_apply (i.rev : Fin n)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    (continuous_apply (i.rev : Fin n)).comp continuous_subtype_val).subtype_mk _

def thetaOne : PositiveTheta := ⟨1, zero_lt_one⟩

/-- Lower level is k+1; collision strata use the actual weighted-root law. -/
def kernel (k : ℕ) : Kernel (Chamber (k + 2)) (Chamber (k + 1)) :=
  ((OrbitalBeta.dixonAnderson (.finite thetaOne) k).comap
    (rowHomeomorph (k + 2)).symm (rowHomeomorph (k + 2)).symm.continuous.measurable).map
      (rowHomeomorph (k + 1))

instance (k : ℕ) : IsMarkovKernel (kernel k) := by
  unfold kernel
  exact Kernel.IsMarkovKernel.map _ (rowHomeomorph (k + 1)).continuous.measurable

lemma kernel_apply (k : ℕ) (x : Chamber (k + 2)) :
    kernel k x = (OrbitalBeta.dixonAnderson (.finite thetaOne) k
      ((rowHomeomorph (k + 2)).symm x)).map (rowHomeomorph (k + 1)) := by
  rw [kernel, Kernel.map_apply _ (rowHomeomorph (k + 1)).continuous.measurable,
    Kernel.comap_apply]

/-- Weak continuity includes every collision stratum. -/
theorem weakContinuous (k : ℕ) :
    Continuous (fun x : Chamber (k + 2) => (kernel k x).toProbabilityMeasure) := by
  have heq : (fun x : Chamber (k + 2) => (kernel k x).toProbabilityMeasure) =
      (fun x => ((OrbitalBeta.dixonAnderson (.finite thetaOne) k
        ((rowHomeomorph (k + 2)).symm x)).toProbabilityMeasure).map (rowHomeomorph (k + 1))) := by
    funext x
    apply Subtype.ext
    exact kernel_apply k x
  rw [heq]
  exact (ProbabilityMeasure.continuous_map (rowHomeomorph (k + 1)).continuous).comp
    ((OrbitalBeta.dixonAnderson_feller (.finite thetaOne) k).comp
      (rowHomeomorph (k + 2)).symm.continuous)

theorem continuous_action (k : ℕ) (f : Chamber (k + 1) →ᵇ ℝ) :
    Continuous (kernelAction (kernel k) f) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp (weakContinuous k)

lemma interlaces_reversed {k : ℕ} (a : Row (k + 1)) (b : Row (k + 2))
    (h : OrbitalBeta.Draft.Interlaces a b) :
    HuaPickrell.Interlaces (rowHomeomorph (k + 2) b) (rowHomeomorph (k + 1) a) := by
  intro i
  change b.val i.castSucc.rev ≤ a.val i.rev ∧ a.val i.rev ≤ b.val i.succ.rev
  simpa only [Fin.rev_castSucc, Fin.rev_succ] using h i.rev

/-- C₀ preservation reduces solely to compact escape; weak continuity is proved above. -/
theorem mapsC0_of_compact_escape (k : ℕ)
    (hescape : ∀ K : Set (Chamber (k + 1)), IsCompact K →
      Tendsto (fun x => (kernel k x).real K) (cocompact (Chamber (k + 2))) (𝓝 0)) :
    MapsC0 (kernel k) :=
  mapsC0_of_continuity_and_compact_escape (kernel k)
    (fun f => continuous_action k f.toBCF) hescape

/-- Exact beta-two simplification of the imported pointwise density. -/
lemma dixonAndersonDensity_one (n : ℕ) (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    LaguerreGeneral.dixonAndersonDensityExpr n 1 x y =
      (n.factorial : ℝ) * vandermonde y / vandermonde x := by
  unfold LaguerreGeneral.dixonAndersonDensityExpr vandermonde
  simp only [one_mul, Real.Gamma_one, one_pow, div_one, mul_one, sub_self,
    Real.rpow_zero, Finset.prod_const_one]
  have hg : Real.Gamma ((n : ℝ) + 1) = n.factorial := Real.Gamma_nat_eq_factorial n
  rw [hg]
  norm_num only [show (1 : ℝ) - 2 * 1 = -1 by norm_num]
  simp only [Real.rpow_neg_one, Finset.prod_inv_distrib]
  ring

lemma measurableSet_interlaces {k : ℕ} (x : Chamber (k + 2)) :
    MeasurableSet {y : Chamber (k + 1) | HuaPickrell.Interlaces x y} := by
  unfold HuaPickrell.Interlaces
  simp only [ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const ((measurable_pi_apply i).comp
      (measurableEmbedding_chamber_val (k + 1)).measurable)).inter
    (measurableSet_le ((measurable_pi_apply i).comp
      (measurableEmbedding_chamber_val (k + 1)).measurable) measurable_const)

/-- The canonical closed-start kernel is supported on its actual interlacing fibre. -/
theorem ae_interlaces (k : ℕ) (x : Chamber (k + 2)) :
    ∀ᵐ y ∂kernel k x, HuaPickrell.Interlaces x y := by
  rw [kernel_apply]
  apply (ae_map_iff (rowHomeomorph (k + 1)).continuous.measurable.aemeasurable
    (measurableSet_interlaces x)).mpr
  filter_upwards [(OrbitalBeta.dixonAnderson_spec (.finite thetaOne)).2 k
    ((rowHomeomorph (k + 2)).symm x) |>.1] with a ha
  simpa only [Homeomorph.apply_symm_apply] using
    interlaces_reversed a ((rowHomeomorph (k + 2)).symm x) ha

/-- Exact strict-start coordinate density before pulling back to the chamber subtype. -/
theorem kernel_map_val_strict (k : ℕ) (x : Chamber (k + 2)) (hx : Strict x) :
    (kernel k x).map (Subtype.val : Chamber (k + 1) → Fin (k + 1) → ℝ) =
      LaguerreGeneral.dixonAndersonMeasureExpr (k + 1) 1 x.val := by
  let b : Row (k + 2) := (rowHomeomorph (k + 2)).symm x
  have hb : StrictAnti b.val := by
    intro i j hij
    change x.val j.rev < x.val i.rev
    exact hx (Fin.rev_strictAnti hij)
  have hv : Measurable (Subtype.val : Row (k + 1) → Fin (k + 1) → ℝ) := measurable_subtype_coe
  have hr : Measurable (@MatrixBougerol.reverseCoordinates (k + 1)) :=
    (MatrixBougerol.measurePreserving_reverseCoordinates (k + 1)).measurable
  have hback : MatrixBougerol.reverseCoordinates b.val = x.val := by
    funext i
    change x.val i.rev.rev = x.val i
    rw [Fin.rev_rev]
  rw [kernel_apply, Measure.map_map (measurableEmbedding_chamber_val (k + 1)).measurable
    (rowHomeomorph (k + 1)).continuous.measurable]
  have heq : (Subtype.val : Chamber (k + 1) → Fin (k + 1) → ℝ) ∘ rowHomeomorph (k + 1) =
      MatrixBougerol.reverseCoordinates ∘ (Subtype.val : Row (k + 1) → Fin (k + 1) → ℝ) := rfl
  rw [heq, ← Measure.map_map hr hv]
  rw [OrbitalBeta.Foundations.dixonAnderson_map_coordinates_strict k thetaOne b hb]
  rw [Measure.map_map hr hr]
  have hinv : (@MatrixBougerol.reverseCoordinates (k + 1)) ∘ MatrixBougerol.reverseCoordinates = id :=
    funext (MatrixBougerol.reverseCoordinates_involutive (k + 1))
  rw [hinv, Measure.map_id, hback]
  rfl

private def rawLinkDensity {n : ℕ} (x : Chamber (n + 1)) (y : Fin n → ℝ) : ℝ := by
  classical
  exact if y ∈ LaguerreGeneral.interlacingRegion n x.val then
    (n.factorial : ℝ) * vandermonde y / vandermonde x.val else 0

private lemma measurable_rawLinkDensity {n : ℕ} (x : Chamber (n + 1)) :
    Measurable (rawLinkDensity x) := by
  classical
  unfold rawLinkDensity
  exact Measurable.ite (LaguerreGeneral.Internal.measurableSet_interlacingRegion n x.val)
    ((measurable_const.mul (continuous_vandermonde n).measurable).div_const _) measurable_const

private lemma spectralLinkDensity_eq_raw {n : ℕ} (x : Chamber (n + 1)) (y : Chamber n) :
    spectralLinkDensity x y = rawLinkDensity x y.val := by
  classical
  unfold spectralLinkDensity rawLinkDensity HuaPickrell.Interlaces LaguerreGeneral.interlacingRegion
  rfl

/-- Exact pullback of the beta-two Lebesgue density, with the source factorial. -/
lemma map_spectralDensity (k : ℕ) (x : Chamber (k + 2)) :
    ((chamberVolume (k + 1)).withDensity
      (fun y => ENNReal.ofReal (spectralLinkDensity x y))).map Subtype.val =
      LaguerreGeneral.dixonAndersonMeasureExpr (k + 1) 1 x.val := by
  let R := LaguerreGeneral.interlacingRegion (k + 1) x.val
  have hR : MeasurableSet R := LaguerreGeneral.Internal.measurableSet_interlacingRegion _ _
  have hf : (fun y : Chamber (k + 1) => ENNReal.ofReal (spectralLinkDensity x y)) =
      (fun y => ENNReal.ofReal (rawLinkDensity x y)) ∘ Subtype.val := by
    funext y
    rw [Function.comp_apply, spectralLinkDensity_eq_raw]
  rw [hf, LaguerreGeneral.Internal.map_withDensity_comp _ _ _
    (measurableEmbedding_chamber_val (k + 1)).measurable
    (measurable_rawLinkDensity x).ennreal_ofReal, chamberVolume_map_val]
  have hi : (fun y => ENNReal.ofReal (rawLinkDensity x y)) =
      R.indicator (fun y => ENNReal.ofReal (((k + 1).factorial : ℝ) * vandermonde y / vandermonde x.val)) := by
    funext y
    by_cases hy : y ∈ R <;> simp [rawLinkDensity, R, hy]
  rw [hi, withDensity_indicator hR, Measure.restrict_restrict hR]
  have hsub : R ⊆ {y : Fin (k + 1) → ℝ | Monotone y} :=
    fun y hy => LaguerreGeneral.Internal.monotone_of_mem_interlacingRegion _ _ x.property hy
  rw [inter_eq_left.mpr hsub]
  unfold LaguerreGeneral.dixonAndersonMeasureExpr
  congr 1
  funext y
  rw [dixonAndersonDensity_one]



theorem isSpectralLink (k : ℕ) : IsSpectralLink (kernel k) := by
  refine ⟨inferInstance, ?_, continuous_action k⟩
  intro x hx
  apply (measurableEmbedding_chamber_val (k + 1)).map_injective
  rw [kernel_map_val_strict k x hx, map_spectralDensity]



theorem unique {n : ℕ} (K L : Kernel (Chamber (n + 1)) (Chamber n))
    (hK : IsSpectralLink K) (hL : IsSpectralLink L) : K = L := by
  let : IsMarkovKernel K := hK.1
  let : IsMarkovKernel L := hL.1
  have haction (f : Chamber n →ᵇ ℝ) : kernelAction K f = kernelAction L f := by
    apply Continuous.ext_on (dense_setOf_strict (n + 1)) (hK.2.2 f) (hL.2.2 f)
    intro x hx
    unfold kernelAction
    rw [hK.2.1 x hx, hL.2.1 x hx]
  ext x A hA
  have hm : K x = L x :=
    MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => congrFun (haction f) x
  rw [hm]

theorem eq_canonical {k : ℕ} (K : Kernel (Chamber (k + 2)) (Chamber (k + 1)))
    (hK : IsSpectralLink K) : K = kernel k := unique K (kernel k) hK (isSpectralLink k)

theorem existsUnique_spectralLink (k : ℕ) :
    ∃! K : Kernel (Chamber (k + 2)) (Chamber (k + 1)), IsSpectralLink K :=
  ⟨kernel k, isSpectralLink k, fun K hK => eq_canonical K hK⟩

/-- A compact lower target forces every non-extreme upper coordinate into the
same box. Thus only the two extreme coordinates require an analytic escape estimate. -/
theorem measure_eq_zero_of_middle_outside (k : ℕ) (x : Chamber (k + 2))
    (K : Set (Chamber (k + 1))) (R : ℝ)
    (hbox : ∀ y ∈ K, ∀ j : Fin (k + 1), |y.val j| ≤ R)
    (i : Fin k) (hout : R < |x.val i.succ.castSucc|) : kernel k x K = 0 := by
  have hae : ∀ᵐ y ∂kernel k x, y ∉ K := by
    filter_upwards [ae_interlaces k x] with y hy hK
    have hlo : y.val i.castSucc ≤ x.val i.succ.castSucc := by
      simpa only [Fin.succ_castSucc] using (hy i.castSucc).2
    have hhi : x.val i.succ.castSucc ≤ y.val i.succ := (hy i.succ).1
    have hb := hbox y hK i.castSucc
    have hb' := hbox y hK i.succ
    exact hout.not_ge (abs_le.mpr ⟨(abs_le.mp hb).1.trans hlo, hhi.trans (abs_le.mp hb').2⟩)
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hae




theorem mapsC0_of_trace_escape (k : ℕ)
    (htrace : ∀ R : ℝ, 0 < R →
      Tendsto (fun x : Chamber (k + 2) =>
        (kernel k x).real {y | |∑ j : Fin (k + 1), y.val j| ≤ R})
        (cocompact (Chamber (k + 2))) (𝓝 0)) : MapsC0 (kernel k) := by
  apply mapsC0_of_compact_escape
  intro K hK
  have hc : Continuous (fun y : Chamber (k + 1) => ∑ j : Fin (k + 1), y.val j) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val
  obtain ⟨R, hR⟩ := (hK.image hc).isBounded.subset_closedBall (0 : ℝ)
  have hsub : K ⊆ {y : Chamber (k + 1) | |∑ j, y.val j| ≤ max R 1} := by
    intro y hy
    have hb := hR ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left _ _)
  have hnonneg (x : Chamber (k + 2)) : 0 ≤ (kernel k x).real K := ENNReal.toReal_nonneg
  have hle (x : Chamber (k + 2)) : (kernel k x).real K ≤
      (kernel k x).real {y | |∑ j : Fin (k + 1), y.val j| ≤ max R 1} := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  exact squeeze_zero hnonneg hle (htrace _ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))

def trace {n : ℕ} (y : Chamber n) : ℝ := ∑ i, y.val i

/-- Adjacent lower trace as the residual of a Dirichlet weighted upper trace.
Weights are indexed in the native decreasing order, explicitly x_i.rev. -/
def dirichletResidual {k : ℕ} (x : Chamber (k + 2)) (w : Fin (k + 2) → ℝ) : ℝ :=
  (∑ i : Fin (k + 2), x.val i.rev) - ∑ i : Fin (k + 2), w i * x.val i.rev

/-- Actual all-start Dirichlet residual trace law, including collisions. -/
theorem map_trace (k : ℕ) (x : Chamber (k + 2)) :
    (kernel k x).map trace = (dirichletWeights (k + 2) thetaOne).map (dirichletResidual x) := by
  let b : Row (k + 2) := (rowHomeomorph (k + 2)).symm x
  have htrace : Measurable (@trace (k + 1)) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val).measurable
  have hlow : (@trace (k + 1)) ∘ rowHomeomorph (k + 1) = rowSum := by
    funext a
    exact Fin.rev_bijective.sum_comp (fun i : Fin (k + 1) => a.val i)
  rw [kernel_apply, Measure.map_map htrace (rowHomeomorph (k + 1)).continuous.measurable, hlow]
  have hsource := OrbitalBeta.Foundations.dixonAnderson_map_trace (.finite thetaOne) k b
  have hsub : Measurable (fun z : ℝ => rowSum b - z) := measurable_const.sub measurable_id
  have hlost : Measurable (fun a : Row (k + 1) => rowSum b - rowSum a) :=
    measurable_const.sub (OrbitalBeta.Foundations.measurable_rowSum (k + 1))
  have hweighted : Measurable (fun w : Fin (k + 2) → ℝ => ∑ j, w j * b.val j) :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).mul_const _
  have hmap := congrArg (Measure.map (fun z : ℝ => rowSum b - z)) hsource
  rw [Measure.map_map hsub hlost, Measure.map_map hsub hweighted] at hmap
  have heq : (fun z : ℝ => rowSum b - z) ∘ (fun a : Row (k + 1) => rowSum b - rowSum a) = rowSum := by
    funext a
    simp
  rw [heq] at hmap
  have hd : dirichletResidual x = (fun w : Fin (k + 2) → ℝ => rowSum b - ∑ j, w j * b.val j) := rfl
  rw [hd]
  simpa only [weightLaw, Function.comp_def] using hmap

/-- Exact remaining analytic input for the adjacent `C₀` property is a one-dimensional
Dirichlet residual small-ball limit. Construction, density and continuity are proved. -/
theorem mapsC0_of_dirichlet_residual_escape (k : ℕ)
    (hsmall : ∀ R : ℝ, 0 < R →
      Tendsto (fun x : Chamber (k + 2) =>
        ((dirichletWeights (k + 2) thetaOne).map (dirichletResidual x)).real (Icc (-R) R))
        (cocompact (Chamber (k + 2))) (𝓝 0)) : MapsC0 (kernel k) := by
  apply mapsC0_of_trace_escape
  intro R hR
  have hmeas : Measurable (@trace (k + 1)) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val).measurable
  have heq (x : Chamber (k + 2)) :
      (kernel k x).real {y | |∑ j : Fin (k + 1), y.val j| ≤ R} =
      ((dirichletWeights (k + 2) thetaOne).map (dirichletResidual x)).real (Icc (-R) R) := by
    rw [← map_trace]
    unfold Measure.real
    rw [Measure.map_apply hmeas measurableSet_Icc]
    have hset : (@trace (k + 1)) ⁻¹' Icc (-R) R =
        {y : Chamber (k + 1) | |∑ j, y.val j| ≤ R} := by
      ext y
      exact abs_le.symm
    rw [hset]
  simpa only [heq] using hsmall R hR

/-- Deterministic escape when the entire upper row is to the right of a target box. -/
theorem measure_eq_zero_of_lower_extreme_above (k : ℕ) (x : Chamber (k + 2))
    (K : Set (Chamber (k + 1))) (R : ℝ)
    (hbox : ∀ y ∈ K, |y.val 0| ≤ R) (hout : R < x.val 0) : kernel k x K = 0 := by
  have hae : ∀ᵐ y ∂kernel k x, y ∉ K := by
    filter_upwards [ae_interlaces k x] with y hy hK
    have hlo : x.val 0 ≤ y.val 0 := (hy 0).1
    exact hout.not_ge (hlo.trans (abs_le.mp (hbox y hK)).2)
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hae

/-- The corresponding leftward deterministic escape includes every collision stratum. -/
theorem measure_eq_zero_of_upper_extreme_below (k : ℕ) (x : Chamber (k + 2))
    (K : Set (Chamber (k + 1))) (R : ℝ)
    (hbox : ∀ y ∈ K, |y.val (Fin.last k)| ≤ R)
    (hout : x.val (Fin.last (k + 1)) < -R) : kernel k x K = 0 := by
  have hae : ∀ᵐ y ∂kernel k x, y ∉ K := by
    filter_upwards [ae_interlaces k x] with y hy hK
    have hhi : y.val (Fin.last k) ≤ x.val (Fin.last (k + 1)) := (hy (Fin.last k)).2
    exact hout.not_ge ((abs_le.mp (hbox y hK)).1.trans hhi)
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hae

end HuaPickrell.SpectralLink
