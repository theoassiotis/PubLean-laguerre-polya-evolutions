module

public import HuaPickrell.KilledAlternating
public import HuaPickrell.KilledDeterminant
public import HuaPickrell.ProductScalar
public import HuaPickrell.StrictDensityTests
import HuaPickrell.FinitePaths
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! The killed product law tested by functions supported in the strict chamber. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace HuaPickrell.KilledProductLaw

variable {n : ℕ}

/-- The finite product of real nonnegative densities has literal product density. -/
theorem pi_withDensity (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) volume)
    (h0 : ∀ i x, 0 ≤ p i x) :
    Measure.pi (fun i => volume.withDensity (fun y => ENNReal.ofReal (p i y))) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun y => ENNReal.ofReal (∏ i, p i (y i))) := by
  let ν := fun i => (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (p i y))
  have hν (i : Fin n) : IsFiniteMeasure (ν i) := by
    constructor
    change (volume.withDensity (fun y => ENNReal.ofReal (p i y))) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hp i) (Eventually.of_forall (h0 i))]
    exact ENNReal.ofReal_lt_top
  let _ : ∀ i, IsFiniteMeasure (ν i) := hν
  apply Measure.pi_eq
  intro A hA
  have hprod (y : Fin n → ℝ) : 0 ≤ ∏ i, p i (y i) := Finset.prod_nonneg fun i _ => h0 i (y i)
  have hprodI : Integrable (fun y : Fin n → ℝ => ∏ i, p i (y i)) volume :=
    Integrable.fintype_prod (fun i => hp i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    ← ofReal_integral_eq_lintegral_ofReal hprodI.integrableOn (Eventually.of_forall hprod)]
  have hV : (volume : Measure (Fin n → ℝ)).restrict (univ.pi A) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (A i)) :=
    Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) A
  rw [hV, integral_fintype_prod_eq_prod p, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    integral_nonneg (h0 i))]
  apply Finset.prod_congr rfl
  intro i _
  change ENNReal.ofReal (∫ y in A i, p i y) = (volume.withDensity (fun y => ENNReal.ofReal (p i y))) (A i)
  rw [withDensity_apply _ (hA i),
    ofReal_integral_eq_lintegral_ofReal (hp i).integrableOn (Eventually.of_forall (h0 i))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The deterministic-time transition identity on all Borel sets also holds for bounded continuous tests. -/
theorem setIntegral_transition (D : BrownianBasis n Ω μ) (Q : MarkovSemigroup (Fin n → ℝ))
    (X : Time → Ω → Fin n → ℝ) (hXa : StronglyAdapted D.filtration X)
    (hQ : HasTransitionLaw D Q X) (r t : Time)
    (A : Set Ω) (hA : MeasurableSet[D.filtration r] A) (f : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ ω in A, f (X (r + t) ω) ∂μ) =
      ∫ ω in A, kernelAction (Q.kernel t) f (X r ω) ∂μ := by
  let ν := (μ.restrict A).map (X r)
  have hm (t' : Time) : Measurable (X t') := ((hXa t').mono (D.filtration.le _)).measurable
  have hMap : (μ.restrict A).map (X (r + t)) = (Q.kernel t) ∘ₘ ν := by
    ext U hU
    rw [Measure.bind_apply hU (Kernel.aemeasurable _), lintegral_map ((Q.kernel t).measurable_coe hU) (hm r)]
    exact hQ r t A hA U hU
  let K := (Q.kernel t).comp (Kernel.const Unit ν)
  have hK : K () = (Q.kernel t) ∘ₘ ν :=
    (Measure.comp_eq_comp_const_apply (κ := Q.kernel t) (μ := ν)).symm
  have := Q.isMarkov t
  have hInt : Integrable f (K ()) := f.integrable (μ := K ())
  rw [← integral_map (hm (r + t)).aemeasurable f.continuous.aestronglyMeasurable, hMap, ← hK,
    Kernel.integral_comp hInt, Kernel.const_apply]
  have hFun : StronglyMeasurable (kernelAction (Q.kernel t) f) :=
    f.continuous.stronglyMeasurable.integral_kernel
  exact integral_map (hm r).aemeasurable hFun.aestronglyMeasurable

open KilledAlternating KilledDeterminant

omit [MeasurableSpace Ω] in
theorem strict_of_survival (X : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω)
    (hc : Continuous (fun t => X t ω)) (h0 : StrictMono (X 0 ω))
    (hs : ω ∉ collisionBy n X T) : StrictMono (X T ω) := by
  intro i j hij
  by_contra! he
  let g (u : Time) := X u ω j - X u ω i
  have hg : Continuous g := ((continuous_apply j).comp hc).sub ((continuous_apply i).comp hc)
  have hg0 : 0 < g 0 := sub_pos.mpr (h0 hij)
  have hgT : g T ≤ 0 := sub_nonpos.mpr he
  obtain ⟨u, hu, hzero⟩ := intermediate_value_Icc' (bot_le : (0 : Time) ≤ T) hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g T) (g 0) from ⟨hgT, hg0.le⟩)
  exact hs ⟨u, hu.2, i, j, hij.ne, (sub_eq_zero.mp hzero).symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem killedExpectation_eq_alternating (D : BrownianBasis n Ω μ) (c d : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) (X : Time → Ω → Fin n → ℝ) (hX : ProductScalar.IsProductSolution D c d x X)
    (T : Time)
    (g : (Fin n → ℝ) →ᵇ ℝ) (hg0 : ∀ z, ¬ StrictMono z → g z = 0) :
    (∫ ω in (collisionBy n X T)ᶜ, g (X T ω) ∂μ) =
      ∫ z, alternatingExtension g z ∂(ProductScalar.semigroup n c d).kernel T x := by
  let Q := ProductScalar.semigroup n c d
  have hXa := ProductScalar.productSolution_adapted D c d hX
  have hXc := ProductScalar.productSolution_continuous D c d hX
  have hX0 := ProductScalar.productSolution_initial D c d hX
  have hTrans := ProductScalar.hasTransitionLaw D c d hX
  let f : (Fin n → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (alternatingExtension g)
    (continuous_alternatingExtension g.continuous) ((n.factorial : ℝ) * ‖g‖) (fun z => by
      rw [Real.norm_eq_abs]
      exact abs_alternatingExtension_le (fun u => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm u) z)
  let G := fun r y => kernelAction (Q.kernel (T - r)) f y
  have hGc : Continuous (Function.uncurry G) :=
    ProductScalar.continuous_backwardAction n c d T f
  have hMarkov (r : Time) (hr : r ≤ T) (A : Set Ω) (hA : MeasurableSet[D.filtration r] A) :
      (∫ ω in A, f (X T ω) ∂μ) = ∫ ω in A, G r (X r ω) ∂μ := by
    have he := setIntegral_transition D Q X hXa hTrans r (T - r) A hA f
    rw [add_tsub_cancel_of_le hr] at he
    exact he
  have hCancel := markov_setIntegral_collisionBy_eq_zero D.filtration n X hXa hXc Q
    (fun t i j _ y => ProductScalar.semigroup_swap c d t i j y) T f
    (fun i j hij z => alternatingExtension_swap g hij z) G hGc (fun _ _ _ => rfl) hMarkov
  have hfi : Integrable (fun ω => f (X T ω)) μ :=
    (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp ((hXa T).mono (D.filtration.le _)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun ω => f.norm_coe_le_norm (X T ω))
  have hRemove := integral_eq_integral_noCollision D.filtration n X hXa hXc T f hfi hCancel
  have hComp : (∫ ω in (collisionBy n X T)ᶜ, f (X T ω) ∂μ) =
      ∫ ω in (collisionBy n X T)ᶜ, g (X T ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self hXc, ae_mono Measure.restrict_le_self hX0,
      ae_restrict_mem₀ (collisionBy_nullMeasurableSet D.filtration n X hXa hXc T).compl]
      with ω hc h0 hs
    have hxw : StrictMono (X 0 ω) := by rwa [h0]
    exact alternatingExtension_eq_on_strict hg0 (strict_of_survival X T ω hc hxw hs)
  have hMap := measure_map_eq_kernel_of_initial hTrans hX0 T
  calc
    _ = ∫ ω, f (X T ω) ∂μ := hComp.symm.trans hRemove.symm
    _ = ∫ z, f z ∂Q.kernel T x := by
      rw [← hMap, integral_map ((hXa T).mono (D.filtration.le _)).measurable.aemeasurable
        f.continuous.aestronglyMeasurable]

set_option backward.isDefEq.respectTransparency false in
/-- The product diffusion killed at its first tie has the strict Karlin–McGregor
determinant when tested by any bounded continuous function supported in strict order. -/
theorem killedExpectation_eq (D : BrownianBasis n Ω μ) (c d : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) (X : Time → Ω → Fin n → ℝ) (hX : ProductScalar.IsProductSolution D c d x X)
    (T : Time) (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) volume)
    (hpM : ∀ i, Measurable (p i)) (hp0 : ∀ i y, 0 ≤ p i y)
    (hpLaw : ∀ i, (ScalarEndpoint.semigroup c d).kernel T (x i) =
      (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (p i y)))
    (g : (Fin n → ℝ) →ᵇ ℝ) (hg0 : ∀ z, ¬ StrictMono z → g z = 0) :
    (∫ ω in (collisionBy n X T)ᶜ, g (X T ω) ∂μ) =
      ∫ y : Fin n → ℝ in {y | StrictMono y}, g y * (Matrix.of (fun i j : Fin n => p i (y j))).det := by
  let Q := ProductScalar.semigroup n c d
  have hPD : Q.kernel T x = (volume : Measure (Fin n → ℝ)).withDensity
      (fun z => ENNReal.ofReal (∏ i, p i (z i))) := by
    change (ProductScalar.semigroup n c d).kernel T x = _
    rw [ProductScalar.semigroup_apply_eq_pi]
    exact (congrArg Measure.pi (funext hpLaw)).trans (pi_withDensity p hp hp0)
  have hV : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i, p i (z i))) :=
    (Finset.measurable_prod _ fun i _ => (hpM i).comp (measurable_pi_apply i)).ennreal_ofReal
  calc
    _ = ∫ z, alternatingExtension g z ∂Q.kernel T x :=
      killedExpectation_eq_alternating D c d x hx X hX T g hg0
    _ = ∫ z : Fin n → ℝ, alternatingExtension g z * ∏ i, p i (z i) := by
      rw [hPD, integral_withDensity_eq_integral_toReal_smul hV (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with z
      rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hp0 i _), smul_eq_mul, mul_comm]
    _ = _ := integral_alternatingExtension_product_volume g.continuous
      (fun z => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm z) hg0 p hp

/-- The terminal distribution of the actual product process on the event of
surviving throughout the closed interval. It is a subprobability measure. -/
noncomputable def killedTerminalLaw (X : Time → Ω → Fin n → ℝ) (T : Time) :
    Measure (Fin n → ℝ) := (μ.restrict (collisionBy n X T)ᶜ).map (X T)

instance (X : Time → Ω → Fin n → ℝ) (T : Time) : IsFiniteMeasure (killedTerminalLaw (μ := μ) X T) :=
  inferInstanceAs (IsFiniteMeasure ((μ.restrict (collisionBy n X T)ᶜ).map (X T)))

/-- For strictly ordered starts, the killed terminal law is the actual
Karlin–McGregor measure. Its continuous determinant is pointwise nonnegative on the strict chamber. -/
theorem killedTerminalLaw_eq_withDensity (D : BrownianBasis n Ω μ) (c d : ℝ) (x : Fin n → ℝ)
    (hx : StrictMono x) (X : Time → Ω → Fin n → ℝ) (hX : ProductScalar.IsProductSolution D c d x X)
    (T : Time) (p : Fin n → ℝ → ℝ) (hp : ∀ i, Integrable (p i) volume)
    (hpC : ∀ i, Continuous (p i)) (hp0 : ∀ i y, 0 ≤ p i y)
    (hpLaw : ∀ i, (ScalarEndpoint.semigroup c d).kernel T (x i) =
      (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (p i y))) :
    (∀ y, StrictMono y → 0 ≤ determinantDensity p y) ∧
      killedTerminalLaw (μ := μ) X T =
        (volume.restrict {y | StrictMono y}).withDensity (fun y => ENNReal.ofReal (determinantDensity p y)) := by
  let U : Set (Fin n → ℝ) := {y | StrictMono y}
  have hU : IsOpen U := isOpen_strictRows n
  have hXa := ProductScalar.productSolution_adapted D c d hX
  have hXc := ProductScalar.productSolution_continuous D c d hX
  have hX0 := ProductScalar.productSolution_initial D c d hX
  have hZm : Measurable (X T) := ((hXa T).mono (D.filtration.le _)).measurable
  have hSupport : killedTerminalLaw (μ := μ) X T Uᶜ = 0 := by
    unfold killedTerminalLaw
    rw [Measure.map_apply hZm hU.measurableSet.compl]
    apply ae_iff.mp
    filter_upwards [ae_mono Measure.restrict_le_self hXc, ae_mono Measure.restrict_le_self hX0,
      ae_restrict_mem₀ (collisionBy_nullMeasurableSet D.filtration n X hXa hXc T).compl]
      with ω hc h0 hs
    have hxw : StrictMono (X 0 ω) := by rwa [h0]
    exact strict_of_survival X T ω hc hxw hs
  have hq : Continuous (determinantDensity p) := by
    unfold determinantDensity
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j => (hpC i).comp (continuous_apply j)
  have hqi : IntegrableOn (determinantDensity p) U volume := by
    rw [volume_pi]
    exact (integrable_determinantDensity volume p hp).integrableOn
  refine StrictDensityTests.measure_eq_withDensity_of_open_tests volume
    (killedTerminalLaw (μ := μ) X T) hU hSupport hq hqi (fun g hg => ?_)
  unfold killedTerminalLaw
  rw [integral_map hZm.aemeasurable g.continuous.aestronglyMeasurable]
  exact killedExpectation_eq D c d x hx X hX T p hp (fun i => (hpC i).measurable) hp0 hpLaw g hg

end HuaPickrell.KilledProductLaw
