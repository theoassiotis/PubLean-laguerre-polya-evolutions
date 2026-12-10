module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKMKernel

/-! Scalar composition in a form suitable for ordered determinant integration. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal BigOperators ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

theorem measurable_realStartDensity_slice (hI : MeasurableSet I)
    (p : (I × ScalarPositiveTime) → ℝ → ℝ) (hp : Measurable (uncurry p))
    (t : ScalarPositiveTime) :
    Measurable (uncurry (realStartDensity p t)) :=
  (measurable_realStartDensity hI p hp).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

theorem realStartDensity_nonneg
    (p : (I × ScalarPositiveTime) → ℝ → ℝ) (hp0 : ∀ q y, 0 ≤ p q y)
    (t : ScalarPositiveTime) (x y : ℝ) : 0 ≤ realStartDensity p t x y := by
  by_cases hx : x ∈ I
  · exact realStartDensity_of_mem p t ⟨x,hx⟩ y ▸ hp0 (⟨x,hx⟩,t) y
  · simp [realStartDensity,hx]

/-- In any Borel density version of the actual scalar kernel, the scalar
convolution holds almost everywhere in the final argument, and its real
integral is finite there. This is the form needed by ordered Andréief. -/
theorem ae_realStartDensity_comp
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (p : (I × ScalarPositiveTime) → ℝ → ℝ)
    (hp : Measurable (uncurry p)) (hp0 : ∀ q z, 0 ≤ p q z)
    (hRows : ∀ q, F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (p q z)))
    (s t : ScalarPositiveTime) (x : I) :
    let u : ScalarPositiveTime := ⟨s.val+t.val,add_pos_of_pos_of_nonneg s.property bot_le⟩
    ∀ᵐ z ∂(volume : Measure ℝ),
      Integrable (fun y => realStartDensity p s x.val y * realStartDensity p t y z) volume ∧
      (∫ y, realStartDensity p s x.val y * realStartDensity p t y z) =
        realStartDensity p u x.val z := by
  let hI := R.isOpen.measurableSet
  let u : ScalarPositiveTime := ⟨s.val+t.val,add_pos_of_pos_of_nonneg s.property bot_le⟩
  let f (r : ScalarPositiveTime) (y z : ℝ) := ENNReal.ofReal (realStartDensity p r y z)
  have hM (r : ScalarPositiveTime) : Measurable (uncurry (f r)) :=
    (measurable_realStartDensity_slice hI p hp r).ennreal_ofReal
  have hK (r : ScalarPositiveTime) (y : ℝ) :
      densityKernel volume (f r) y = F.realStartKernel R (y,r.val) := by
    rw [densityKernel_apply _ (hM r)]
    by_cases hy : y ∈ I
    · rw [LifetimeScalarKernelFamily.realStartKernel,
        extendStartKernel_apply_of_mem hI (F.kernel R) (y,r.val) hy, hRows (⟨y,hy⟩,r)]
      congr 1
      funext z
      exact congrArg ENNReal.ofReal (realStartDensity_of_mem p r ⟨y,hy⟩ z)
    · rw [F.realStartKernel_apply_of_notMem R (y,r.val) hy]
      simp [f,realStartDensity,hy]
  have hX (r : ScalarPositiveTime) :
      densityKernel volume (f r) x.val = F.kernel R (x,r.val) :=
    (hK r x.val).trans (extendStartKernel_apply_of_mem hI (F.kernel R) (x.val,r.val) x.property)
  have he : (densityKernel volume (f t) ∘ₖ densityKernel volume (f s)) x.val =
      densityKernel volume (f u) x.val := by
    rw [Kernel.comp_apply, hX s, hX u, F.chapman_kolmogorov R hnull]
    exact Measure.bind_congr_right (Eventually.of_forall (hK t))
  have hd := measurable_density_convolution volume (hM s) (hM t)
  rw [densityKernel_comp volume volume (hM s) (hM t),
    densityKernel_apply _ hd, densityKernel_apply _ (hM u)] at he
  have hEq := (withDensity_eq_iff_of_sigmaFinite hd.of_uncurry_left.aemeasurable
    ((hM u).of_uncurry_left.aemeasurable)).mp he
  filter_upwards [hEq] with z hz
  have hn (r : ScalarPositiveTime) (y z : ℝ) := realStartDensity_nonneg p hp0 r y z
  have hZ : ∫⁻ y, ENNReal.ofReal (realStartDensity p s x.val y * realStartDensity p t y z) =
      ENNReal.ofReal (realStartDensity p u x.val z) := by
    simp_rw [ENNReal.ofReal_mul (hn s _ _)]
    exact hz
  have hIntegrable : Integrable (fun y => realStartDensity p s x.val y *
      realStartDensity p t y z) volume := by
    refine ⟨(((measurable_realStartDensity_slice hI p hp s).of_uncurry_left).mul
      ((measurable_realStartDensity_slice hI p hp t).of_uncurry_right)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => mul_nonneg (hn s _ _) (hn t _ _))), hZ]
    exact ENNReal.ofReal_lt_top
  refine ⟨hIntegrable,?_⟩
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ)] fun y =>
      realStartDensity p s x.val y * realStartDensity p t y z :=
    Eventually.of_forall (fun y => mul_nonneg (hn s _ _) (hn t _ _))
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (hn u _ _)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hIntegrable hnn,hZ]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
