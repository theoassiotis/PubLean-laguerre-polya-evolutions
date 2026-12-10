module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSemigroup

/-! The actual killed lifetime semigroup has a jointly measurable density
version with pointwise weighted symmetry. The half-time formula retains
every initial state in the density representation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private abbrev PositiveScalarTime := {t : ℝ≥0 // 0 < t}

private def halfTime (t : PositiveScalarTime) : PositiveScalarTime :=
  ⟨t.val / 2, div_pos t.property (by norm_num)⟩

private theorem halfTime_measurable : Measurable halfTime := by
  apply Measurable.subtype_mk
  exact (continuous_subtype_val.div_const 2).measurable

private theorem halfTime_add_self (t : PositiveScalarTime) :
    (halfTime t).val + (halfTime t).val = t.val := by
  change t.val / 2 + t.val / 2 = t.val
  rw [← add_div, ← two_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num)]

private def halfTimeOverlap (I : Set ℝ) (m : ℝ → ℝ≥0∞)
    (d : (ℝ × PositiveScalarTime) → ℝ → ℝ≥0∞) (q : ℝ × PositiveScalarTime) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in I, d (q.1, halfTime q.2) z * d (y, halfTime q.2) z / m z

private theorem halfTimeOverlap_measurable (I : Set ℝ) {m : ℝ → ℝ≥0∞}
    (hm : Measurable m) {d : (ℝ × PositiveScalarTime) → ℝ → ℝ≥0∞}
    (hd : Measurable (uncurry d)) : Measurable (uncurry (halfTimeOverlap I m d)) := by
  have h₁ : Measurable (fun p : (((ℝ × PositiveScalarTime) × ℝ) × ℝ) =>
      ((p.1.1.1, halfTime p.1.1.2), p.2)) :=
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (halfTime_measurable.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk
        measurable_snd
  have h₂ : Measurable (fun p : (((ℝ × PositiveScalarTime) × ℝ) × ℝ) =>
      ((p.1.2, halfTime p.1.1.2), p.2)) :=
    ((measurable_snd.comp measurable_fst).prodMk
      (halfTime_measurable.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk
        measurable_snd
  exact (((hd.comp h₁).mul (hd.comp h₂)).div (hm.comp measurable_snd)).lintegral_prod_right'

private theorem halfTimeOverlap_swap (I : Set ℝ) (m : ℝ → ℝ≥0∞)
    (d : (ℝ × PositiveScalarTime) → ℝ → ℝ≥0∞) (x y : ℝ) (t : PositiveScalarTime) :
    halfTimeOverlap I m d (x,t) y = halfTimeOverlap I m d (y,t) x := by
  apply lintegral_congr
  intro z
  rw [mul_comm]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

private theorem halfTime_density_compose
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : PositiveScalarTime)
    (p : ℝ → ℝ → ℝ≥0∞) (hp : Measurable (uncurry p))
    (hrow : ∀ x, F.realStartKernel R (x, (halfTime t).val) = volume.withDensity (p x))
    (x : I) :
    F.kernel R (x,t.val) =
      volume.withDensity (fun y => ∫⁻ z in I, p x.val z * p z y) := by
  let h := (halfTime t).val
  let ν : Measure ℝ := volume.restrict I
  let K := F.kernel R (x,h)
  have hpX : Measurable (p x.val) := hp.comp measurable_prodMk_left
  have hK : K = ν.withDensity (p x.val) := by
    have hS : ∀ᵐ z ∂K, z ∈ I := ae_iff.mpr (F.kernel_compl_eq_zero R x h)
    have he : K = volume.withDensity (p x.val) :=
      (extendStartKernel_apply_of_mem R.isOpen.measurableSet (F.kernel R)
        (x.val,h) x.property).symm.trans (hrow x.val)
    calc
      K = K.restrict I := (Measure.restrict_eq_self_of_ae_mem hS).symm
      _ = _ := by rw [he, restrict_withDensity R.isOpen.measurableSet]
  have hm : Measurable (fun z => F.realStartKernel R (z,h)) :=
    (F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const)
  have hCK : F.kernel R (x,t.val) = K.bind (fun z => F.realStartKernel R (z,h)) := by
    simpa only [h, K, halfTime_add_self] using F.chapman_kolmogorov R hnull x h h
  apply Measure.ext
  intro A hA
  rw [hCK, Measure.bind_apply hA hm.aemeasurable, hK, withDensity_apply _ hA]
  have hd (z : ℝ) : F.realStartKernel R (z,h) A = ∫⁻ y in A, p z y := by
    rw [hrow z, withDensity_apply _ hA]
  simp_rw [hd]
  have hInner : Measurable (fun z => ∫⁻ y in A, p z y) := hp.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hpX hInner]
  let η : Measure ℝ := volume.restrict A
  change (∫⁻ z, p x.val z * (∫⁻ y, p z y ∂η) ∂ν) =
    ∫⁻ y, (∫⁻ z, p x.val z * p z y ∂ν) ∂η
  calc
    _ = ∫⁻ z, (∫⁻ y, p x.val z * p z y ∂η) ∂ν := by
      apply lintegral_congr
      intro z
      have hmz : Measurable (p z) := hp.comp measurable_prodMk_left
      exact (lintegral_const_mul _ hmz).symm
    _ = _ := lintegral_lintegral_swap
      (((hpX.comp measurable_fst).mul hp).aemeasurable)

private theorem integral_halfTime_density_row
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (d : (ℝ × PositiveScalarTime) → ℝ → ℝ≥0∞) (hd : Measurable (uncurry d))
    (hrow : ∀ q, F.realStartKernel R (q.1,q.2.val) = volume.withDensity (d q))
    (x : I) (t : PositiveScalarTime) :
    let m := fun y => ENNReal.ofReal (scalarSpeedWeight a b I c k y)
    F.kernel R (x,t.val) =
      volume.withDensity (fun y => ENNReal.ofReal ((m y * halfTimeOverlap I m d (x.val,t) y).toReal)) := by
  let m := fun y => ENNReal.ofReal (scalarSpeedWeight a b I c k y)
  let ν := volume.restrict I
  let h := halfTime t
  let p (z y : ℝ) := d (z,h) y
  let q (y : ℝ) := ∫⁻ z, p x.val z * p z y ∂ν
  have hp : Measurable (uncurry p) :=
    hd.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hpX : Measurable (p x.val) := hp.comp measurable_prodMk_left
  have hq : Measurable q := ((hpX.comp measurable_fst).mul hp).lintegral_prod_left'
  have hm : Measurable m := (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal
  have hmne (z : ℝ) (hz : z ∈ I) : m z ≠ 0 := by
    have hpos := R.speedDensity_pos (c := c) hk hz
    change ENNReal.ofReal (I.indicator (scalarSpeedDensity a b c k) z) ≠ 0
    rw [indicator_of_mem hz]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hmfin (z : ℝ) : m z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCK : F.kernel R (x,t.val) = volume.withDensity q :=
    F.halfTime_density_compose R hnull t p hp (fun z => hrow (z,h)) x
  have hSym : ∀ᵐ y ∂volume, ∀ᵐ z ∂ν, m y * p y z = m z * p z y :=
    (Measure.ae_ae_of_ae_prod (F.density_speed_symmetry_ae R hnull hc hk h.val p hp
      (fun z => hrow (z,h)))).mono (fun _ hy => ae_restrict_of_ae hy)
  have hInside : ∀ᵐ y ∂volume, y ∈ I → q y = m y * halfTimeOverlap I m d (x.val,t) y := by
    filter_upwards [hSym] with y hy _
    change (∫⁻ z, p x.val z * p z y ∂ν) =
      m y * ∫⁻ z, p x.val z * p y z / m z ∂ν
    have hI : Measurable (fun z => p x.val z * p y z / m z) :=
      (hpX.mul (hp.comp measurable_prodMk_left)).div hm
    rw [← lintegral_const_mul _ hI]
    apply lintegral_congr_ae
    filter_upwards [hy, ae_restrict_mem R.isOpen.measurableSet] with z hz hzi
    calc
      p x.val z * p z y = p x.val z * (m z * p z y / m z) := by
        rw [mul_comm (m z), ENNReal.mul_div_cancel_right (hmne z hzi) (hmfin z)]
      _ = p x.val z * (m y * p y z / m z) := by rw [hz]
      _ = m y * (p x.val z * p y z / m z) := by
        simp only [div_eq_mul_inv]
        ac_rfl
  have hOutside : ∀ᵐ y ∂volume, y ∈ Iᶜ → q y = 0 := by
    apply (ae_restrict_iff' R.isOpen.measurableSet.compl).mp
    apply (lintegral_eq_zero_iff hq).mp
    rw [← withDensity_apply _ R.isOpen.measurableSet.compl, ← hCK]
    exact F.kernel_compl_eq_zero R x t.val
  have hIntegral : (∫⁻ y, q y) < ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hCK]
    exact (F.kernel_mass_le_one R (x,t.val)).trans_lt ENNReal.one_lt_top
  have hEq : q =ᵐ[volume] fun y => m y * halfTimeOverlap I m d (x.val,t) y := by
    filter_upwards [hInside, hOutside] with y hy ho
    by_cases hyI : y ∈ I
    · exact hy hyI
    · rw [ho hyI, show m y = 0 by
        change ENNReal.ofReal (I.indicator (scalarSpeedDensity a b c k) y) = 0
        rw [indicator_of_notMem hyI, ENNReal.ofReal_zero], zero_mul]
  change F.kernel R (x,t.val) = _
  rw [hCK]
  apply withDensity_congr_ae
  filter_upwards [hEq, ae_lt_top hq hIntegral.ne] with y hEqy hfin
  rw [← hEqy, ENNReal.ofReal_toReal hfin.ne]

/-- An everywhere-row version of the actual positive-time density is
jointly Borel and obeys pointwise speed symmetry on the live interval.
The construction removes the exceptional product-null set by using
Chapman–Kolmogorov at half time. -/
theorem exists_pointwise_speed_symmetric_density
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) :
    ∃ p : (I × {t : ℝ≥0 // 0 < t}) → ℝ → ℝ,
      Measurable (uncurry p) ∧ (∀ q z, 0 ≤ p q z) ∧
      (∀ q, Integrable (p q) volume ∧
        F.kernel R (q.1,q.2.val) = volume.withDensity (fun y => ENNReal.ofReal (p q y))) ∧
      ∀ (x y : I) (t : {t : ℝ≥0 // 0 < t}),
        scalarSpeedDensity a b c k x.val * p (x,t) y.val =
          scalarSpeedDensity a b c k y.val * p (y,t) x.val := by
  obtain ⟨d, hd, _, hrow⟩ := F.exists_realStart_positive_time_density R
  let D (q : ℝ × PositiveScalarTime) (z : ℝ) := ENNReal.ofReal (d q z)
  have hD : Measurable (uncurry D) := hd.ennreal_ofReal
  let w := scalarSpeedWeight a b I c k
  let m := fun y => ENNReal.ofReal (w y)
  have hm : Measurable m := (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal
  let p (q : I × PositiveScalarTime) (y : ℝ) :=
    (m y * halfTimeOverlap I m D (q.1.val,q.2) y).toReal
  have hp : Measurable (uncurry p) :=
    ((hm.comp measurable_snd).mul ((halfTimeOverlap_measurable I hm hD).comp
      ((((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).comp measurable_fst).prodMk
        measurable_snd))).ennreal_toReal
  refine ⟨p, hp, fun _ _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · intro q
    have he : F.kernel R (q.1,q.2.val) = volume.withDensity (fun y => ENNReal.ofReal (p q y)) :=
      F.integral_halfTime_density_row R hnull hc hk D hD (fun r => (hrow r).2) q.1 q.2
    have hI : (∫⁻ y, ENNReal.ofReal (p q y)) < ∞ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← he]
      exact (F.kernel_mass_le_one R (q.1,q.2.val)).trans_lt ENNReal.one_lt_top
    exact ⟨⟨(hp.comp measurable_prodMk_left).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).mpr hI⟩, he⟩
  · intro x y t
    have hOn (z : I) : (m z.val).toReal = scalarSpeedDensity a b c k z.val := by
      change (ENNReal.ofReal (I.indicator (scalarSpeedDensity a b c k) z.val)).toReal = _
      rw [indicator_of_mem z.property, ENNReal.toReal_ofReal (R.speedDensity_pos hk z.property).le]
    change scalarSpeedDensity a b c k x.val *
        (m y.val * halfTimeOverlap I m D (x.val,t) y.val).toReal =
      scalarSpeedDensity a b c k y.val *
        (m x.val * halfTimeOverlap I m D (y.val,t) x.val).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hOn x, hOn y,
      halfTimeOverlap_swap I m D x.val y.val t]
    ring

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
