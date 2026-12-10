module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryHalfTime

/-! Positivity from actual open-set support, detailed balance and
interior strong Feller. The half-time density is then repaired on
row-null sets in a way that preserves pointwise detailed balance. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- If each positive-time row charges every nonempty open interior set
and Borel set masses are continuous in the start, the actual killed rows
charge every set of positive interior Lebesgue measure. -/
theorem volume_restrict_absolutelyContinuous_kernel_of_open_support
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I)
    (hOpen : ∀ (x : I) (s : ℝ≥0), 0 < s → ∀ U : Set ℝ, IsOpen U → U ⊆ I → U.Nonempty →
      0 < F.kernel R (x,s) U)
    (hCont : ∀ (s : ℝ≥0), 0 < s → ∀ A : Set ℝ, MeasurableSet A →
      Continuous (fun y : I => (F.kernel R (y,s)).real A))
    (x : I) {t : ℝ≥0} (ht : 0 < t) : volume.restrict I ≪ F.kernel R (x,t) := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hZero
  by_contra hν0
  let s := t/2
  have hs : 0 < s := div_pos ht (by norm_num)
  let ν := scalarSpeedMeasure a b I c 1
  let κ := F.realTimeKernel R s
  have hν : ν A ≠ 0 := fun he => hν0 (volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc (by norm_num) he)
  have hκ (y : I) : κ y.val = F.kernel R (y,s) := F.realStartKernel_apply_of_mem R (y.val,s) y.property
  have hm (y : I) : F.kernel R (y,s) A ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ A)).trans (F.kernel_mass_le_one R _))
  have hM : ∃ y : I, 0 < F.kernel R (y,s) A := by
    by_contra! hAll
    have he : (ν ⊗ₘ κ) (I ×ˢ A) = 0 := by
      rw [Measure.compProd_apply_prod R.isOpen.measurableSet hA]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem R.isOpen.measurableSet] with y hy
      rw [hκ ⟨y,hy⟩]
      exact le_antisymm (hAll ⟨y,hy⟩) bot_le
    have hSym := F.speedPairMeasure_swap R hnull hc (k:=1) (by norm_num) s
    change Measure.map Prod.swap (ν ⊗ₘ κ) = ν ⊗ₘ κ at hSym
    have he' := congrArg (fun μ : Measure (ℝ × ℝ) => μ (I ×ˢ A)) hSym
    rw [Measure.map_apply measurable_swap (R.isOpen.measurableSet.prod hA),
      show Prod.swap ⁻¹' (I ×ˢ A) = A ×ˢ I by ext p; exact and_comm, he] at he'
    rw [Measure.compProd_apply_prod hA R.isOpen.measurableSet] at he'
    have he' := (lintegral_eq_zero_iff (κ.measurable_coe R.isOpen.measurableSet)).mp he'
    have hi : ∀ᵐ y ∂ν.restrict A, y ∈ I := ae_restrict_of_ae
      (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R : ν Iᶜ = 0))
    have hh : ∀ᵐ y ∂ν.restrict A, False := by
      filter_upwards [he',hi] with y he' hy
      have hp := hOpen ⟨y,hy⟩ s hs I R.isOpen subset_rfl ⟨y,hy⟩
      have heq := congrArg (fun μ : Measure ℝ => μ I) (hκ ⟨y,hy⟩)
      exact hp.ne' (heq.symm.trans he')
    have hnullA : (ν.restrict A) univ = 0 := by simpa only [ae_iff, not_false_eq_true, ofPred_true] using hh
    exact hν (by rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hnullA)
  obtain ⟨y,hy⟩ := hM
  let g (z : I) := (F.kernel R (z,s)).real A
  have hg : Continuous g := hCont s hs A hA
  let δ := g y / 2
  have hy0 : 0 < g y := ENNReal.toReal_pos hy.ne' (hm y)
  have hδ : 0 < δ := div_pos hy0 (by norm_num)
  let V := {z : I | δ < g z}
  let U : Set ℝ := Subtype.val '' V
  have hV : IsOpen V := isOpen_lt continuous_const hg
  have hU : IsOpen U := R.isOpen.isOpenMap_subtype_val V hV
  have hUI : U ⊆ I := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have hUne : U.Nonempty := ⟨y.val,y,div_lt_self hy0 (by norm_num),rfl⟩
  have hMass := hOpen x s hs U hU hUI hUne
  let μ := F.kernel R (x,s)
  have hL (z : ℝ) : U.indicator (fun _ => ENNReal.ofReal δ) z ≤ κ z A := by
    by_cases hz : z ∈ U
    · obtain ⟨w,hw,rfl⟩ := hz
      have hh : δ < (F.kernel R (w,s)).real A := hw
      rw [indicator_of_mem (by exact ⟨w,hw,rfl⟩), hκ w, ← ENNReal.ofReal_toReal (hm w)]
      exact ENNReal.ofReal_le_ofReal hh.le
    · simp [indicator_of_notMem hz]
  have hPos : 0 < ∫⁻ z, κ z A ∂μ := by
    have h := lintegral_mono (μ:=μ) hL
    rw [lintegral_indicator hU.measurableSet, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hMass.ne').trans_le h
  have he : s+s = t := add_halves t
  rw [← he, F.chapman_kolmogorov R hnull] at hZero
  change (μ.bind κ) A = 0 at hZero
  rw [Measure.bind_apply hA κ.measurable.aemeasurable] at hZero
  exact hPos.ne' hZero

/-- An everywhere positive Borel density version can be chosen with
pointwise speed symmetry, if every actual interior row charges sets
of positive interior Lebesgue measure. -/
theorem exists_positive_speed_symmetric_density_of_volume_ac
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (hAbs : ∀ (x : I) (t : ℝ≥0), 0 < t → volume.restrict I ≪ F.kernel R (x,t)) :
    ∃ p : (I × {t : ℝ≥0 // 0 < t}) → ℝ → ℝ,
      Measurable (uncurry p) ∧ (∀ q z, 0 ≤ p q z) ∧ (∀ q z, z ∈ I → 0 < p q z) ∧
      (∀ q, Integrable (p q) volume ∧
        F.kernel R (q.1,q.2.val) = volume.withDensity (fun y => ENNReal.ofReal (p q y))) ∧
      ∀ (x y : I) (t : {t : ℝ≥0 // 0 < t}),
        scalarSpeedDensity a b c k x.val * p (x,t) y.val =
          scalarSpeedDensity a b c k y.val * p (y,t) x.val := by
  classical
  obtain ⟨p, hp, hp0, hpLaw, hSym⟩ := F.exists_pointwise_speed_symmetric_density R hnull hc hk
  let m := scalarSpeedWeight a b I c k
  have hm : Measurable m := scalarSpeedWeight_measurable R hc hk
  have hm0 (z : ℝ) : 0 ≤ m z := scalarSpeedWeight_nonneg R hk z
  have hmPos (z : ℝ) (hz : z ∈ I) : 0 < m z := by
    dsimp only [m,scalarSpeedWeight]
    rw [indicator_of_mem hz]
    exact R.speedDensity_pos hk hz
  let q := fun (v : I × {t : ℝ≥0 // 0 < t}) (z : ℝ) =>
    if z ∈ I ∧ p v z = 0 then m z else p v z
  have hq : Measurable (uncurry q) := by
    exact (hm.comp measurable_snd).ite
      (((measurable_snd R.isOpen.measurableSet)).inter (measurableSet_eq_fun hp measurable_const)) hp
  have hqAE (v : I × {t : ℝ≥0 // 0 < t}) : q v =ᵐ[volume] p v := by
    let A := {z | z ∈ I ∧ p v z = 0}
    have hpv : Measurable (p v) := hp.comp measurable_prodMk_left
    have hA : MeasurableSet A := R.isOpen.measurableSet.inter (measurableSet_eq_fun hpv measurable_const)
    have hzero : F.kernel R (v.1,v.2.val) A = 0 := by
      rw [(hpLaw v).2, withDensity_apply _ hA]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem hA] with z hz
      rw [show p v z = 0 from hz.2, ENNReal.ofReal_zero]
      rfl
    have hv : (volume : Measure ℝ) A = 0 := by
      have h := hAbs v.1 v.2.val v.2.property hzero
      rw [Measure.restrict_apply hA, inter_eq_left.mpr (fun _ h => h.1)] at h
      exact h
    have hn : ∀ᵐ z ∂(volume : Measure ℝ), z ∉ A := by
      rw [ae_iff]
      have hEq : {z : ℝ | z ∈ A} = A := Set.ext (fun _ => Iff.rfl)
      rwa [show {z : ℝ | ¬ z ∉ A} = {z : ℝ | z ∈ A} by ext z; simp only [mem_ofPred_eq, not_not], hEq]
    filter_upwards [hn] with z hz
    exact ite_eq_right hz
  refine ⟨q,hq,?_ ,?_,?_,?_⟩
  · intro v z
    by_cases h : z ∈ I ∧ p v z = 0
    · simpa only [q, ite_eq_left h] using hm0 z
    · simpa only [q, ite_eq_right h] using hp0 v z
  · intro v z hz
    by_cases h : p v z = 0
    · change 0 < (if z ∈ I ∧ p v z = 0 then m z else p v z)
      rw [ite_eq_left ⟨hz,h⟩]
      exact hmPos z hz
    · change 0 < (if z ∈ I ∧ p v z = 0 then m z else p v z)
      rw [ite_eq_right (fun e => h e.2)]
      exact lt_of_le_of_ne (hp0 v z) (Ne.symm h)
  · intro v
    have he := hqAE v
    refine ⟨(hpLaw v).1.congr he.symm, (hpLaw v).2.trans ?_⟩
    exact withDensity_congr_ae (he.symm.mono fun _ h => congrArg ENNReal.ofReal h)
  · intro x y t
    have hx := R.speedDensity_pos (c := c) hk x.property
    have hy := R.speedDensity_pos (c := c) hk y.property
    have he := hSym x y t
    have hz : p (x,t) y.val = 0 ↔ p (y,t) x.val = 0 := by
      constructor
      · intro h
        rw [h, mul_zero] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hy.ne'
      · intro h
        rw [h, mul_zero] at he
        exact (mul_eq_zero.mp he).resolve_left hx.ne'
    by_cases h : p (x,t) y.val = 0
    · have h₁ : y.val ∈ I ∧ p (x,t) y.val = 0 := ⟨y.property,h⟩
      have h₂ : x.val ∈ I ∧ p (y,t) x.val = 0 := ⟨x.property,hz.mp h⟩
      simp only [q, ite_eq_left h₁, ite_eq_left h₂, m,
        scalarSpeedWeight, indicator_of_mem x.property, indicator_of_mem y.property]
      exact mul_comm _ _
    · simp only [q, ite_eq_right (show ¬(y.val ∈ I ∧ p (x,t) y.val = 0) from fun h' => h h'.2),
        ite_eq_right (show ¬(x.val ∈ I ∧ p (y,t) x.val = 0) from fun h' => h (hz.mpr h'.2))]
      exact he

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
