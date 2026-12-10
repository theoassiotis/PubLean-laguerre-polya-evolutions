module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMeasureTest
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The weighted joint measure of starting and terminal states is invariant
under swapping its coordinates. The source speed measure can be infinite
near the ends of its open interval. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction CompactlySupported

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The speed weight in Lebesgue coordinates, extended by zero off the
source interval. -/
def scalarSpeedWeight (a b : ℝ → ℝ) (I : Set ℝ) (c k : ℝ) : ℝ → ℝ :=
  I.indicator (scalarSpeedDensity a b c k)

theorem scalarSpeedWeight_measurable {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) :
    Measurable (scalarSpeedWeight a b I c k) := by
  classical
  have hm : Measurable (fun x : I => scalarSpeedDensity a b c k x.val) :=
    (continuousOn_iff_continuous_domRestrict.mp (R.speedDensity_continuousOn hc hk)).measurable
  exact hm.dite (g := fun _ : (Iᶜ : Set ℝ) => (0 : ℝ)) measurable_const R.isOpen.measurableSet

theorem scalarSpeedWeight_nonneg {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hk : 0 < k) (x : ℝ) :
    0 ≤ scalarSpeedWeight a b I c k x := by
  by_cases hx : x ∈ I
  · rw [scalarSpeedWeight, indicator_of_mem hx]
    exact (R.speedDensity_pos hk hx).le
  · rw [scalarSpeedWeight, indicator_of_notMem hx]

/-- The source speed measure as a sigma-finite Borel measure on the real
line, supported on the open state interval. -/
def scalarSpeedMeasure (a b : ℝ → ℝ) (I : Set ℝ) (c k : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (scalarSpeedWeight a b I c k x))

instance scalarSpeedMeasure_sigmaFinite (a b : ℝ → ℝ) (I : Set ℝ) (c k : ℝ) :
    SigmaFinite (scalarSpeedMeasure a b I c k) := by
  unfold scalarSpeedMeasure
  infer_instance

private theorem integrable_speedWeight_mul_compact {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    {f : ℝ → ℝ} (hf : Continuous f) (hfC : HasCompactSupport f)
    (hfI : tsupport f ⊆ I) :
    Integrable (fun x => scalarSpeedWeight a b I c k x * f x) volume := by
  have hC : ContinuousOn (fun x => scalarSpeedWeight a b I c k x * f x) (tsupport f) := by
    apply (((R.speedDensity_continuousOn hc hk).mono hfI).mul hf.continuousOn).congr
    intro x hx
    change I.indicator (scalarSpeedDensity a b c k) x * f x = scalarSpeedDensity a b c k x * f x
    rw [indicator_of_mem (hfI hx)]
  have hi := hC.integrableOn_compact (μ := volume) hfC
  apply (hi.integrable_indicator (isClosed_tsupport f).measurableSet).congr
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ tsupport f
    · rw [indicator_of_mem hx]
    · have hzero : f x = 0 := notMem_support.mp (fun h => hx (subset_tsupport f h))
      rw [indicator_of_notMem hx]
      simp [hzero]

private theorem integrableOn_speedDensity_mul_compact {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    {f : ℝ → ℝ} (hf : Continuous f) (hfC : HasCompactSupport f)
    (hfI : tsupport f ⊆ I) :
    IntegrableOn (fun x => scalarSpeedDensity a b c k x * f x) I := by
  apply ((integrable_speedWeight_mul_compact R hc hk hf hfC hfI).integrableOn).congr
  filter_upwards [ae_restrict_mem R.isOpen.measurableSet] with x hx
  exact congrArg (fun z => z * f x) (indicator_of_mem hx _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- Kernel from real starting positions at a fixed observation time. -/
def realTimeKernel (t : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun x => F.realStartKernel R (x, t),
    (F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const)⟩

instance realTimeKernel_finite (t : ℝ≥0) : IsFiniteKernel (F.realTimeKernel R t) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x => F.realStartKernel_mass_le_one R (x, t)⟩⟩

theorem realTimeKernel_compl_eq_zero (t : ℝ≥0) (x : ℝ) :
    F.realTimeKernel R t x Iᶜ = 0 := by
  change F.realStartKernel R (x, t) Iᶜ = _
  by_cases hx : x ∈ I
  · let X := F.interior ⟨x, hx⟩
    have hXm : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
    rw [F.realStartKernel_apply_of_mem R (x, t) hx, ScalarInteriorFamily.killedLaw,
      Measure.map_apply hXm R.isOpen.measurableSet.compl,
      Measure.restrict_apply (hXm R.isOpen.measurableSet.compl)]
    apply ae_eq_empty.mp
    filter_upwards [X.path_mem_before_lifetime] with ω hω
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false]
    exact eq_false (fun h => h.1 (hω t h.2))
  · simp [F.realStartKernel_apply_of_notMem R (x, t) hx]

/-- The actual speed-weighted joint law of an initial and terminal pair. -/
def speedPairMeasure (k : ℝ) (t : ℝ≥0) : Measure (ℝ × ℝ) :=
  scalarSpeedMeasure a b I c k ⊗ₘ F.realTimeKernel R t

theorem speedPairMeasure_compl_eq_zero (k : ℝ) (t : ℝ≥0) :
    F.speedPairMeasure R k t (I ×ˢ I)ᶜ = 0 := by
  rw [speedPairMeasure, Measure.compProd_apply
    (R.isOpen.measurableSet.prod R.isOpen.measurableSet).compl]
  have he (x : ℝ) : F.realTimeKernel R t x (Prod.mk x ⁻¹' (I ×ˢ I)ᶜ) = 0 := by
    by_cases hx : x ∈ I
    · have hs : Prod.mk x ⁻¹' (I ×ˢ I)ᶜ = Iᶜ := by
        ext y
        simp [hx]
      rw [hs, F.realTimeKernel_compl_eq_zero R t x]
    · change F.realStartKernel R (x, t) (Prod.mk x ⁻¹' (I ×ˢ I)ᶜ) = _
      simp [F.realStartKernel_apply_of_notMem R (x, t) hx]
  simp_rw [he, lintegral_zero]

private theorem speedPairMeasure_with_cutoff_swap
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (t : ℝ≥0) (χ : ℝ →ᵇ ℝ)
    (hχ : ∀ x, χ x ∈ Icc 0 1) (hχC : HasCompactSupport χ) (hχI : tsupport χ ⊆ I) :
    let η := (F.speedPairMeasure R k t).withDensity
      (fun z => ENNReal.ofReal (χ z.1) * ENNReal.ofReal (χ z.2))
    Measure.map Prod.swap η = η := by
  let w := scalarSpeedWeight a b I c k
  let μ := scalarSpeedMeasure a b I c k
  let κ := F.realTimeKernel R t
  let v (x : ℝ) := ENNReal.ofReal (χ x)
  let χκ := κ.withDensity (fun _ y => v y)
  let χμ := μ.withDensity v
  have hw := scalarSpeedWeight_measurable R hc hk
  have hv : Measurable v := χ.continuous.measurable.ennreal_ofReal
  have hχκ : Measurable (uncurry (fun _ : ℝ => v)) := hv.comp measurable_snd
  let : IsFiniteKernel κ := F.realTimeKernel_finite R t
  let : IsFiniteKernel χκ :=
    Kernel.isFiniteKernel_withDensity_of_bounded κ ENNReal.one_ne_top (fun _ y => by
      change ENNReal.ofReal (χ y) ≤ 1
      exact ENNReal.ofReal_le_one.mpr (hχ y).2)
  have hχμ : χμ = volume.withDensity (fun x => ENNReal.ofReal (w x * χ x)) := by
    change (volume.withDensity (fun x => ENNReal.ofReal (w x))).withDensity v = _
    rw [← withDensity_mul volume hw.ennreal_ofReal hv]
    congr 1
    funext x
    exact (ENNReal.ofReal_mul (scalarSpeedWeight_nonneg R hk x)).symm
  let : IsFiniteMeasure χμ := by
    rw [hχμ]
    exact isFiniteMeasure_withDensity_ofReal
      (integrable_speedWeight_mul_compact R hc hk χ.continuous hχC hχI).hasFiniteIntegral
  have hη : (F.speedPairMeasure R k t).withDensity
      (fun z => ENNReal.ofReal (χ z.1) * ENNReal.ofReal (χ z.2)) = χμ ⊗ₘ χκ :=
    (Measure.withDensity_compProd_withDensity hv hχκ).symm
  dsimp only
  rw [hη]
  apply measure_ext_of_integral_product_tests
  intro f g
  have hTest (p q : ℝ →ᵇ ℝ) : Integrable (fun z : ℝ × ℝ => p z.1 * q z.2) (χμ ⊗ₘ χκ) :=
    (((p.compContinuous ⟨Prod.fst, continuous_fst⟩) *
      (q.compContinuous ⟨Prod.snd, continuous_snd⟩))).integrable _
  have hCalc (p q : ℝ →ᵇ ℝ) :
      (∫ z, p z.1 * q z.2 ∂(χμ ⊗ₘ χκ)) =
        ∫ x in I, scalarSpeedDensity a b c k x * (χ * p) x *
          ∫ y, (χ * q) y ∂F.realStartKernel R (x, t) := by
    rw [Measure.integral_compProd (hTest p q)]
    simp only [integral_const_mul]
    have hInner (x : ℝ) : (∫ y, q y ∂χκ x) = ∫ y, (χ * q) y ∂κ x := by
      rw [Kernel.withDensity_apply κ hχκ, integral_withDensity_eq_integral_toReal_smul hv
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change (ENNReal.ofReal (χ y)).toReal * q y = (χ * q) y
        rw [ENNReal.toReal_ofReal (hχ y).1]
        rfl
    simp_rw [hInner]
    have hwχ : Measurable (fun x => w x * χ x) := hw.mul χ.continuous.measurable
    rw [hχμ, integral_withDensity_eq_integral_toReal_smul hwχ.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_indicator R.isOpen.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (ENNReal.ofReal (w x * χ x)).toReal *
          (p x * ∫ y, (χ * q) y ∂κ x) = _
      rw [ENNReal.toReal_ofReal (mul_nonneg (scalarSpeedWeight_nonneg R hk x) (hχ x).1)]
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx, scalarSpeedWeight, indicator_of_mem hx]
        change _ = scalarSpeedDensity a b c k x * (χ x * p x) * (∫ y, (χ * q) y ∂κ x)
        ring
      · rw [indicator_of_notMem hx, scalarSpeedWeight, indicator_of_notMem hx, zero_mul, zero_mul]
  have hfg : Measurable (fun z : ℝ × ℝ => f z.1 * g z.2) :=
    (f.continuous.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)
  rw [integral_map measurable_swap.aemeasurable hfg.aestronglyMeasurable]
  have hSwap : (∫ z : ℝ × ℝ, f (Prod.swap z).1 * g (Prod.swap z).2 ∂(χμ ⊗ₘ χκ)) =
      ∫ z, g z.1 * f z.2 ∂(χμ ⊗ₘ χκ) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => mul_comm _ _
  rw [hSwap, hCalc g f, hCalc f g]
  have hS (p : ℝ →ᵇ ℝ) : tsupport (⇑(χ * p)) ⊆ tsupport χ :=
    closure_mono (fun x hx => by
      rw [mem_support] at hx ⊢
      exact fun h => hx (by change χ x * p x = 0; rw [h, zero_mul]))
  have hi (p : ℝ →ᵇ ℝ) :
      IntegrableOn (fun x => scalarSpeedDensity a b c k x * (χ * p) x) I :=
    integrableOn_speedDensity_mul_compact R hc hk (χ * p).continuous
      (IsCompact.of_isClosed_subset hχC (isClosed_tsupport _) (hS p)) ((hS p).trans hχI)
  exact F.realStartKernel_speed_symmetry R hnull hc hk (χ * g) (χ * f) (hi g) (hi f) t

/-- The genuine weighted pair measure satisfies detailed balance on the
whole open state interval, even if the speed measure has infinite mass. -/
theorem speedPairMeasure_swap
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (t : ℝ≥0) :
    Measure.map Prod.swap (F.speedPairMeasure R k t) = F.speedPairMeasure R k t := by
  let μ := F.speedPairMeasure R k t
  let J (n : ℕ) := Icc (E.lower n) (E.upper n)
  let S (n : ℕ) := J n ×ˢ J n
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_Icc.prod measurableSet_Icc
  have hCov : (⋃ n, S n) = I ×ˢ I := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact ⟨E.inside n hn.1, E.inside n hn.2⟩
    · intro hz
      obtain ⟨n, hn⟩ := E.covers _ hz.1
      obtain ⟨m, hm⟩ := E.covers _ hz.2
      exact mem_iUnion.mpr ⟨max n m, Ioo_subset_Icc_self (stage_inside (le_max_left _ _) hn),
        Ioo_subset_Icc_self (stage_inside (le_max_right _ _) hm)⟩
  have hmono : Monotone S := fun _ _ hnm =>
    prod_mono (Icc_subset_Icc (E.lower_antitone hnm) (E.upper_monotone hnm))
      (Icc_subset_Icc (E.lower_antitone hnm) (E.upper_monotone hnm))
  have hSwap (n : ℕ) : Prod.swap ⁻¹' S n = S n := by
    ext z
    exact and_comm
  have hCut (n : ℕ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
      μ (Prod.swap ⁻¹' (A ∩ S n)) = μ (A ∩ S n) := by
    obtain ⟨f, hf₁, hfC, hfI, hfB⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (isCompact_Icc : IsCompact (J n)) R.isOpen (E.inside n)
    let χ : ℝ →ᵇ ℝ := (⟨f, hfC⟩ : C_c(ℝ, ℝ)).toBoundedContinuousFunction
    let η := μ.withDensity (fun z => ENNReal.ofReal (χ z.1) * ENNReal.ofReal (χ z.2))
    have hη : Measure.map Prod.swap η = η :=
      F.speedPairMeasure_with_cutoff_swap R hnull hc hk t χ hfB hfC hfI
    have ho (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) (hDS : D ⊆ S n) :
        η D = μ D := by
      rw [show η = μ.withDensity _ from rfl, withDensity_apply _ hD]
      calc
        _ = ∫⁻ _ in D, (1 : ℝ≥0∞) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hD] with z hz
          have hz' := hDS hz
          change ENNReal.ofReal (χ z.1) * ENNReal.ofReal (χ z.2) = 1
          have h₁ : χ z.1 = 1 := hf₁ hz'.1
          have h₂ : χ z.2 = 1 := hf₁ hz'.2
          simp [h₁, h₂]
        _ = _ := by simp
    have hAD := hA.inter (hS n)
    have hEq := congrArg (fun ν : Measure (ℝ × ℝ) => ν (A ∩ S n)) hη
    rw [Measure.map_apply measurable_swap hAD, ho _ (measurable_swap hAD)
      (by rw [preimage_inter, hSwap n]; exact inter_subset_right),
      ho _ hAD inter_subset_right] at hEq
    exact hEq
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_swap hA]
  have hμ : ∀ᵐ z ∂μ, z ∈ I ×ˢ I := ae_iff.mpr (F.speedPairMeasure_compl_eq_zero R k t)
  have hfull (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) :
      μ D = μ (D ∩ (I ×ˢ I)) := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact Measure.restrict_apply hD
  rw [hfull (Prod.swap ⁻¹' A) (measurable_swap hA), hfull A hA, ← hCov, inter_iUnion, inter_iUnion]
  have hMono (D : Set (ℝ × ℝ)) : Monotone (fun n => D ∩ S n) :=
    fun _ _ hnm => inter_subset_inter_right _ (hmono hnm)
  rw [(hMono (Prod.swap ⁻¹' A)).measure_iUnion, (hMono A).measure_iUnion]
  apply iSup_congr
  intro n
  simpa only [preimage_inter, hSwap n] using hCut n A hA

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
