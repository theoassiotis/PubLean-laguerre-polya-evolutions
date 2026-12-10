module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeWeakHeat
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelInitial

/-! A square-integral estimate for the actual reversible killed transition. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem sq_integral_le_integral_sq {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (hm : μ univ ≤ 1) (g : S → ℝ)
    (hg : Measurable g) (C : ℝ) (hG : ∀ x, ‖g x‖ ≤ C) :
    (∫ x, g x ∂μ)^2 ≤ ∫ x, (g x)^2 ∂μ := by
  let A := ∫ x, g x ∂μ
  have hi : Integrable g μ :=
    (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hG)
  have hi2 : Integrable (fun x => (g x)^2) μ := by
    refine (integrable_const (C^2)).mono' (hg.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun x => ?_))
    rw [norm_pow, sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    exact (hG x).trans (le_abs_self C)
  have hA : (0 : ℝ) ≤ ∫ x, (g x-A)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  simp_rw [sub_sq] at hA
  have hCross : Integrable (fun x => 2*g x*A) μ := (hi.const_mul 2).mul_const A
  have hPlus : (∫ x, (g x)^2-2*g x*A+A^2 ∂μ) =
      (∫ x, (g x)^2 - 2*g x*A ∂μ) + ∫ _x, A^2 ∂μ :=
    integral_add (hi2.sub hCross) (integrable_const (A^2))
  have hMinus : (∫ x, (g x)^2 - 2*g x*A ∂μ) =
      (∫ x, (g x)^2 ∂μ) - ∫ x, 2*g x*A ∂μ := integral_sub hi2 hCross
  rw [hPlus,hMinus,integral_const,smul_eq_mul] at hA
  have he : (∫ x, 2*g x*A ∂μ) = 2*A^2 := by
    simp_rw [mul_right_comm (2 : ℝ) _ A, integral_const_mul]
    change (2*A)*A = 2*A^2
    ring
  rw [he] at hA
  have hMass : μ.real univ ≤ 1 := by
    simpa only [measureReal_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hm
  have hBound : μ.real univ * A^2 ≤ A^2 :=
    mul_le_of_le_one_left (sq_nonneg A) hMass
  change A^2 ≤ _
  linarith only [hA,hBound]

/-- Reversibility and exact subprobability imply square-integral contraction
on bounded measurable square-integrable tests. -/
theorem reversibleKernel_square_integrable {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [SFinite ν] (κ : Kernel S S) [IsFiniteKernel κ]
    (hκ : ∀ x, κ x univ ≤ 1) (hrev : Measure.map Prod.swap (ν ⊗ₘ κ) = ν ⊗ₘ κ)
    (g : S → ℝ) (hg : Measurable g) (hgi : Integrable (fun y => (g y)^2) ν)
    (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun x => (∫ y, g y ∂κ x)^2) ν ∧
      (∫ x, (∫ y, g y ∂κ x)^2 ∂ν) ≤ ∫ x, (g x)^2 ∂ν := by
  obtain ⟨hi,hL⟩ := reversibleKernel_nonnegative_integral_integrable ν κ hκ hrev
    (fun y => (g y)^2) (hg.pow_const 2) hgi (fun _ => sq_nonneg _)
  have hq (x : S) : (∫ y, g y ∂κ x)^2 ≤ ∫ y, (g y)^2 ∂κ x :=
    sq_integral_le_integral_sq (κ x) (hκ x) g hg C hG
  have hh : Integrable (fun x => (∫ y, g y ∂κ x)^2) ν := by
    refine hi.mono' (hg.stronglyMeasurable.integral_kernel.measurable.pow_const 2).aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hq x)
  exact ⟨hh,(integral_mono hh hi hq).trans hL⟩

private theorem square_error_le {ν : Measure ℝ} {f g : ℝ → ℝ} {C : ℝ}
    (hf : Integrable (fun x => (f x)^2) ν) (hg : Integrable (fun x => (g x)^2) ν)
    (hCross : Integrable (fun x => f x*g x) ν)
    (hContract : (∫ x, (g x)^2 ∂ν) ≤ ∫ x, (f x)^2 ∂ν)
    (hCmp : (∫ x, (f x)^2 - f x*g x ∂ν) ≤ C) :
    (∫ x, (g x-f x)^2 ∂ν) ≤ 2*C := by
  have hDiff : (∫ x, (f x)^2 - f x*g x ∂ν) =
      (∫ x, (f x)^2 ∂ν) - ∫ x, f x*g x ∂ν := integral_sub hf hCross
  have he : (fun x => (g x-f x)^2) = fun x => (g x)^2 - 2*(f x*g x) + (f x)^2 := by
    funext x
    ring
  have hLin : (∫ x, (g x-f x)^2 ∂ν) =
      (∫ x, (g x)^2 ∂ν) - 2*(∫ x, f x*g x ∂ν) + ∫ x, (f x)^2 ∂ν := by
    rw [he]
    calc
      _ = (∫ x, (g x)^2-2*(f x*g x) ∂ν) + ∫ x, (f x)^2 ∂ν :=
        integral_add (hg.sub (hCross.const_mul 2)) hf
      _ = _ := by
        have he' : (∫ x, (g x)^2-2*(f x*g x) ∂ν) =
            (∫ x, (g x)^2 ∂ν) - ∫ x, 2*(f x*g x) ∂ν :=
          integral_sub hg (hCross.const_mul 2)
        rw [he', integral_const_mul]
  rw [hDiff] at hCmp
  rw [hLin]
  linarith only [hContract,hCmp]

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- The actual scalar killed transition contracts the square integral with
respect to the speed measure, also when that measure has infinite mass. -/
theorem realTimeKernel_square_integrable
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (t : ℝ≥0)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hi : Integrable (fun y => (g y)^2) (scalarSpeedMeasure a b I c k))
    (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C) :
    let ν := scalarSpeedMeasure a b I c k
    Integrable (fun x => (∫ y, g y ∂F.realTimeKernel R t x)^2) ν ∧
      (∫ x, (∫ y, g y ∂F.realTimeKernel R t x)^2 ∂ν) ≤ ∫ x, (g x)^2 ∂ν := by
  exact reversibleKernel_square_integrable _ (F.realTimeKernel R t)
    (fun x => F.realStartKernel_mass_le_one R (x,t)) (F.speedPairMeasure_swap R hnull hc hk t)
    g hg hi C hG

/-- The same actual kernel contracts the square integral of bounded complex
tests, the scalar field used by the positive-operator functional calculus. -/
theorem realTimeKernel_complex_normSq_integrable
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (t : ℝ≥0)
    (g : ℝ → ℂ) (hg : Measurable g)
    (hi : Integrable (fun y => ‖g y‖^2) (scalarSpeedMeasure a b I c k))
    (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C) :
    let ν := scalarSpeedMeasure a b I c k
    Integrable (fun x => ‖∫ y, g y ∂F.realTimeKernel R t x‖^2) ν ∧
      (∫ x, ‖∫ y, g y ∂F.realTimeKernel R t x‖^2 ∂ν) ≤ ∫ x, ‖g x‖^2 ∂ν := by
  let ν := scalarSpeedMeasure a b I c k
  let κ := F.realTimeKernel R t
  obtain ⟨hD,hCon⟩ := F.realTimeKernel_square_integrable R hnull hc hk t
    (fun y => ‖g y‖) hg.norm hi C (fun y => by simpa only [norm_norm] using hG y)
  have hNorm (x : ℝ) : ‖∫ y, g y ∂κ x‖^2 ≤ (∫ y, ‖g y‖ ∂κ x)^2 := by
    have hn : (0 : ℝ) ≤ ∫ y, ‖g y‖ ∂κ x := integral_nonneg (fun _ => norm_nonneg _)
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hn]
    exact norm_integral_le_integral_norm _
  have hs : Measurable (fun x => ‖∫ y, g y ∂κ x‖^2) :=
    hg.stronglyMeasurable.integral_kernel.measurable.norm.pow_const 2
  have hD' : Integrable (fun x => (∫ y, ‖g y‖ ∂κ x)^2) ν := hD
  have hInt : Integrable (fun x => ‖∫ y, g y ∂κ x‖^2) ν :=
    hD'.mono' hs.aestronglyMeasurable
      (ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hNorm x))
  exact ⟨hInt,(integral_mono hInt hD' hNorm).trans hCon⟩

/-- The square-integral error of the actual killed transition is O(t) on
compactly supported interior C² tests. -/
theorem realTimeKernel_compactTest_square_error_le
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f)
    (hKI : tsupport f ⊆ I) :
    let ν := scalarSpeedMeasure a b I c k
    ∃ D : ℝ≥0, ∀ t : ℝ≥0,
      (∫ x, ((∫ y, f y ∂F.realTimeKernel R t x) - f x)^2 ∂ν) ≤
        2*(D : ℝ)*(t : ℝ)*(∫ x, ‖f x‖ ∂ν) := by
  let ν := scalarSpeedMeasure a b I c k
  obtain ⟨D,hD⟩ := F.norm_integral_kernel_sub_initial_le R f hf hK hKI
  obtain ⟨C,hC⟩ := exists_nnreal_bound_of_compactSupport hf.continuous hK
  have hI : Integrable f ν :=
    integrable_scalarSpeedMeasure_compactSupport R hc hk hf.continuous hK hKI
  have hIsq : Integrable (fun x => (f x)^2) ν := by
    simpa only [pow_two] using hI.mul_bdd hf.continuous.aestronglyMeasurable (ae_of_all _ hC)
  refine ⟨D,fun t => ?_⟩
  let κ := F.realTimeKernel R t
  let A (x : ℝ) := ∫ y, f y ∂κ x
  have hA : Measurable A := hf.continuous.stronglyMeasurable.integral_kernel.measurable
  have hA_B (x : ℝ) : ‖A x‖ ≤ (C : ℝ) :=
    norm_integral_subprobability_le (κ x) (F.realStartKernel_mass_le_one R (x,t)) C.coe_nonneg hC
  have hCross : Integrable (fun x => f x * A x) ν :=
    hI.mul_bdd hA.aestronglyMeasurable (ae_of_all _ hA_B)
  obtain ⟨hAsq,hContract⟩ :=
    F.realTimeKernel_square_integrable R hnull hc hk t f hf.continuous.measurable hIsq C hC
  have hCmp : (∫ x, (f x)^2 - f x*A x ∂ν) ≤
      (D : ℝ)*(t : ℝ)*(∫ x, ‖f x‖ ∂ν) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hIsq.sub hCross) (hI.norm.const_mul _) ?_
    filter_upwards [ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R : ν Iᶜ = 0)] with x hx
    have hx' : x ∈ I := hx
    have h : ‖A x-f x‖ ≤ (D : ℝ)*(t : ℝ) := by
      change ‖(∫ y, f y ∂κ x)-f x‖ ≤ (D : ℝ)*(t : ℝ)
      rw [show κ x = F.kernel R (⟨x,hx'⟩,t) from
        extendStartKernel_apply_of_mem R.isOpen.measurableSet _ (x,t) hx']
      exact hD ⟨x,hx'⟩ t
    calc
      _ = f x*(f x-A x) := by ring
      _ ≤ ‖f x*(f x-A x)‖ := le_abs_self _
      _ = ‖A x-f x‖*‖f x‖ := by rw [norm_mul, norm_sub_rev, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
  change (∫ x, (A x-f x)^2 ∂ν) ≤ _
  calc
    _ ≤ 2*((D : ℝ)*(t : ℝ)*(∫ x, ‖f x‖ ∂ν)) :=
      square_error_le (f := f) (g := A) hIsq hAsq hCross hContract hCmp
    _ = _ := by ring

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
