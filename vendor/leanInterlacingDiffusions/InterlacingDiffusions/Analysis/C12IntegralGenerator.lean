module

public import InterlacingDiffusions.Analysis.C12Integral

/-! Coordinate evaluation and backward generators commute with the actual
compact terminal integrals. Coefficients are independent of the terminal
parameter; no positivity of a kernel or a terminal weight is required. -/

set_option maxSynthPendingDepth 4

@[expose] public section
noncomputable section

open Set MeasureTheory Function
open scoped BigOperators

namespace InterlacingDiffusions.Analysis.C12JetsOn

variable {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {U : Set (ℝ × (ι → ℝ))} {F : A → ℝ → (ι → ℝ) → ℝ}
variable (μ : Measure A) [IsFiniteMeasure μ] (J : ∀ a, C12JetsOn U (F a)) (hU : IsOpen U)
variable (hF : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × A => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
variable (ht : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × A => (J q.2).time q.1.1 q.1.2) (U ×ˢ univ))
variable (hx : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × A => (J q.2).space q.1.1 q.1.2) (U ×ˢ univ))
variable (hxx : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × A => (J q.2).hessian q.1.1 q.1.2) (U ×ˢ univ))

/-- The actual integrated gradient evaluates to the integral of a coordinate jet. -/
lemma integral_partial (i : ι) {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ U) :
    (integral μ J hU hF ht hx hxx).partial i t x = ∫ a, (J a).partial i t x ∂μ := by
  change (∫ a, (J a).space t x ∂μ) (Pi.single i 1) = _
  exact ContinuousLinearMap.integral_apply (integrable_jets μ J hF ht hx hxx hp).2.2.1 _

/-- Both actual Hessian evaluations commute with the terminal integral. -/
lemma integral_secondPartial (i j : ι) {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ U) :
    (integral μ J hU hF ht hx hxx).secondPartial i j t x =
      ∫ a, (J a).secondPartial i j t x ∂μ := by
  have hi := (integrable_jets μ J hF ht hx hxx hp).2.2.2
  change (∫ a, (J a).hessian t x ∂μ) (Pi.single i 1) (Pi.single j 1) = _
  rw [ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap (Pi.single i 1))]
  rfl

include hF ht hx hxx in
/-- The coordinate gradient and Hessian terminal functions are integrable. -/
lemma integrable_coordinates {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ U) :
    (∀ i, Integrable (fun a => (J a).partial i t x) μ) ∧
      (∀ i j, Integrable (fun a => (J a).secondPartial i j t x) μ) := by
  have h := integrable_jets μ J hF ht hx hxx hp
  exact ⟨fun i => h.2.2.1.apply_continuousLinearMap (Pi.single i 1),
    fun i j => (h.2.2.2.apply_continuousLinearMap (Pi.single i 1)).apply_continuousLinearMap
      (Pi.single j 1)⟩

/-- The backward generator with terminal-independent coefficients commutes with
actual integration.  The diffusion coefficient here multiplies the Hessian
itself (for noise σ, take a = σ²/2). -/
lemma integral_generator (a b : ι → ℝ) {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ U) :
    (integral μ J hU hF ht hx hxx).time t x +
      ∑ i, (a i * (integral μ J hU hF ht hx hxx).secondPartial i i t x +
        b i * (integral μ J hU hF ht hx hxx).partial i t x) =
    ∫ z, (J z).time t x + ∑ i, (a i * (J z).secondPartial i i t x +
      b i * (J z).partial i t x) ∂μ := by
  have h := integrable_jets μ J hF ht hx hxx hp
  obtain ⟨h₁,h₂⟩ := integrable_coordinates μ J hF ht hx hxx hp
  have hs (i : ι) : Integrable (fun z => a i * (J z).secondPartial i i t x +
      b i * (J z).partial i t x) μ :=
    ((h₂ i i).const_mul (a i)).add ((h₁ i).const_mul (b i))
  rw [integral_add h.2.1 (integrable_finsetSum _ (fun i _ => hs i)),
    integral_finsetSum _ (fun i _ => hs i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_add ((h₂ i i).const_mul (a i)) ((h₁ i).const_mul (b i)),
    integral_const_mul,integral_const_mul,
    integral_secondPartial μ J hU hF ht hx hxx i i hp,
    integral_partial μ J hU hF ht hx hxx i hp]

/-- A genuine family of backward solutions integrates to a genuine backward
solution, including for signed kernels and signed continuous terminal weights. -/
lemma integral_generator_zero (a b : ι → ℝ) {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ U)
    (hPDE : ∀ z, (J z).time t x + ∑ i, (a i * (J z).secondPartial i i t x +
      b i * (J z).partial i t x) = 0) :
    (integral μ J hU hF ht hx hxx).time t x +
      ∑ i, (a i * (integral μ J hU hF ht hx hxx).secondPartial i i t x +
        b i * (integral μ J hU hF ht hx hxx).partial i t x) = 0 := by
  rw [integral_generator μ J hU hF ht hx hxx a b hp]
  simp_rw [hPDE]
  exact integral_zero _ _

/-- Continuous signed terminal weights preserve the actual backward equation
under integration.  No sign condition on the weight or the kernel is used. -/
lemma weightedIntegral_generator_zero (w : A → ℝ) (hw : Continuous w)
    (a b : ι → ℝ) {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ U)
    (hPDE : ∀ z, (J z).time t x + ∑ i, (a i * (J z).secondPartial i i t x +
      b i * (J z).partial i t x) = 0) :
    (weightedIntegral μ J w hw hU hF ht hx hxx).time t x +
      ∑ i, (a i * (weightedIntegral μ J w hw hU hF ht hx hxx).secondPartial i i t x +
        b i * (weightedIntegral μ J w hw hU hF ht hx hxx).partial i t x) = 0 := by
  unfold weightedIntegral
  apply integral_generator_zero μ (fun z => (J z).const_mul (w z)) hU
    ((hw.comp continuous_snd).continuousOn.mul hF)
    ((hw.comp continuous_snd).continuousOn.mul ht)
    ((hw.comp continuous_snd).continuousOn.smul hx)
    ((hw.comp continuous_snd).continuousOn.smul hxx) a b hp
  intro z
  have heq : w z * (J z).time t x +
      ∑ i, (a i * (w z * (J z).secondPartial i i t x) +
        b i * (w z * (J z).partial i t x)) =
      w z * ((J z).time t x + ∑ i, (a i * (J z).secondPartial i i t x +
        b i * (J z).partial i t x)) := by
    rw [mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hPDE z,mul_zero] at heq
  simpa only [const_mul,«partial»,secondPartial,smul_apply,smul_eq_mul] using heq

end InterlacingDiffusions.Analysis.C12JetsOn
