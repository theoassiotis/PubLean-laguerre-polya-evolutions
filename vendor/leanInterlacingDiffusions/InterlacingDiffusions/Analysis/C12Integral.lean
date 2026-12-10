module

public import InterlacingDiffusions.Analysis.C12LocalJets
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Actual integration of genuine local C¹,² jets over a compact terminal
carrier with a finite measure.  All interchange and domination properties are
proved from joint continuity; no global source bounds are assumed. -/

set_option maxSynthPendingDepth 4

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Metric Function
open scoped Topology

namespace InterlacingDiffusions.Analysis

namespace CompactParametricIntegral

variable {A : Type*} [MetricSpace A] [CompactSpace A]
  [MeasurableSpace A] [BorelSpace A]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {S : Set H} {f : H → A → B}

omit [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [NormedSpace ℝ H] [NormedSpace ℝ B] in
/-- A terminal slice of a jointly continuous family is continuous. -/
lemma continuous_slice (hf : ContinuousOn (uncurry f) (S ×ˢ univ))
    {p : H} (hp : p ∈ S) : Continuous (f p) := by
  apply continuousOn_univ.mp
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun a _ => ⟨hp,mem_univ a⟩)

omit [NormedSpace ℝ H] [NormedSpace ℝ B] in
/-- Every continuous compact terminal slice is Bochner integrable. -/
lemma integrable_slice (μ : Measure A) [IsFiniteMeasure μ]
    (hf : ContinuousOn (uncurry f) (S ×ˢ univ)) {p : H} (hp : p ∈ S) :
    Integrable (f p) μ := by
  have h := (continuous_slice hf hp).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  simpa only [integrableOn_univ] using h

omit [MeasurableSpace A] [BorelSpace A] [NormedSpace ℝ B] in
/-- Joint continuity provides a deterministic local bound uniform over every
terminal parameter. -/
lemma exists_local_bound [FiniteDimensional ℝ H] (hS : IsOpen S)
    (hf : ContinuousOn (uncurry f) (S ×ˢ univ)) {p : H} (hp : p ∈ S) :
    ∃ r : ℝ, 0 < r ∧ closedBall p r ⊆ S ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q ∈ closedBall p r, ∀ a : A, ‖f q a‖ ≤ C := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hp)
  have hcompact : IsCompact (closedBall p r ×ˢ (univ : Set A)) :=
    (isCompact_closedBall p r).prod isCompact_univ
  have hc : ContinuousOn (uncurry f) (closedBall p r ×ˢ (univ : Set A)) :=
    hf.mono (prod_mono hsub Subset.rfl)
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn hc
  exact ⟨r,hr,hsub,max 0 C,le_max_left _ _,fun q hq a =>
    (hC (q,a) ⟨hq,mem_univ a⟩).trans (le_max_right _ _)⟩

/-- Actual Fréchet differentiation under a compact terminal integral.  The
integrable local bound is derived, rather than supplied as an input. -/
lemma hasFDerivAt_integral [FiniteDimensional ℝ H] [CompleteSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] {df : H → A → H →L[ℝ] B}
    (hS : IsOpen S) (hf : ContinuousOn (uncurry f) (S ×ˢ univ))
    (hdf : ContinuousOn (uncurry df) (S ×ˢ univ))
    (hd : ∀ p ∈ S, ∀ a, HasFDerivAt (fun q => f q a) (df p a) p)
    {p : H} (hp : p ∈ S) :
    HasFDerivAt (fun q => ∫ a, f q a ∂μ) (∫ a, df p a ∂μ) p := by
  obtain ⟨r,hr,hsub,C,hC,hbound⟩ := exists_local_bound hS hdf hp
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := closedBall p r) (bound := fun _ => C) (closedBall_mem_nhds _ hr)
  · filter_upwards [hS.mem_nhds hp] with q hq
    exact (integrable_slice μ hf hq).aestronglyMeasurable
  · exact integrable_slice μ hf hp
  · exact (integrable_slice μ hdf hp).aestronglyMeasurable
  · exact ae_of_all _ fun a q hq => hbound q hq a
  · exact integrable_const C
  · exact ae_of_all _ fun a q hq => hd q (hsub hq) a

/-- Actual elementary time differentiation under a compact terminal integral. -/
lemma hasDerivAt_integral (μ : Measure A) [IsFiniteMeasure μ]
    {S : Set ℝ} {f df : ℝ → A → B} [CompleteSpace B]
    (hS : IsOpen S) (hf : ContinuousOn (uncurry f) (S ×ˢ univ))
    (hdf : ContinuousOn (uncurry df) (S ×ˢ univ))
    (hd : ∀ p ∈ S, ∀ a, HasDerivAt (fun q => f q a) (df p a) p)
    {p : ℝ} (hp : p ∈ S) :
    HasDerivAt (fun q => ∫ a, f q a ∂μ) (∫ a, df p a ∂μ) p := by
  obtain ⟨r,hr,hsub,C,hC,hbound⟩ := exists_local_bound hS hdf hp
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := closedBall p r) (bound := fun _ => C) (closedBall_mem_nhds _ hr)
    (μ := μ) ?_ (integrable_slice μ hf hp) ?_ ?_ (integrable_const C) ?_).2
  · filter_upwards [hS.mem_nhds hp] with q hq
    exact (integrable_slice μ hf hq).aestronglyMeasurable
  · exact (integrable_slice μ hdf hp).aestronglyMeasurable
  · exact ae_of_all _ fun a q hq => hbound q hq a
  · exact ae_of_all _ fun a q hq => hd q (hsub hq) a

omit [NormedSpace ℝ H] in
/-- Continuity of the actual compact terminal integral on the source domain. -/
lemma continuousOn_integral (μ : Measure A) [IsFiniteMeasure μ]
    (hf : ContinuousOn (uncurry f) (S ×ˢ univ)) :
    ContinuousOn (fun p => ∫ a, f p a ∂μ) S :=
  continuousOn_integral_of_compact_support isCompact_univ hf (by simp)

end CompactParametricIntegral

section TimeSpace

variable {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {U : Set (ℝ × E)} {f : A → ℝ → E → B}

omit [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [NormedSpace ℝ E] [NormedSpace ℝ B] in
/-- Joint terminal continuity restricted to a time slice. -/
lemma continuousOn_terminal_timeSlice
    (hf : ContinuousOn (fun q : (ℝ × E) × A => f q.2 q.1.1 q.1.2) (U ×ˢ univ)) (x : E) :
    ContinuousOn (uncurry (fun t a => f a t x))
      (({t : ℝ | (t,x) ∈ U}) ×ˢ univ) :=
  hf.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
    (fun _ hq => hq)

omit [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [NormedSpace ℝ E] [NormedSpace ℝ B] in
/-- Joint terminal continuity restricted to a spatial slice. -/
lemma continuousOn_terminal_spaceSlice
    (hf : ContinuousOn (fun q : (ℝ × E) × A => f q.2 q.1.1 q.1.2) (U ×ˢ univ)) (t : ℝ) :
    ContinuousOn (uncurry (fun x a => f a t x))
      (({x : E | (t,x) ∈ U}) ×ˢ univ) :=
  hf.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ hq => hq)

namespace C12JetsOn

variable [FiniteDimensional ℝ E] {F : A → ℝ → E → ℝ}

/-- Integrating a family of genuine local separate jets over a compact terminal
carrier produces the actual jets of the integral.  All jet integrability and
local domination follow from the displayed joint continuity assumptions. -/
def integral (μ : Measure A) [IsFiniteMeasure μ] (J : ∀ a, C12JetsOn U (F a))
    (hU : IsOpen U)
    (hF : ContinuousOn (fun q : (ℝ × E) × A => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).time q.1.1 q.1.2) (U ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).space q.1.1 q.1.2) (U ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).hessian q.1.1 q.1.2) (U ×ˢ univ)) :
    C12JetsOn U (fun t x => ∫ a, F a t x ∂μ) where
  time t x := ∫ a, (J a).time t x ∂μ
  space t x := ∫ a, (J a).space t x ∂μ
  hessian t x := ∫ a, (J a).hessian t x ∂μ
  continuous_value := CompactParametricIntegral.continuousOn_integral μ hF
  continuous_time := CompactParametricIntegral.continuousOn_integral μ ht
  continuous_space := CompactParametricIntegral.continuousOn_integral μ hx
  continuous_hessian := CompactParametricIntegral.continuousOn_integral μ hxx
  hasDerivAt_time _t x hp :=
    CompactParametricIntegral.hasDerivAt_integral μ
      (hU.preimage (continuous_id.prodMk continuous_const))
      (continuousOn_terminal_timeSlice hF x) (continuousOn_terminal_timeSlice ht x)
      (fun s hs a => (J a).hasDerivAt_time s x hs) hp
  hasFDerivAt_space t _x hp :=
    CompactParametricIntegral.hasFDerivAt_integral μ
      (hU.preimage (continuous_const.prodMk continuous_id))
      (continuousOn_terminal_spaceSlice hF t) (continuousOn_terminal_spaceSlice hx t)
      (fun y hy a => (J a).hasFDerivAt_space t y hy) hp
  hasFDerivAt_hessian t _x hp :=
    CompactParametricIntegral.hasFDerivAt_integral μ
      (hU.preimage (continuous_const.prodMk continuous_id))
      (continuousOn_terminal_spaceSlice hx t) (continuousOn_terminal_spaceSlice hxx t)
      (fun y hy a => (J a).hasFDerivAt_hessian t y hy) hp

omit [MeasurableSpace A] [BorelSpace A] in
/-- A full time-space neighborhood has one deterministic bound for all four
jointly continuous jets, uniformly over the compact terminal carrier. -/
lemma exists_local_jet_bound (J : ∀ a, C12JetsOn U (F a)) (hU : IsOpen U)
    (hF : ContinuousOn (fun q : (ℝ × E) × A => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).time q.1.1 q.1.2) (U ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).space q.1.1 q.1.2) (U ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).hessian q.1.1 q.1.2) (U ×ˢ univ))
    {p : ℝ × E} (hp : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ closedBall p r ⊆ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q ∈ closedBall p r, ∀ a : A, |F a q.1 q.2| ≤ C ∧
        |(J a).time q.1 q.2| ≤ C ∧ ‖(J a).space q.1 q.2‖ ≤ C ∧
        ‖(J a).hessian q.1 q.2‖ ≤ C := by
  let f : (ℝ × E) → A → ℝ × ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)) :=
    fun p a => (F a p.1 p.2,(J a).time p.1 p.2,(J a).space p.1 p.2,(J a).hessian p.1 p.2)
  have hf : ContinuousOn (uncurry f) (U ×ˢ univ) := hF.prodMk (ht.prodMk (hx.prodMk hxx))
  obtain ⟨r,hr,hsub,C,hC,hb⟩ := CompactParametricIntegral.exists_local_bound hU hf hp
  refine ⟨r,hr,hsub,C,hC,?_⟩
  intro q hq a
  have hb := hb q hq a
  simpa only [f,Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hb

omit [FiniteDimensional ℝ E] in
/-- Actual integrability of every displayed jet at a source point. -/
lemma integrable_jets (μ : Measure A) [IsFiniteMeasure μ] (J : ∀ a, C12JetsOn U (F a))
    (hF : ContinuousOn (fun q : (ℝ × E) × A => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).time q.1.1 q.1.2) (U ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).space q.1.1 q.1.2) (U ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).hessian q.1.1 q.1.2) (U ×ˢ univ))
    {t : ℝ} {x : E} (hp : (t,x) ∈ U) :
    Integrable (fun a => F a t x) μ ∧ Integrable (fun a => (J a).time t x) μ ∧
      Integrable (fun a => (J a).space t x) μ ∧ Integrable (fun a => (J a).hessian t x) μ :=
  ⟨CompactParametricIntegral.integrable_slice (f := fun p a => F a p.1 p.2) μ hF hp,
    CompactParametricIntegral.integrable_slice (f := fun p a => (J a).time p.1 p.2) μ ht hp,
    CompactParametricIntegral.integrable_slice (f := fun p a => (J a).space p.1 p.2) μ hx hp,
    CompactParametricIntegral.integrable_slice (f := fun p a => (J a).hessian p.1 p.2) μ hxx hp⟩

/-- Multiplication by a signed real constant uses actual separate product rules. -/
def const_mul {G : ℝ → E → ℝ} (J : C12JetsOn U G) (c : ℝ) :
    C12JetsOn U (fun t x => c * G t x) where
  time t x := c * J.time t x
  space t x := c • J.space t x
  hessian t x := c • J.hessian t x
  continuous_value := continuousOn_const.mul J.continuous_value
  continuous_time := continuousOn_const.mul J.continuous_time
  continuous_space := (continuous_const : Continuous (fun _ : ℝ × E => c)).continuousOn.smul
    J.continuous_space
  continuous_hessian := (continuous_const : Continuous (fun _ : ℝ × E => c)).continuousOn.smul
    J.continuous_hessian
  hasDerivAt_time t x hp := (J.hasDerivAt_time t x hp).const_mul c
  hasFDerivAt_space t x hp := (J.hasFDerivAt_space t x hp).const_smul c
  hasFDerivAt_hessian t x hp := (J.hasFDerivAt_hessian t x hp).const_smul c

/-- A continuous signed terminal weight requires no positivity hypothesis.  Its
weighted value and every weighted jet are genuinely integrated. -/
def weightedIntegral (μ : Measure A) [IsFiniteMeasure μ] (J : ∀ a, C12JetsOn U (F a))
    (w : A → ℝ) (hw : Continuous w) (hU : IsOpen U)
    (hF : ContinuousOn (fun q : (ℝ × E) × A => F q.2 q.1.1 q.1.2) (U ×ˢ univ))
    (ht : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).time q.1.1 q.1.2) (U ×ˢ univ))
    (hx : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).space q.1.1 q.1.2) (U ×ˢ univ))
    (hxx : ContinuousOn (fun q : (ℝ × E) × A => (J q.2).hessian q.1.1 q.1.2) (U ×ˢ univ)) :
    C12JetsOn U (fun t x => ∫ a, w a * F a t x ∂μ) :=
  integral μ (fun a => (J a).const_mul (w a)) hU
    ((hw.comp continuous_snd).continuousOn.mul hF)
    ((hw.comp continuous_snd).continuousOn.mul ht)
    ((hw.comp continuous_snd).continuousOn.smul hx)
    ((hw.comp continuous_snd).continuousOn.smul hxx)

end C12JetsOn
end TimeSpace
end InterlacingDiffusions.Analysis
