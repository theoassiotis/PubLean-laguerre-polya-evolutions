module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorFeller
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilling
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.RegularStoppedWeakLaw

/-! Feller continuity for the actual jointly measurable compact scalar kernel. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {A C c l u : ℝ} {I : Set ℝ} {T : ℝ≥0}
    (F : CompactScalarKernelFamily a b l u T hB ℱ hBa hind)

/-- Extend the actual kernel on the open compact interval by zero. -/
def CompactScalarKernelFamily.zeroExtension (x : ℝ) (t : ℝ≥0) : Measure ℝ :=
  if hx : x ∈ Ioo l u then F.kernel (⟨x,hx⟩, t) else 0

/-- Every actual compact kernel in the checked scalar family has the
positive-time Feller property. The choice of representative stopped
solutions drops out through exact-(R) compact weak-law uniqueness. -/
theorem CompactScalarKernelFamily.continuous_integral_zeroExtension
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc A C ⊆ I) (hc : c ∈ I)
    (hAl : A < l) (hlu : l < u) (huC : u < C) {t : ℝ≥0}
    (ht : 0 < t) (htT : t < T) (f : ℝ → ℝ) (hf : Continuous f)
    (M : ℝ≥0) (hM : ∀ y, ‖f y‖ ≤ (M : ℝ)) :
    Continuous (fun x : Icc l u => ∫ y, f y ∂(F.zeroExtension x.val t)) := by
  have hT := ht.trans htT
  obtain ⟨G⟩ := exists_fixedAnchor_rawScalarFamily hB ℱ hBa hind hnull R A C c
    (hAl.trans (hlu.trans huC)) hc hI
  let J (x : Icc l u) : Ioo A C :=
    ⟨x.val, hAl.trans_le x.property.1, x.property.2.trans_lt huC⟩
  have he (x : Icc l u) :
      F.zeroExtension x.val t = G.compactKilledLaw (J x) l u t := by
    by_cases hx : x.val ∈ Ioo l u
    · obtain ⟨S,hPath,N,hN⟩ := G.stopped (J x) l u hAl hx.1 hx.2 huC T hT
      rw [CompactScalarKernelFamily.zeroExtension, dite_eq_left hx,
        G.compactKilledLaw_eq_prefix (J x) l u t htT S hPath]
      exact regular_bounded_stopped_killedLaw_eq hB hB ℱ ℱ hBa hBa hind hind hnull hnull
        R A l x.val u C hAl hx.1 hx.2 huC hI T hT (F.stopped ⟨x.val,hx⟩) S
        (F.cap ⟨x.val,hx⟩) N (F.bounded ⟨x.val,hx⟩) hN t
    · rw [CompactScalarKernelFamily.zeroExtension, dite_eq_right hx,
        G.compactKilledLaw_eq_zero_of_initial_not_mem (J x) l u hx t]
  simp_rw [he]
  exact G.continuous_compactKilledLaw_integral R hI hAl huC ht f hf M hM

end InterlacingDiffusions.Stochastic.ScalarStartLaw
