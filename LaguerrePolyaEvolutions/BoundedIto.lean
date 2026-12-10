module

public import LaguerrePolyaEvolutions.BoundedItoEvents
public import LaguerrePolyaEvolutions.BoundedItoShift

/-! The original-filtration bounded stopped Itô test for Assiotis–Li
(43)–(46). Testing after a deterministic shift gives all original past events. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft LaguerreGeneral.Internal.ItoTimeShift

/-- A compactly bounded continuous process with the specified martingales and
cross compensators satisfies Itô's martingale test on the same filtration. -/
theorem BoundedItoData.itoResidual_martingale {Ω ι : Type} [m : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {X : Process Ω (ι → ℝ)} {a : ι → Process Ω ℝ} {q : ι → ι → Process Ω ℝ} {K : Set (ι → ℝ)}
    (h : BoundedItoData P F X a q K) (hK : IsCompact K) (hKc : Convex ℝ K)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) : Martingale (itoResidual f X a q) F P := by
  obtain ⟨hprog, C, hC⟩ := h.density_progressive_bounded hK hf
  have ha (t : Time) : StronglyMeasurable[F t] (fun ω => f (X t ω)) :=
    hf.continuous.comp_stronglyMeasurable (h.state_adapted t)
  have ha0 (t : Time) : StronglyMeasurable[F t] (fun ω => f (X 0 ω)) := (ha 0).mono (F.mono bot_le)
  have hpa : StronglyAdapted F (primitive (itoDensity f X a q)) :=
    stronglyAdapted_timeIntegral_of_progressive hprog
  have had : StronglyAdapted F (itoResidual f X a q) := fun t => ((ha t).sub (ha0 t)).sub (hpa t)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hfi (t : Time) : Integrable (fun ω => f (X t ω)) P :=
    Integrable.of_bound ((ha t).mono (F.le t)).aestronglyMeasurable D
      (ae_of_all _ fun ω => hD _ (h.state_mem t ω))
  have hi (t : Time) : Integrable (itoResidual f X a q t) P :=
    ((hfi t).sub (hfi 0)).sub (integrable_primitive hprog hC t)
  refine ⟨had, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (had s).aestronglyMeasurable).symm⟩
  intro A hA _
  let u := t - s
  have hu : s + u = t := add_tsub_cancel_of_le hst
  have hA' : MeasurableSet[shiftedFiltration F s 0] A := by
    change MeasurableSet[F (s + 0)] A
    rw [add_zero]
    exact hA
  have ht := setIntegral_itoResidual_eq_zero (h.shift s) hK hKc hf u hA'
  have he (ω : Ω) : itoResidual f (fun r => X (s + r)) (fun i r => a i (s + r))
      (fun i j r => q i j (s + r)) u ω = itoResidual f X a q t ω - itoResidual f X a q s ω := by
    have hp := itoGenerator_primitive_shift_eq_sub f X a q hprog hC s u ω
    unfold itoResidual primitive itoDensity
    rw [hp]
    simp only [hu, add_zero]
    ring
  simp_rw [he] at ht
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at ht
  exact (sub_eq_zero.mp ht).symm

end LaguerrePolyaEvolutions
