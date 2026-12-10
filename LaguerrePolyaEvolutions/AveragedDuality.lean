module

public import LaguerrePolyaEvolutions.BackwardDuality
public import GLNSpde.Entire.GLResidual

/-! The test-event averaging step (48) of Proposition 3.3. The premise is the
product local-martingale identity (46) and an integrable event-weighted envelope.
Neither a Markov property nor a canonical-filtration law is a premise. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Interval Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

/-- The product residual in (46), for a fixed probe and its finite generator action. -/
noncomputable def probeResidual {Ω S : Type} [TopologicalSpace S] (X : Ω → Path S)
    (H G : S → ℂ) (t : Time) (ω : Ω) : ℂ :=
  H (X ω t) - H (X ω 0) - timeIntegral (fun r => G (X ω r)) t

/-- Continuity of the observations upgrades adaptation of the supplied process to
strong adaptation of its residual, on the same filtration. -/
theorem stronglyAdapted_probeResidual {Ω S : Type} [m : MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [PseudoMetrizableSpace S] {F : Filtration Time m} {X : Ω → Path S}
    (hX : ∀ t, Measurable[F t] (fun ω => X ω t)) {H G : S → ℂ}
    (hH : Continuous H) (hG : Continuous G) : StronglyAdapted F (probeResidual X H G) := by
  intro t
  have h₀ := (hX 0).mono (F.mono (show (0 : Time) ≤ t from bot_le)) le_rfl
  have hpath : @Measurable Ω (Path S) (F t) (pathFiltration t) X :=
    measurable_iff_comap_le.mpr (pathFiltration_comap_le F X hX t)
  exact (((hH.measurable.comp (hX t)).sub (hH.measurable.comp h₀)).sub
    ((pathFiltration_measurable_timeIntegral hG t).comp hpath)).stronglyMeasurable

private theorem norm_timeIntegral_le {f : Time → ℂ} {t : Time} (C : ℝ)
    (h : ∀ s ≤ t, ‖f s‖ ≤ C) : ‖timeIntegral f t‖ ≤ C * (t : ℝ) := by
  calc
    _ ≤ C * |(t : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      exact h _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    _ = _ := by rw [sub_zero, abs_of_nonneg t.coe_nonneg]

/-- Average the product residual over `A ∩ B`, where `A` is an original-filtration
past event and `B` is an initial cutoff. This is (48) on the interval `[r,t]`. -/
theorem setIntegral_probe_evolution {Ω S : Type} [m : MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [PseudoMetrizableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {X : Ω → Path S} (hXm : Measurable X)
    (hXa : ∀ t, Measurable[F t] (fun ω => X ω t)) {H G : S → ℂ}
    (hH : Continuous H) (hG : Continuous G) (hHbd : ∀ x, ‖H x‖ ≤ 1)
    (hZ : isComplexLocalMartingale P F (probeResidual X H G))
    {r t : Time} (hrt : r ≤ t) {A B : Set Ω}
    (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    {D : Ω → ℝ} (hD : IntegrableOn D B P)
    (hDbd : ∀ᵐ ω ∂P.restrict B, ∀ s ≤ t, ‖G (X ω s)‖ ≤ D ω) :
    (∫ ω in A ∩ B, H (X ω t) ∂P) = (∫ ω in A ∩ B, H (X ω r) ∂P) +
      ∫ s in (r : ℝ)..(t : ℝ), ∫ ω in A ∩ B, G (X ω s.toNNReal) ∂P := by
  let μ := P.restrict (A ∩ B)
  let η := volume.restrict (Ioc (r : ℝ) (t : ℝ))
  let Z := probeResidual X H G
  let f (ω : Ω) (s : ℝ) := G (X ω s.toNNReal)
  have hDμ : Integrable D μ :=
    (show Integrable D (P.restrict B) from hD).mono_measure (Measure.restrict_mono_set P inter_subset_right)
  have hGbd : ∀ᵐ ω ∂μ, ∀ s ≤ t, ‖G (X ω s)‖ ≤ D ω :=
    ae_mono (Measure.restrict_mono_set P inter_subset_right) hDbd
  have hEnv : IntegrableOn (fun ω => 2 + (t : ℝ) * D ω) B P :=
    (integrable_const _).add ((show Integrable D (P.restrict B) from hD).const_mul _)
  have hbound : ∀ᵐ ω ∂P.restrict B, ∀ s ≤ t, ‖Z s ω‖ ≤ 2 + (t : ℝ) * D ω := by
    filter_upwards [hDbd] with ω hω s hs
    have hd0 : 0 ≤ D ω := (norm_nonneg _).trans (hω 0 bot_le)
    calc
      ‖Z s ω‖ ≤ (‖H (X ω s)‖ + ‖H (X ω 0)‖) + ‖timeIntegral (fun v => G (X ω v)) s‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (1 + 1) + D ω * s := add_le_add (add_le_add (hHbd _) (hHbd _))
        (norm_timeIntegral_le _ fun v hv => hω v (hv.trans hs))
      _ ≤ 2 + (t : ℝ) * D ω := by
        rw [mul_comm (t : ℝ), show (1 : ℝ) + 1 = 2 by norm_num]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hd0)
  have hmean : (∫ ω, Z r ω ∂μ) = ∫ ω, Z t ω ∂μ :=
    isComplexLocalMartingale_setIntegral_eq_of_event_envelope hZ
      (stronglyAdapted_probeResidual hXa hH hG) hrt hA hB hEnv hbound
  have hGct (ω : Ω) : Continuous (f ω) :=
    hG.comp ((X ω).continuous.comp continuous_real_toNNReal)
  have hF : Measurable (Function.uncurry f) := hG.measurable.comp <|
    continuous_eval.measurable.comp ((hXm.comp measurable_fst).prodMk
      (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hInt : Integrable (Function.uncurry f) (μ.prod η) := by
    let D' := hDμ.aestronglyMeasurable.mk D
    have hEq : D =ᵐ[μ] D' := hDμ.aestronglyMeasurable.ae_eq_mk
    have hm : Measurable D' := hDμ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    refine ((hDμ.congr hEq).comp_fst η).mono' hF.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hF.norm (hm.comp measurable_fst))).2
    filter_upwards [hGbd, hEq] with ω hω he
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change ‖f ω s‖ ≤ D' ω
    rw [← he]
    exact hω _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  have hShift : (∫ ω, (∫ s in (r : ℝ)..(t : ℝ), f ω s) ∂μ) =
      ∫ s in (r : ℝ)..(t : ℝ), ∫ ω, f ω s ∂μ := by
    simp_rw [intervalIntegral.integral_of_le (show (r : ℝ) ≤ t from hrt)]
    exact (integral_prod _ hInt).symm.trans (integral_prod_symm _ hInt)
  have hHt (s : Time) : Integrable (fun ω => H (X ω s)) μ :=
    Integrable.of_bound ((hH.measurable.comp
      ((ContinuousMap.measurable_eval s).comp hXm)).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω => hHbd (X ω s))
  have hZint (s : Time) (hs : s ≤ t) : Integrable (Z s) μ := by
    have he : Integrable (fun ω => 2 + (t : ℝ) * D ω) μ :=
      (integrable_const _).add (hDμ.const_mul _)
    exact he.mono' (((stronglyAdapted_probeResidual hXa hH hG s).mono (F.le s)).aestronglyMeasurable)
      ((show ∀ᵐ ω ∂μ, ∀ v ≤ t, ‖Z v ω‖ ≤ 2 + (t : ℝ) * D ω from
        ae_mono (Measure.restrict_mono_set P inter_subset_right) hbound).mono fun ω hω => hω s hs)
  have hpoint (ω : Ω) : Z t ω - Z r ω = H (X ω t) - H (X ω r) -
      ∫ s in (r : ℝ)..(t : ℝ), f ω s := by
    unfold Z probeResidual timeIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hGct ω).intervalIntegrable (μ := volume) 0 (r : ℝ))
      ((hGct ω).intervalIntegrable (μ := volume) (r : ℝ) (t : ℝ))]
    abel
  have he : (∫ ω, Z t ω - Z r ω ∂μ) = 0 := by
    rw [integral_sub (hZint t le_rfl) (hZint r hrt), hmean, sub_self]
  simp_rw [hpoint] at he
  have hdiff : Integrable (fun ω => H (X ω t) - H (X ω r)) μ := (hHt t).sub (hHt r)
  have htime : Integrable (fun ω => ∫ s in (r : ℝ)..(t : ℝ), f ω s) μ := by
    simp_rw [intervalIntegral.integral_of_le (show (r : ℝ) ≤ t from hrt)]
    exact hInt.integral_prod_left
  rw [integral_sub hdiff htime, integral_sub (hHt t) (hHt r), hShift, sub_sub] at he
  exact sub_eq_zero.mp he

end LaguerrePolyaEvolutions
