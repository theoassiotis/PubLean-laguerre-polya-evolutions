module

public import InterlacingDiffusions.Stochastic.ReflectedApproximation
import Mathlib.Tactic

/-! Same-wall comparison for actual reflected outputs with arbitrary bounded
drift and noise drivers. The drift driver need not be the output coefficient. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual absolute drift variation from a square-mean driver budget.
Clipping is used only to consume the checked bounded-coefficient theorem;
it agrees with the supplied drivers on their common event. -/
theorem bounded_driver_drift_variation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (A B : ℝ≥0 → Ω → ℝ) (C : ℝ≥0)
    (hAa : StronglyAdapted ℱ A) (hBa : StronglyAdapted ℱ B)
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hBc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hcap : ∀ᵐ ω ∂P, ∀ t, ‖A t ω‖ ≤ (C : ℝ) ∧ ‖B t ω‖ ≤ (C : ℝ))
    (T : ℝ≥0) (R : ℝ) (hR : ∀ s ≤ T, (∫ ω, (A s ω - B s ω)^2 ∂P) ≤ R) :
    ∃ V : Ω → ℝ, MemLp V 2 P ∧ (∫ ω, V ω^2 ∂P) ≤ R * (T : ℝ)^2 ∧
      ∀ᵐ ω ∂P, 0 ≤ V ω ∧ ∀ t ≤ T,
        ‖∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω - B r.toNNReal ω‖ ≤ V ω := by
  let f : ℝ → ℝ := fun z => max (-(C : ℝ)) (min (C : ℝ) z)
  have hf : LipschitzWith 1 f := (LipschitzWith.id.const_min (C : ℝ)).const_max (-(C : ℝ))
  have hfb (z : ℝ) : ‖f z‖ ≤ (C : ℝ) := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [C.coe_nonneg]) (min_le_left _ _)⟩
  have hfEq : ∀ᵐ ω ∂P, ∀ t, f (A t ω) = A t ω ∧ f (B t ω) = B t ω := by
    filter_upwards [hcap] with ω hc t
    have hA := abs_le.mp (show |A t ω| ≤ (C : ℝ) from (hc t).1)
    have hB := abs_le.mp (show |B t ω| ≤ (C : ℝ) from (hc t).2)
    exact ⟨by simp [f, min_eq_right hA.2, max_eq_right hA.1],
      by simp [f, min_eq_right hB.2, max_eq_right hB.1]⟩
  have hA2 (t : ℝ≥0) : MemLp (A t) 2 P := by
    apply (memLp_const (C : ℝ)).of_le (((hAa t).mono (ℱ.le t)).aestronglyMeasurable)
    filter_upwards [hcap] with ω hc
    simpa only [Real.norm_of_nonneg C.coe_nonneg] using (hc t).1
  have hB2 (t : ℝ≥0) : MemLp (B t) 2 P := by
    apply (memLp_const (C : ℝ)).of_le (((hBa t).mono (ℱ.le t)).aestronglyMeasurable)
    filter_upwards [hcap] with ω hc
    simpa only [Real.norm_of_nonneg C.coe_nonneg] using (hc t).2
  let V := adaptedTimePrimitive (fun t ω => ‖f (A t ω) - f (B t ω)‖) T
  obtain ⟨hV2, hVe, hVp⟩ := bounded_lipschitz_drift_variation ℱ f 1 C hf hfb
    A B hAa hBa hAc hBc hA2 hB2 R T hR
  refine ⟨V, hV2, by simpa only [NNReal.coe_one, one_pow, one_mul] using hVe, ?_⟩
  filter_upwards [hVp, hfEq] with ω hv he
  have hVpos : 0 ≤ V ω := by
    have h := hv 0 (show (0 : ℝ≥0) ≤ T from zero_le)
    simpa [V] using h
  refine ⟨hVpos, ?_⟩
  intro t ht
  have h := hv t ht
  convert h using 1
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  rw [(he r.toNNReal).1, (he r.toNNReal).2]

/-- Uniform L2 envelope from actual drift and mixed-noise driver budgets. -/
theorem reflected_driver_uniform_l2_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (A A' : ℝ≥0 → Ω → ℝ) (C : ℝ≥0)
    (hAa : StronglyAdapted ℱ A) (hA'a : StronglyAdapted ℱ A')
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hA'c : ∀ᵐ ω ∂P, Continuous (fun t => A' t ω))
    (hcap : ∀ᵐ ω ∂P, ∀ t, ‖A t ω‖ ≤ (C : ℝ) ∧ ‖A' t ω‖ ≤ (C : ℝ))
    (D E : Ω → Reflection.GlobalData) (T : ℝ≥0) (Rd : ℝ)
    (hRd : ∀ t ≤ T, (∫ ω, (A t ω - A' t ω)^2 ∂P) ≤ Rd)
    (ξ : Ω → ℝ) (I J N M : ℝ≥0 → Ω → ℝ)
    (hwall : ∀ ω, (D ω).lower = (E ω).lower ∧ (D ω).upper = (E ω).upper)
    (hD : ∀ᵐ ω ∂P, ∀ t ≤ T, (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω) + I t ω)
    (hE : ∀ᵐ ω ∂P, ∀ t ≤ T, (E ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A' r.toNNReal ω) + J t ω)
    (hI : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand N T ∧
      I T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hJ : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand M T ∧
      J T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hIm : Martingale I ℱ P) (hJm : Martingale J ℱ P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hI2 : ∀ t, MemLp (I t) 2 P) (hJ2 : ∀ t, MemLp (J t) 2 P) :
    ∃ U : Ω → ℝ, MemLp U 2 P ∧
      (∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ t ≤ T,
        ‖additiveReflectedPath D t ω - additiveReflectedPath E t ω‖ ≤ U ω) ∧
      (∫ ω, U ω^2 ∂P) ≤ 8 * (T : ℝ)^2 * Rd +
        32 * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (N r.toNNReal ω - M r.toNNReal ω)^2 ∂P) := by
  obtain ⟨V, hV2, hVe, hVp⟩ := bounded_driver_drift_variation ℱ A A' C
    hAa hA'a hAc hA'c hcap T Rd hRd
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω - J t ω) :=
    hIc.and hJc |>.mono fun _ h => h.1.sub h.2
  obtain ⟨W, _, hW2, hWpos, hWbound, hWe⟩ :=
    InterlacingDiffusions.exists_L2_maximal_dominator ℱ (fun t ω => I t ω - J t ω)
      (hIm.sub hJm) (fun t => (hI2 t).sub (hJ2 t)) hMc T
  obtain ⟨H, hH, hHI⟩ := hI
  obtain ⟨G, hG, hGJ⟩ := hJ
  have henergy := ito_terminal_difference_energy_time hB ℱ hBa hind N M T H G hH hG
    (I T) (J T) hHI hGJ
  let U := fun ω => 2 * (V ω + W ω)
  have hU2 : MemLp U 2 P := (hV2.add hW2).const_mul 2
  refine ⟨U, hU2, ?_, ?_⟩
  · filter_upwards [hVp, hD, hE, hAc, hA'c, hWbound] with ω hv hd he hy hz hw
    have hVpos : 0 ≤ V ω := hv.1
    refine ⟨mul_nonneg (by norm_num) (add_nonneg hVpos (hWpos ω)), ?_⟩
    intro t ht
    have hin (s : ℝ≥0) (hs : s ≤ t) :
        |(D ω).input s - (E ω).input s| ≤ V ω + W ω := by
      have hiY : IntegrableOn (fun r : ℝ => A r.toNNReal ω)
          (Ioc (0 : ℝ) (s : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mp
          ((hy.comp continuous_real_toNNReal).intervalIntegrable 0 s)
      have hiZ : IntegrableOn (fun r : ℝ => A' r.toNNReal ω)
          (Ioc (0 : ℝ) (s : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mp
          ((hz.comp continuous_real_toNNReal).intervalIntegrable 0 s)
      have hid : (D ω).input s - (E ω).input s =
          (∫ r in Ioc (0 : ℝ) (s : ℝ), A r.toNNReal ω -
            A' r.toNNReal ω) + (I s ω - J s ω) := by
        rw [hd s (hs.trans ht), he s (hs.trans ht), integral_sub hiY hiZ]
        ring
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add (by
        simpa only [Real.norm_eq_abs] using hv.2 s (hs.trans ht)) (by
        simpa only [Real.norm_eq_abs] using hw s (hs.trans ht)))
    have hp := (Reflection.globalSolution (D ω)).path_data_stability
      (Reflection.globalSolution (E ω)) (add_nonneg hVpos (hWpos ω)) (le_refl (0 : ℝ))
      (le_refl (0 : ℝ)) t hin (fun s _ => by rw [(hwall ω).1]; simp)
      (fun s _ => by rw [(hwall ω).2]; simp)
    simpa [U, Real.norm_eq_abs, additiveReflectedPath, Reflection.globalMap] using hp
  · have hi : Integrable (fun ω => 8 * V ω^2 + 8 * W ω^2) P :=
      (hV2.integrable_sq.const_mul 8).add (hW2.integrable_sq.const_mul 8)
    calc
      _ ≤ ∫ ω, 8 * V ω^2 + 8 * W ω^2 ∂P := by
        apply integral_mono hU2.integrable_sq hi
        intro ω
        dsimp only [U]
        nlinarith only [sq_nonneg (V ω - W ω)]
      _ = 8 * (∫ ω, V ω^2 ∂P) + 8 * (∫ ω, W ω^2 ∂P) := by
        rw [integral_add (hV2.integrable_sq.const_mul 8) (hW2.integrable_sq.const_mul 8),
          integral_const_mul, integral_const_mul]
      _ ≤ 8 * (Rd * (T : ℝ)^2) +
          8 * (4 * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (N r.toNNReal ω - M r.toNNReal ω)^2 ∂P)) := by
        rw [henergy] at hWe
        linarith only [hVe, hWe]
      _ = _ := by ring

end InterlacingDiffusions.Stochastic
