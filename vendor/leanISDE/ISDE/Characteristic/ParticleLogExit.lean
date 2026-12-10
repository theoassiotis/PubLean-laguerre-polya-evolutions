import ISDE.Characteristic.ParticleLogEquation
import ISDE.Finite.ContinuousClosedExitMartingale
import LaguerreEvolution.Internal.JacobiClosedGapExit

/-! The lower-particle exit estimate in the induction in §4.1. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : strictPositiveFiniteChamber N}

/-- The joint sensor for the lower threshold, upper threshold, and an
additional gap constraint. -/
def particleLogExitSensor (X : ℝ≥0 → Ω → Fin N → ℝ) (i : Fin N) (l u : ℝ)
    (G : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  min (X t w i - l) (min (u - X t w i) (G t w))

/-- The finite estimate underlying (116) and the inductive lower exit.
The event is attainment of the lower threshold at the joint capped exit. -/
theorem StrictParticleSolution.particleLogExit_lower_bound
    (S : StrictParticleSolution D η x) (i : Fin N)
    {l u δ : ℝ} (hl : 0 < l) (hlx : l ≤ x.val i) (hxu : x.val i ≤ u) (hδ : 0 < δ)
    (G : ℝ≥0 → Ω → ℝ) (hGa : StronglyAdapted D.filtration G)
    (hGc : ∀ᵐ w ∂P, Continuous (fun t => G t w))
    (hG0 : ∀ᵐ w ∂P, 0 ≤ G 0 w)
    (hG : ∀ᵐ w ∂P, ∀ t, 0 ≤ G t w → ∀ j < i, δ ≤ 1 - S.X t w i / S.X t w j)
    (T : ℝ≥0) :
    let τ := boundedClosedExitTime (particleLogExitSensor S.X i l u G) T
    (Real.log u - Real.log l) * P.real {w | S.X (τ w) w i = l} ≤
      Real.log u - Real.log (x.val i) + (|(1 + η) / 2| + (i.val : ℝ) / δ) * (T : ℝ) := by
  let q := particleLogExitSensor S.X i l u G
  let τ := boundedClosedExitTime q T
  let B := D.B i
  let V (w : Ω) := S.X (τ w) w i
  let Y (w : Ω) := Real.log (V w)
  let C : ℝ := |(1 + η) / 2| + (i.val : ℝ) / δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hqa : StronglyAdapted D.filtration q := by
    intro t
    have hX := (continuous_apply i).comp_stronglyMeasurable (S.adapted t)
    let : MeasurableSpace Ω := D.filtration t
    exact ((hX.measurable.sub measurable_const).min
      ((measurable_const.sub hX.measurable).min (hGa t).measurable)).stronglyMeasurable
  have hqc : ∀ᵐ w ∂P, Continuous (fun t => q t w) := by
    filter_upwards [S.continuous, hGc] with w hX hG
    have hc := (continuous_apply i).comp hX
    exact (hc.sub continuous_const).min ((continuous_const.sub hc).min hG)
  have hq0 : ∀ᵐ w ∂P, 0 ≤ q 0 w := by
    filter_upwards [S.initial, hG0] with w hi hg
    change S.X 0 w = x.val at hi
    simp only [q, particleLogExitSensor, hi, le_min_iff, sub_nonneg]
    exact ⟨hlx, hxu, hg⟩
  have hτ (w : Ω) : τ w ≤ T := boundedClosedExitTime_le q T w
  have hstay : ∀ᵐ w ∂P, ∀ t ≤ τ w, l ≤ S.X t w i ∧ S.X t w i ≤ u ∧ 0 ≤ G t w := by
    filter_upwards [hqc, hq0] with w hc h0 t ht
    have h := boundedClosedExitTime_nonneg_through q T w hc h0 t ht
    simpa only [q, particleLogExitSensor, le_min_iff, sub_nonneg] using h
  let U (t : ℝ≥0) (w : Ω) := S.X t w i
  have hUa : StronglyAdapted D.filtration U := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (S.adapted t)
  have hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w) :=
    S.continuous.mono fun _ hc => (continuous_apply i).comp hc
  have hVm : AEMeasurable V P := by
    have hZa := stronglyAdapted_closedExitStopped D.filtration q hqa T U hUa T
    apply ((hZa.mono (D.filtration.le T)).measurable.aemeasurable).congr
    filter_upwards [ae_closedExitStopped_eq q T hqc U hUc] with w hw
    exact (hw T).trans (by rw [min_eq_right (hτ w)])
  have hYm : AEMeasurable Y P := Real.measurable_log.comp_aemeasurable hVm
  have hY : ∀ᵐ w ∂P, Real.log l ≤ Y w ∧ Y w ≤ Real.log u := by
    filter_upwards [hstay] with w hw
    obtain ⟨hlo, hup, _⟩ := hw (τ w) le_rfl
    exact ⟨Real.log_le_log hl hlo, Real.log_le_log (hl.trans_le hlo) hup⟩
  have hYi : Integrable Y P :=
    (integrable_const (max |Real.log l| |Real.log u|)).mono' hYm.aestronglyMeasurable (by
      filter_upwards [hY] with w hw
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs hw.1 hw.2)
  have hBm : Martingale B D.filtration P :=
    brownian_martingale_of_filtered_indep (D.brownian i).toIsPreBrownianReal D.filtration
      (D.adapted i) (D.independent i)
  obtain ⟨hBi, _, hBmean⟩ := continuous_martingale_closed_exit_mean D.filtration q hqa hqc B hBm
    (D.brownian i).cont T
  rw [(D.brownian i).toIsPreBrownianReal.integral_eval 0] at hBmean
  have hLow : ∀ᵐ w ∂P, Real.log (x.val i) - C * (T : ℝ) + B (τ w) w ≤ Y w := by
    filter_upwards [S.ae_log_equation i, S.continuous, S.strict, hstay, hG]
      with w hE hc hs hQ hG
    let b (r : ℝ) := unscaledParticleLogDrift η (S.X r.toNNReal w) i
    have hb : Continuous b := (continuousOn_unscaledParticleLogDrift η i).comp_continuous
      (hc.comp continuous_real_toNNReal) (fun r => hs r.toNNReal)
    have hEq := hE (τ w)
    change Real.log (S.X (τ w) w i) - Real.log (x.val i) =
      B (τ w) w + ∫ r in Ioc (0 : ℝ) (τ w : ℝ), b r at hEq
    have hInt : -C * (T : ℝ) ≤ ∫ r in Ioc (0 : ℝ) (τ w : ℝ), b r := by
      rw [← intervalIntegral.integral_of_le (τ w).coe_nonneg]
      calc
        _ ≤ -C * (τ w : ℝ) :=
          mul_le_mul_of_nonpos_left (by exact_mod_cast hτ w) (neg_nonpos.mpr hC)
        _ = ∫ _r in (0:ℝ)..(τ w:ℝ), -C := by simp [mul_comm]
        _ ≤ ∫ r in (0:ℝ)..(τ w:ℝ), b r := by
          apply intervalIntegral.integral_mono_on (τ w).coe_nonneg intervalIntegrable_const
            (hb.intervalIntegrable _ _)
          intro r hr
          have hrt : r.toNNReal ≤ τ w := Real.toNNReal_le_iff_le_coe.mpr hr.2
          have hδ' := hG r.toNNReal (hQ r.toNNReal hrt).2.2
          have hlow := unscaledParticleLogDrift_lower_of_relative_gap η (hs r.toNNReal) i hδ hδ'
          dsimp only [C, b]
          linarith only [hlow]
    change _ ≤ Real.log (S.X (τ w) w i)
    linarith only [hEq, hInt]
  have hMeanLo : Real.log (x.val i) - C * (T : ℝ) ≤ ∫ w, Y w ∂P := by
    have he := integral_mono_ae ((integrable_const _).add hBi) hYi hLow
    simp only [Pi.add_apply] at he
    rw [integral_add (integrable_const _) hBi, integral_const, probReal_univ, one_smul,
      hBmean, add_zero] at he
    exact he
  let A : Set Ω := {w | V w = l}
  have hA : NullMeasurableSet A P := hVm.nullMeasurable isClosed_singleton.measurableSet
  let I := A.indicator (fun _ => Real.log u - Real.log l)
  have hIi : Integrable I P := ((integrable_const _).integrableOn).integrable_indicator₀ hA
  have hHi : Integrable (fun w => Real.log u - I w) P := (integrable_const _).sub hIi
  have hHigh : ∀ᵐ w ∂P, Y w ≤ Real.log u - I w := by
    filter_upwards [hY] with w hw
    by_cases ha : w ∈ A
    · have ha' : V w = l := ha
      rw [show Y w = Real.log l by simp only [Y, ha'], show I w = _ from indicator_of_mem ha _]
      linarith
    · rw [show I w = 0 from indicator_of_notMem ha _, sub_zero]
      exact hw.2
  have hIint : (∫ w, I w ∂P) = (Real.log u - Real.log l) * P.real A := by
    rw [show I = A.indicator (fun _ => Real.log u - Real.log l) from rfl, integral_indicator₀ hA,
      integral_const]
    simp [measureReal_def, smul_eq_mul, mul_comm]
  have hMeanHi := integral_mono_ae hYi hHi hHigh
  rw [integral_sub (integrable_const _) hIi, integral_const, probReal_univ, one_smul, hIint] at hMeanHi
  change (Real.log u - Real.log l) * P.real A ≤ Real.log u - Real.log (x.val i) + C * (T : ℝ)
  linarith [hMeanLo, hMeanHi]

end ISDE.Finite
