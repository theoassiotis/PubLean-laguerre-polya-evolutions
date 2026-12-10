import GLNSpde.Entire.HuaPickrellMovingContourClocksMartingale
import ISDE.Finite.ContinuousClosedExitMartingale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! A bounded coefficient observed at a chart's start can multiply its
martingale increment. This gives the cross terms when gluing a compensated
product across a change of chart. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde
open Draft

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ}

private theorem stronglyMeasurable_indicator_start {σ : Ω → WithTop Time}
    (hσ : IsStoppingTime F σ) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[hσ.measurableSpace] ξ)
    (t : Time) : StronglyMeasurable[F t] ({p | σ p ≤ t}.indicator ξ) := by
  let S := {p | σ p ≤ t}
  have hS : MeasurableSet[hσ.measurableSpace] S := hσ.measurableSet_le' t
  apply StronglyMeasurable.stronglyMeasurable_of_measurableSpace_le_on hS _ (hξ.indicator hS)
    (fun _ hp => indicator_of_notMem hp _)
  intro A hA
  rw [IsStoppingTime.measurableSet] at hA
  have he : (S ∩ A) ∩ {p | σ p ≤ t} = S ∩ A := by
    ext p
    simp only [S, mem_inter_iff]
    tauto
  exact he ▸ hA.2 t

/-- A bounded coefficient read at a stopping time preserves the
martingale property of the increment after that time. -/
theorem martingale_mul_huaPickrellStoppedIncrement
    {M : Process Ω ℝ} (hM : Martingale M F P) (hMc : ∀ p, Continuous (fun t => M t p))
    {σ τ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ) (hle : σ ≤ τ)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[hσ.measurableSpace] ξ) {C : ℝ}
    (hBound : ∀ᵐ p ∂P, ‖ξ p‖ ≤ C) :
    Martingale (fun t p => ξ p * (stoppedProcess M τ t p - stoppedProcess M σ t p)) F P := by
  classical
  let D : Process Ω ℝ := stoppedProcess M τ - stoppedProcess M σ
  have hD : Martingale D F P := by
    have h := martingale_huaPickrellSelectedStoppedIncrement hM hMc hσ hτ hle
      (A := univ) MeasurableSet.univ
    convert h using 1
    funext t p
    simp only [D, indicator_univ, Pi.sub_apply]
  have hξm := (hξ.mono hσ.measurableSpace_le).aestronglyMeasurable (μ := P)
  apply ISDE.Finite.martingale_of_setIntegral_eq F (fun t p => ξ p * D t p)
  · intro t
    have hm := (stronglyMeasurable_indicator_start hσ hξ t).mul (hD.stronglyAdapted t)
    convert hm using 1
    funext p
    change ξ p * D t p = ({q | σ q ≤ (t : WithTop Time)} : Set Ω).indicator ξ p * D t p
    by_cases hp : σ p ≤ (t : WithTop Time)
    · rw [indicator_of_mem (show p ∈ {p | σ p ≤ (t : WithTop Time)} from hp)]
    · rw [indicator_of_notMem (show p ∉ {p | σ p ≤ (t : WithTop Time)} from hp)]
      simp only [D, Pi.sub_apply, stoppedProcess, min_eq_left (le_of_not_ge hp),
        min_eq_left ((le_of_not_ge hp).trans (hle p)), sub_self, mul_zero]
  · intro t
    exact (hD.integrable t).bdd_mul hξm hBound
  · intro s t hst A hA
    have hAm : MeasurableSet A := F.le s A hA
    let g := A.indicator (D t - D s)
    have hgi : Integrable g P := ((hD.integrable t).sub (hD.integrable s)).indicator hAm
    have hξgi : Integrable (ξ * g) P := hgi.bdd_mul hξm hBound
    have hCE : P[g | hσ.measurableSpace] =ᵐ[P] 0 := by
      apply Filter.EventuallyEq.symm
      apply ae_eq_condExp_of_forall_setIntegral_eq hσ.measurableSpace_le hgi
      · exact fun _ _ _ => (integrable_zero _ _ _).integrableOn
      · intro B hB _
        have hBM : MeasurableSet B := hσ.measurableSpace_le B hB
        have hTest := (martingale_huaPickrellSelectedStoppedIncrement hM hMc hσ hτ hle hB).setIntegral_eq hst hA
        change (∫ p in A, B.indicator (D s) p ∂P) = ∫ p in A, B.indicator (D t) p ∂P at hTest
        rw [setIntegral_indicator hBM, setIntegral_indicator hBM] at hTest
        rw [Pi.zero_def, integral_zero, show g = A.indicator (D t - D s) from rfl,
          setIntegral_indicator hAm, inter_comm B A]
        change 0 = ∫ p in A ∩ B, D t p - D s p ∂P
        rw [integral_sub (hD.integrable t).integrableOn (hD.integrable s).integrableOn, ← hTest, sub_self]
      · exact stronglyMeasurable_zero.aestronglyMeasurable
    have hPull := condExp_mul_of_stronglyMeasurable_left hξ hξgi hgi
    have hZero : ∫ p, ξ p * g p ∂P = 0 := by
      change ∫ p, (ξ * g) p ∂P = 0
      rw [← integral_condExp hσ.measurableSpace_le (f := ξ * g)]
      calc
        _ = ∫ p, (0 : ℝ) ∂P := integral_congr_ae (hPull.trans (by
          filter_upwards [hCE] with p hp
          simp only [Pi.mul_apply, hp, Pi.zero_apply, mul_zero]))
        _ = 0 := integral_zero _ _
    have he : (fun p => ξ p * g p) = A.indicator (fun p => ξ p * D t p - ξ p * D s p) := by
      funext p
      by_cases hp : p ∈ A
      · simp only [g, indicator_of_mem hp, Pi.sub_apply, mul_sub]
      · simp only [g, indicator_of_notMem hp, mul_zero]
    rw [he, integral_indicator hAm,
      integral_sub ((hD.integrable t).bdd_mul hξm hBound).integrableOn
        ((hD.integrable s).bdd_mul hξm hBound).integrableOn] at hZero
    exact sub_eq_zero.mp hZero

/-- Transport a centered compensated product to the residuals already
accumulated at the chart's start. Both initial residuals are observed
at that stopping time. -/
theorem exists_martingale_huaPickrellCompensatedWindowIncrement
    {U V W Q : Process Ω ℝ}
    (hU : Martingale U F P) (hV : Martingale V F P) (hW : Martingale W F P)
    (hUc : ∀ p, Continuous (fun t => U t p)) (hVc : ∀ p, Continuous (fun t => V t p))
    (hWc : ∀ p, Continuous (fun t => W t p))
    {a : Ω → Time} (ha : IsStoppingTime F (fun p => (a p : WithTop Time)))
    {ξ ζ : Ω → ℝ}
    (hξ : StronglyMeasurable[ha.measurableSpace] ξ) (hζ : StronglyMeasurable[ha.measurableSpace] ζ)
    {C D : ℝ} (hξb : ∀ᵐ p ∂P, ‖ξ p‖ ≤ C) (hζb : ∀ᵐ p ∂P, ‖ζ p‖ ≤ D)
    (hZero : ∀ᵐ p ∂P, ∀ t ≤ a p, U t p = 0 ∧ V t p = 0)
    (hEq : ∀ᵐ p ∂P, ∀ t, W t p = U t p * V t p - Q t p) :
    ∃ K : Process Ω ℝ, Martingale K F P ∧ (∀ p, Continuous (fun t => K t p)) ∧
      ∀ᵐ p ∂P, ∀ t, K t p = (ξ p + U t p) * (ζ p + V t p) - ξ p * ζ p - Q t p := by
  let a' (p : Ω) : WithTop Time := a p
  let K (t : Time) (p : Ω) : ℝ :=
    W t p + ξ p * (V t p - V (min t (a p)) p) + ζ p * (U t p - U (min t (a p)) p)
  have hTop : IsStoppingTime F (fun _ : Ω => (⊤ : WithTop Time)) := by
    intro t
    simp
  have hLe : a' ≤ fun _ => (⊤ : WithTop Time) := fun _ => le_top
  have hStopTop (X : Process Ω ℝ) : stoppedProcess X (fun _ => (⊤ : WithTop Time)) = X := by
    funext t p
    simp only [stoppedProcess, min_eq_left (le_top : (t : WithTop Time) ≤ ⊤),
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hStopA (X : Process Ω ℝ) : stoppedProcess X a' = fun t p => X (min t (a p)) p := by
    funext t p
    simp only [a', stoppedProcess, ← WithTop.coe_min,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hξV := martingale_mul_huaPickrellStoppedIncrement hV hVc ha hTop hLe hξ hξb
  have hζU := martingale_mul_huaPickrellStoppedIncrement hU hUc ha hTop hLe hζ hζb
  rw [hStopTop, hStopA] at hξV hζU
  refine ⟨K, (hW.add hξV).add hζU, fun p => ?_, ?_⟩
  · have hc : Continuous (fun t : Time => min t (a p)) := continuous_id.min continuous_const
    exact ((hWc p).add (((hVc p).sub ((hVc p).comp hc)).const_mul _)).add
      (((hUc p).sub ((hUc p).comp hc)).const_mul _)
  · filter_upwards [hZero, hEq] with p hp he t
    have hZ := hp (min t (a p)) (min_le_right _ _)
    simp only [K, he t, hZ.1, hZ.2, sub_zero]
    ring

end GLNSpde
