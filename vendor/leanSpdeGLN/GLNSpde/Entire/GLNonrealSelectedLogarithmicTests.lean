import GLNSpde.Entire.GLFiniteLogarithmicMartingales
import GLNSpde.Entire.GLPositiveFixedContourMartingale
import GLNSpde.Stochastic.ComplexStoppedWindowProduct

/-! The nonreal stopped tests on a bounded GL contour window selected at
its lower stopping time. Bounds concern the increments on that window. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde
open Draft

local notation "glμ[" θ "," v "]" =>
  (positiveCanonicalPathLaw (glBoundaryPathFamily θ v) : Measure (Path LPPlus))

private def glLogBracketPrimitive (z w : ℂ) (t : Time) (p : Path LPPlus) : ℂ :=
  timeIntegral (fun r => glLogCovariationDensity (p r).val z w) t

private theorem timeIntegral_sub_of_continuous {f : Time → ℂ} (hf : Continuous f)
    (a b : Time) :
    timeIntegral f b - timeIntegral f a = ∫ r in (a : ℝ)..(b : ℝ), f r.toNNReal := by
  have hc : Continuous (fun r : ℝ => f r.toNNReal) := hf.comp continuous_real_toNNReal
  unfold timeIntegral
  rw [sub_eq_iff_eq_add, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a b)).symm

private theorem glLogResidual_sub_eq_closedInterval (θ : ℝ) (z : ℂ)
    (hz : z.im ≠ 0) (p : Path LPPlus) (a b : Time) :
    glLogResidual θ z b p - glLogResidual θ z a p =
      logDeriv (p b).val.val z - logDeriv (p a).val.val z -
        ∫ r in (a : ℝ)..(b : ℝ), deriv (glLogarithmicDrift θ (p r.toNNReal).val) z := by
  have hρ : Continuous (fun r => deriv (glLogarithmicDrift θ (p r).val) z) :=
    (continuous_glLogarithmicDriftDerivative θ z hz).comp p.continuous
  rw [← timeIntegral_sub_of_continuous hρ a b]
  simp only [glLogResidual, entireLogDerivative, logDeriv_apply]
  ring

/-- A nonreal fixed-contour residual is the stopped increment of the
actual logarithmic residual with its original initial term canceled. -/
theorem glFixedContourLogResidual_eq_selected_increments (θ : ℝ) (z : ℂ) (hz : z.im ≠ 0)
    (a β : Path LPPlus → Time) (hab : ∀ p, a p ≤ β p) (E : Set (Path LPPlus)) (t : Time)
    (p : Path LPPlus) :
    glFixedContourLogResidual θ id a (fun t p => max (a p) (min t (β p))) E t p z =
      E.indicator (fun p => glLogResidual θ z (min t (β p)) p -
        glLogResidual θ z (min t (a p)) p) p := by
  by_cases hp : p ∈ E
  · by_cases ht : a p ≤ t
    · rw [indicator_of_mem hp, min_eq_right ht]
      simp only [glFixedContourLogResidual, indicator_of_mem hp, id_eq,
        max_eq_right (le_min ht (hab p))]
      exact (glLogResidual_sub_eq_closedInterval θ z hz p (a p) (min t (β p))).symm
    · have ht' := le_of_lt (lt_of_not_ge ht)
      have htβ := ht'.trans (hab p)
      simp only [glFixedContourLogResidual, indicator_of_mem hp, id_eq,
        min_eq_left ht', min_eq_left htβ, max_eq_left ht', sub_self,
        intervalIntegral.integral_same]
  · simp [glFixedContourLogResidual, hp]

private theorem glFixedContourLogCompensator_eq_selected_increments
    (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (a β : Path LPPlus → Time) (hab : ∀ p, a p ≤ β p) (E : Set (Path LPPlus))
    (t : Time) (p : Path LPPlus) :
    glFixedContourLogCompensator id a (fun t p => max (a p) (min t (β p))) E t p z w =
      E.indicator (fun p => glLogBracketPrimitive z w (min t (β p)) p -
        glLogBracketPrimitive z w (min t (a p)) p) p := by
  by_cases hp : p ∈ E
  · by_cases ht : a p ≤ t
    · rw [indicator_of_mem hp, min_eq_right ht]
      simp only [glFixedContourLogCompensator, indicator_of_mem hp, id_eq,
        max_eq_right (le_min ht (hab p)), glLogBracketPrimitive]
      have hq : Continuous (fun r => glLogCovariationDensity (p r).val z w) :=
        (continuous_glLogarithmicBracketDensity z w hz hw).comp p.continuous
      exact (timeIntegral_sub_of_continuous hq (a p) (min t (β p))).symm
    · have ht' := le_of_lt (lt_of_not_ge ht)
      have htβ := ht'.trans (hab p)
      simp only [glFixedContourLogCompensator, indicator_of_mem hp, id_eq,
        min_eq_left ht', min_eq_left htβ, max_eq_left ht', sub_self, intervalIntegral.integral_same]
  · simp [glFixedContourLogCompensator, hp]

private theorem stronglyAdapted_glLogResidual_of_nonreal (θ : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    StronglyAdapted pathFiltration (glLogResidual θ z) :=
  fun t => (measurable_glLogResidual θ z hz t).stronglyMeasurable

private theorem continuous_glLogResidual_path_of_nonreal (θ : ℝ) (z : ℂ) (hz : z.im ≠ 0)
    (p : Path LPPlus) : Continuous (fun t => glLogResidual θ z t p) := by
  let J (t : Time) : Path LPPlus × Time := (p, t)
  have hJ : Continuous J := continuous_const.prodMk continuous_id
  change Continuous ((fun q : Path LPPlus × Time => glLogResidual θ z q.2 q.1) ∘ J)
  exact (continuous_glLogResidual_joint θ z hz).comp hJ

/-- A single selected nonreal residual requires only its own
uniform bound on the selected window. -/
theorem glNonrealSelectedLogResidual_martingale (θ : ℝ) (v : UpsilonPlus)
    (z : ℂ) (hz : z.im ≠ 0)
    (T : Time) (a β : Path LPPlus → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (hab : ∀ p, a p ≤ β p) (hbT : ∀ p, β p ≤ T)
    (E : Set (Path LPPlus)) (hE : MeasurableSet[ha.measurableSpace] E)
    (A : ℝ) (hA : 0 ≤ A) :
    let U (t : Time) (p : Path LPPlus) :=
      glFixedContourLogResidual θ id a (fun t p => max (a p) (min t (β p))) E t p z
    (∀ᵐ p ∂glμ[θ, v], ∀ t, ‖U t p‖ ≤ A) → Martingale U pathFiltration glμ[θ, v] := by
  intro U hBounds
  have he : U = fun t => E.indicator (fun p =>
      glLogResidual θ z (min t (β p)) p - glLogResidual θ z (min t (a p)) p) := by
    funext t p
    exact glFixedContourLogResidual_eq_selected_increments θ z hz a β hab E t p
  rw [he] at hBounds ⊢
  exact martingale_complexSelectedWindow_of_boundedLocal
    (stronglyAdapted_glLogResidual_of_nonreal θ z hz) (continuous_glLogResidual_path_of_nonreal θ z hz)
    (glLogResidual_zero θ z) ((proposition219_proved θ v).1 z hz)
    T a β ha hβ hab hbT E hE A hA hBounds

set_option maxHeartbeats 900000 in
/-- On the actual GL path law the centered nonreal logarithmic increments
and their bilinear compensated product are martingales on a selected
bounded window. The three deterministic bounds concern only the masked
increments. -/
theorem glNonrealSelectedLogarithmicTests_martingale (θ : ℝ) (v : UpsilonPlus)
    (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (T : Time) (a β : Path LPPlus → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (hab : ∀ p, a p ≤ β p) (hbT : ∀ p, β p ≤ T)
    (E : Set (Path LPPlus)) (hE : MeasurableSet[ha.measurableSpace] E)
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    let b (t : Time) (p : Path LPPlus) := max (a p) (min t (β p))
    let U (t : Time) (p : Path LPPlus) := glFixedContourLogResidual θ id a b E t p z
    let V (t : Time) (p : Path LPPlus) := glFixedContourLogResidual θ id a b E t p w
    let K (t : Time) (p : Path LPPlus) := glFixedContourLogCompensator id a b E t p z w
    (∀ᵐ p ∂glμ[θ, v], ∀ t, ‖U t p‖ ≤ A ∧ ‖V t p‖ ≤ B ∧ ‖K t p‖ ≤ C) →
    Martingale U pathFiltration glμ[θ, v] ∧
    Martingale V pathFiltration glμ[θ, v] ∧
    Martingale (fun t p => U t p * V t p - K t p) pathFiltration glμ[θ, v] := by
  intro b U V K hBounds
  have hQc (p : Path LPPlus) : Continuous (fun t => glLogBracketPrimitive z w t p) := by
    let J (t : Time) : Path LPPlus × Time := (p, t)
    have hJ : Continuous J := continuous_const.prodMk continuous_id
    change Continuous ((fun q : Path LPPlus × Time => glLogBracketPrimitive z w q.2 q.1) ∘ J)
    exact (continuous_path_timeIntegral (continuous_glLogarithmicBracketDensity z w hz hw)).comp hJ
  have hQa : StronglyAdapted pathFiltration (glLogBracketPrimitive z w) := fun t =>
    (pathFiltration_measurable_timeIntegral (continuous_glLogarithmicBracketDensity z w hz hw) t).stronglyMeasurable
  have hW : isComplexLocalMartingale glμ[θ, v] pathFiltration
      (fun t p => glLogResidual θ z t p * glLogResidual θ w t p - glLogBracketPrimitive z w t p) :=
    (proposition219_proved θ v).2 z w hz hw
  have h0 (p : Path LPPlus) :
      glLogResidual θ z 0 p = 0 ∧ glLogResidual θ w 0 p = 0 ∧ glLogBracketPrimitive z w 0 p = 0 := by
    simp [glLogBracketPrimitive, timeIntegral]
  have heU : U = fun t => E.indicator (fun p =>
      glLogResidual θ z (min t (β p)) p - glLogResidual θ z (min t (a p)) p) := by
    funext t p
    exact glFixedContourLogResidual_eq_selected_increments θ z hz a β hab E t p
  have heV : V = fun t => E.indicator (fun p =>
      glLogResidual θ w (min t (β p)) p - glLogResidual θ w (min t (a p)) p) := by
    funext t p
    exact glFixedContourLogResidual_eq_selected_increments θ w hw a β hab E t p
  have heK : K = fun t => E.indicator (fun p =>
      glLogBracketPrimitive z w (min t (β p)) p - glLogBracketPrimitive z w (min t (a p)) p) := by
    funext t p
    exact glFixedContourLogCompensator_eq_selected_increments z w hz hw a β hab E t p
  rw [heU, heV, heK] at hBounds ⊢
  exact martingale_complexSelectedWindow_pair_of_boundedLocal
    (stronglyAdapted_glLogResidual_of_nonreal θ z hz) (stronglyAdapted_glLogResidual_of_nonreal θ w hw)
    hQa (continuous_glLogResidual_path_of_nonreal θ z hz) (continuous_glLogResidual_path_of_nonreal θ w hw)
    hQc h0 ((proposition219_proved θ v).1 z hz)
    ((proposition219_proved θ v).1 w hw) hW T a β ha hβ hab hbT E hE A B C hA hB hC hBounds

end GLNSpde
