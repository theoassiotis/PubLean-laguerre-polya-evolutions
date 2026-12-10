import ISDE.Characteristic.FiniteDriverStoppedCovariation
import ISDE.Characteristic.ContinuousMartingaleMaximal

/-! A stopped maximal estimate for a finite sum of stochastic integrals
on the actual independent particle drivers. The coefficient bound is
coordinatewise, and the energy bound is on the sum of squares. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem diagonalCoordinateIto_stopped_maximal_probability_le
    (D : SourceBrownianBasis N Ω P) (K : Fin N → Time → Ω → ℝ)
    (hKa : ∀ k, StronglyAdapted D.filtration (K k))
    (hKc : ∀ k, ∀ᵐ w ∂P, Continuous (fun t => K k t w))
    (q : Time → Ω → ℝ) (hqa : StronglyAdapted D.filtration q)
    (hqc : ∀ᵐ w ∂P, Continuous (fun t => q t w)) (T : Time)
    (C : ℝ≥0) (E : ℝ) (hE : 0 ≤ E)
    (hBound : ∀ᵐ w ∂P, ∀ r ≤ boundedClosedExitTime q T w, ∀ k, ‖K k r w‖ ≤ (C : ℝ))
    (hEnergy : ∀ᵐ w ∂P, ∀ r ≤ boundedClosedExitTime q T w, (∑ i, K i r w ^ 2) ≤ E)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {w | ∃ t ≤ T, δ < ‖∑ i,
        diagonalCoordinateIto D K hKa hKc i (min t (boundedClosedExitTime q T w)) w‖} ≤
      (T : ℝ) * E / δ ^ 2 := by
  classical
  let τ := boundedClosedExitTime q T
  let J := diagonalCoordinateIto D K hKa hKc
  let M (t : Time) (w : Ω) := ∑ i, J i t w
  let Z (t : Time) (w : Ω) := M (min t (τ w)) w
  let Y := closedExitStopped q T M
  have hJ (i : Fin N) := continuousLocalIto_spec (D.brownian i) D.filtration
    (D.adapted i) (D.independent i) (K i) (hKa i) (hKc i)
  have hJa (i : Fin N) : StronglyAdapted D.filtration (J i) := (hJ i).1
  have hJc (i : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => J i t w) := (hJ i).2.1
  have hJ0 (i : Fin N) : J i 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      (K i) (hKa i) (hKc i)
  have hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w) := by
    filter_upwards [ae_all_iff.mpr hJc] with w hw
    exact continuous_finsetSum _ fun i _ => hw i
  have hMa : StronglyAdapted D.filtration M :=
    fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ => hJa i t
  have hYa : StronglyAdapted D.filtration Y := stronglyAdapted_closedExitStopped
    D.filtration q hqa T M hMa
  have hYZ : ∀ᵐ w ∂P, ∀ t, Y t w = Z t w := ae_closedExitStopped_eq q T hqc M hMc
  have hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w) := by
    filter_upwards [hYZ, hMc] with w hEq hc
    exact (hc.comp (continuous_id.min (continuous_const (y := τ w)))).congr
      (fun t => (hEq t).symm)
  let U (i : Fin N) (t : Time) (w : Ω) := J i (min t (τ w)) w
  let V (i j : Fin N) (t : Time) (w : Ω) :=
    U i t w * U j t w - diagonalCoordinateBracket K i j (min t (τ w)) w
  have hTests (i j : Fin N) :
      ((∀ t, Integrable (U i t) P) ∧ ∀ s t, s ≤ t →
        ∀ A : Set Ω, MeasurableSet[D.filtration s] A →
          (∫ w in A, U i t w ∂P) = ∫ w in A, U i s w ∂P) ∧
      ((∀ t, Integrable (V i j t) P) ∧ ∀ s t, s ≤ t →
        ∀ A : Set Ω, MeasurableSet[D.filtration s] A →
          (∫ w in A, V i j t w ∂P) = ∫ w in A, V i j s w ∂P) :=
    diagonalCoordinateIto_stopped_compensated_setIntegral_eq D K hKa hKc q hqa hqc T C hBound i j
  have hUi (i : Fin N) (t : Time) : Integrable (U i t) P := (hTests i i).1.1 t
  have hZi (t : Time) : Integrable (Z t) P := integrable_finsetSum _ (fun i _ => hUi i t)
  have hYm : Martingale Y D.filtration P := by
    apply martingale_of_setIntegral_eq _ _ hYa
      (fun t => (hZi t).congr (hYZ.mono fun _ h => (h t).symm))
    intro s t hst A hA
    rw [integral_congr_ae (ae_restrict_of_ae (hYZ.mono fun _ h => h t)),
      integral_congr_ae (ae_restrict_of_ae (hYZ.mono fun _ h => h s))]
    change (∫ w in A, ∑ i, U i t w ∂P) = ∫ w in A, ∑ i, U i s w ∂P
    rw [integral_finsetSum _ (fun i _ => (hUi i t).integrableOn),
      integral_finsetSum _ (fun i _ => (hUi i s).integrableOn)]
    exact Finset.sum_congr rfl (fun i _ => (hTests i i).1.2 s t hst A hA)
  have hVi (i j : Fin N) : Integrable (V i j T) P := (hTests i j).2.1 T
  have hVzero (i j : Fin N) : (∫ w, V i j T w ∂P) = 0 := by
    have h := (hTests i j).2.2 0 T bot_le univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    rw [h, ← integral_zero (α := Ω) (μ := P) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [hJ0 i, hJ0 j] with w hi hj
    change J i 0 w = 0 at hi
    change J j 0 w = 0 at hj
    simp [V, U, hi, hj, diagonalCoordinateBracket]
  let B (t : Time) (w : Ω) := ∑ i, K i t w ^ 2
  have hBa : StronglyAdapted D.filtration B :=
    fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ => (hKa i t).pow 2
  have hBc : ∀ᵐ w ∂P, Continuous (fun t => B t w) := by
    filter_upwards [ae_all_iff.mpr hKc] with w hw
    exact continuous_finsetSum _ fun i _ => (hw i).pow 2
  let A := adaptedTimePrimitive B
  have hAa := adaptedTimePrimitive_stronglyAdapted D.filtration B hBa
  obtain ⟨hAeq,hAc⟩ := adaptedTimePrimitive_spec P B hBc
  let W (w : Ω) := ∫ r in Ioc (0 : ℝ) (τ w : ℝ), B r.toNNReal w
  have hWEq : ∀ᵐ w ∂P, closedExitStopped q T A T w = W w := by
    filter_upwards [ae_closedExitStopped_eq q T hqc A hAc, hAeq] with w hs ha
    rw [hs T, min_eq_right (boundedClosedExitTime_le q T w)]
    exact ha _
  have hWmeas : AEStronglyMeasurable W P :=
    (((stronglyAdapted_closedExitStopped D.filtration q hqa T A hAa T).mono
      (D.filtration.le T)).aestronglyMeasurable).congr hWEq
  have hWbound : ∀ᵐ w ∂P, ‖W w‖ ≤ (T : ℝ) * E := by
    filter_upwards [hEnergy, hBc] with w hw hc
    have hn (r : ℝ) : 0 ≤ B r.toNNReal w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg (integral_nonneg hn)]
    have hInt := ((hc.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 (τ w : ℝ)).1
    calc
      W w ≤ ∫ _r in Ioc (0 : ℝ) (τ w : ℝ), E :=
        integral_mono_ae hInt (integrable_const E) ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun r hr => hw r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)))
      _ = (τ w : ℝ) * E := by simp
      _ ≤ (T : ℝ) * E :=
        mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (boundedClosedExitTime_le q T w)) hE
  have hWi : Integrable W P :=
    (integrable_const ((T : ℝ) * E)).mono' hWmeas hWbound
  have hWm : (∫ w, W w ∂P) ≤ (T : ℝ) * E := by
    calc
      _ ≤ ∫ _w : Ω, (T : ℝ) * E ∂P :=
        integral_mono_ae hWi (integrable_const _) (hWbound.mono fun w hw => (le_abs_self _).trans hw)
      _ = _ := by simp
  have hSquare : ∀ᵐ w ∂P, Y T w ^ 2 = (∑ i, ∑ j, V i j T w) + W w := by
    filter_upwards [hYZ, ae_all_iff.mpr hKc] with w hYw hKw
    have hstop : min T (τ w) = τ w := min_eq_right (boundedClosedExitTime_le q T w)
    have hBsum : (∑ i : Fin N, ∑ j : Fin N, diagonalCoordinateBracket K i j (τ w) w) = W w := by
      have hh (i j : Fin N) : diagonalCoordinateBracket K i j (τ w) w =
          if i = j then (∫ r in (0 : ℝ)..(τ w : ℝ), K i r.toNNReal w * K i r.toNNReal w) else 0 := by
        by_cases hij : i = j <;> simp [diagonalCoordinateBracket, hij]
      simp only [hh, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      change (∑ i : Fin N, ∫ r in (0 : ℝ)..(τ w : ℝ), K i r.toNNReal w * K i r.toNNReal w) = _
      have hi (i : Fin N) : IntervalIntegrable
          (fun r : ℝ => K i r.toNNReal w * K i r.toNNReal w) volume 0 (τ w : ℝ) :=
        (((hKw i).mul (hKw i)).comp continuous_real_toNNReal).intervalIntegrable _ _
      calc
        _ = ∫ r in (0 : ℝ)..(τ w : ℝ), ∑ i : Fin N, K i r.toNNReal w * K i r.toNNReal w :=
          (intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ => hi i)).symm
        _ = W w := by
          rw [intervalIntegral.integral_of_le (τ w).coe_nonneg]
          simp only [W, B, pow_two]
    rw [hYw T]
    change (∑ i : Fin N, U i T w) ^ 2 = _
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum, V, Finset.sum_sub_distrib, hstop]
    rw [hBsum, sub_add_cancel]
  have hVi' : Integrable (fun w => (∑ i, ∑ j, V i j T w) + W w) P :=
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hVi i j))).add hWi
  have hYsq : Integrable (fun w => Y T w ^ 2) P := hVi'.congr (hSquare.mono fun _ h => h.symm)
  have hYsecond : (∫ w, Y T w ^ 2 ∂P) ≤ (T : ℝ) * E := by
    rw [integral_congr_ae hSquare,
      integral_add (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hVi i j))) hWi,
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hVi i j))]
    simp_rw [integral_finsetSum Finset.univ (fun j _ => hVi _ j), hVzero, Finset.sum_const_zero, zero_add]
    exact hWm
  have hY2 := (memLp_two_iff_integrable_sq (hYm.integrable T).aestronglyMeasurable).mpr hYsq
  have hEq : {w | ∃ t ≤ T, δ < ‖Z t w‖} =ᵐ[P] {w | ∃ t ≤ T, δ < ‖Y t w‖} := by
    filter_upwards [hYZ] with w hw
    exact propext (by simp only [hw])
  change P.real {w | ∃ t ≤ T, δ < ‖Z t w‖} ≤ _
  rw [Measure.real, measure_congr hEq]
  exact (continuous_martingale_maximal_probability_le D.filtration Y hYm hYc T hY2 hδ).trans
    (div_le_div_of_nonneg_right hYsecond (sq_nonneg _))

end ISDE.Finite
