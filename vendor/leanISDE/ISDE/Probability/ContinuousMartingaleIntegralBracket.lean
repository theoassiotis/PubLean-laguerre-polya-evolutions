import ISDE.Probability.ContinuousMartingaleIntegralLimit
import ISDE.Probability.ContinuousMartingaleWeightedBracket
import ISDE.Finite.ContinuousClosedExitMartingale
import LaguerreEvolution.Internal.FiniteQuadraticComparison

/-! True mixed compensated product martingales for the constructed
continuous predictable integrals. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal (real_integral_abs_mul_le_sqrt)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Products of real L² limits converge in mean absolute difference. -/
theorem tendsto_integral_abs_mul_of_mean_square (f g : ℕ → Ω → ℝ) (u v : Ω → ℝ)
    (hF : ∀ n, MemLp (f n) 2 P) (hG : ∀ n, MemLp (g n) 2 P)
    (hu : MemLp u 2 P) (hv : MemLp v 2 P)
    (hf : Tendsto (fun n => ∫ w, (f n w - u w)^2 ∂P) atTop (𝓝 0))
    (hg : Tendsto (fun n => ∫ w, (g n w - v w)^2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, |f n w * g n w - u w * v w| ∂P) atTop (𝓝 0) := by
  let D n := f n - u
  let E n := g n - v
  let a n := Real.sqrt (∫ w, D n w ^ 2 ∂P)
  let b n := Real.sqrt (∫ w, E n w ^ 2 ∂P)
  let A := Real.sqrt (∫ w, u w ^ 2 ∂P)
  let B := Real.sqrt (∫ w, v w ^ 2 ∂P)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, D, Pi.sub_apply, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hf
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, E, Pi.sub_apply, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hg
  have h := (ha.mul hb).add ((ha.mul_const B).add (hb.const_mul A))
  have hz : Tendsto (fun n => a n * b n + (a n * B + A * b n)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, zero_add] using h
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hz
  have hD : MemLp (D n) 2 P := (hF n).sub hu
  have hE : MemLp (E n) 2 P := (hG n).sub hv
  have h₁ : Integrable (fun w => |D n w * E n w|) P := (hD.integrable_mul hE).abs
  have h₂ : Integrable (fun w => |D n w * v w|) P := (hD.integrable_mul hv).abs
  have h₃ : Integrable (fun w => |u w * E n w|) P := (hu.integrable_mul hE).abs
  calc
    _ ≤ ∫ w, |D n w * E n w| + (|D n w * v w| + |u w * E n w|) ∂P := by
      apply integral_mono (((hF n).integrable_mul (hG n)).sub (hu.integrable_mul hv)).abs (h₁.add (h₂.add h₃))
      intro w
      change |f n w * g n w - u w * v w| ≤ |D n w * E n w| + (|D n w * v w| + |u w * E n w|)
      rw [show f n w * g n w - u w * v w = D n w * E n w + (D n w * v w + u w * E n w) from by
        simp only [D, E, Pi.sub_apply]; ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ = (∫ w, |D n w * E n w| ∂P) + ((∫ w, |D n w * v w| ∂P) + ∫ w, |u w * E n w| ∂P) := by
      have h₂₃ : Integrable (fun w => |D n w * v w| + |u w * E n w|) P := h₂.add h₃
      rw [integral_add h₁ h₂₃, integral_add h₂ h₃]
    _ ≤ _ := add_le_add (real_integral_abs_mul_le_sqrt hD hE)
      (add_le_add (real_integral_abs_mul_le_sqrt hD hv) (real_integral_abs_mul_le_sqrt hu hE))

/-- Mean absolute convergence implies convergence of integrals over every fixed event. -/
theorem tendsto_setIntegral_of_mean_abs (f : ℕ → Ω → ℝ) (u : Ω → ℝ)
    (hF : ∀ n, Integrable (f n) P) (hu : Integrable u P)
    (h : Tendsto (fun n => ∫ w, |f n w - u w| ∂P) atTop (𝓝 0)) (s : Set Ω) :
    Tendsto (fun n => ∫ w in s, f n w ∂P) atTop (𝓝 (∫ w in s, u w ∂P)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h
  have hD : Integrable (fun w => f n w - u w) P := (hF n).sub hu
  rw [← integral_sub (hF n).integrableOn hu.integrableOn]
  calc
    _ ≤ ∫ w in s, ‖f n w - u w‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ _ := by
      simp only [Real.norm_eq_abs]
      exact setIntegral_le_integral hD.abs (Eventually.of_forall fun _ => abs_nonneg _)

/-- The exact weighted compensator formula on a fixed horizon. The integrand
`a` represents the Lebesgue density of the possibly signed mixed bracket. -/
noncomputable def continuousMartingaleWeightedCompensator
    (H J : ℝ≥0 → Ω → ℝ) (a : ℝ → Ω → ℝ) (T t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(min t T : ℝ≥0), (H r.toNNReal w * J r.toNNReal w) * a r w

/-- The product of two limits of bounded continuous predictable integrals
has the indicated weighted bracket. A strongly adapted version of the
bracket is constructed in the given filtration and agrees on one full
measure event with the literal weighted time integral at all times. -/
theorem exists_martingaleDyadicIntegral_limit_product_compensated [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X Y A H J : ℝ≥0 → Ω → ℝ) (a : ℝ → Ω → ℝ)
    (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    (hComp : Martingale (fun t w => X t w * Y t w - A t w) ℱ P)
    (hA : ∀ᵐ w ∂P, ∀ t, A t w = ∫ s in (0 : ℝ)..(t : ℝ≥0), a s w)
    (ha : ∀ᵐ w ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s => a s w) volume 0 (t : ℝ))
    (hH : StronglyAdapted ℱ H) (hJ : StronglyAdapted ℱ J)
    (hHc : ∀ᵐ w ∂P, Continuous (fun t => H t w)) (hJc : ∀ᵐ w ∂P, Continuous (fun t => J t w))
    (C D B T : ℝ≥0) (hHb : ∀ᵐ w ∂P, ∀ t, ‖H t w‖ ≤ (C : ℝ))
    (hJb : ∀ᵐ w ∂P, ∀ t, ‖J t w‖ ≤ (D : ℝ)) (haB : ∀ᵐ w ∂P, ∀ s ≥ 0, ‖a s w‖ ≤ (B : ℝ))
    (L N : ℝ≥0 → Ω → ℝ) (hL : Martingale L ℱ P) (hN : Martingale N ℱ P)
    (hL₂ : ∀ t, MemLp (L t) 2 P ∧ Tendsto (fun n => ∫ w,
      (martingaleDyadicIntegral X H T n t w - L t w)^2 ∂P) atTop (𝓝 0))
    (hN₂ : ∀ t, MemLp (N t) 2 P ∧ Tendsto (fun n => ∫ w,
      (martingaleDyadicIntegral Y J T n t w - N t w)^2 ∂P) atTop (𝓝 0)) :
    ∃ Q : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ Q ∧
      (∀ᵐ w ∂P, ∀ t, Q t w = continuousMartingaleWeightedCompensator H J a T t w) ∧
      Martingale (fun t w => L t w * N t w - Q t w) ℱ P := by
  let U := martingaleDyadicIntegral X H T
  let V := martingaleDyadicIntegral Y J T
  let W := martingaleDyadicIntegral A (fun t => H t * J t) T
  have hU (n : ℕ) : Martingale (U n) ℱ P :=
    martingale_martingaleDyadicIntegral ℱ X H hX hX₂ hH C T hHb n
  have hV (n : ℕ) : Martingale (V n) ℱ P :=
    martingale_martingaleDyadicIntegral ℱ Y J hY hY₂ hJ D T hJb n
  have hU₂ (n : ℕ) (t : ℝ≥0) : MemLp (U n t) 2 P :=
    memLp_martingaleDyadicIntegral ℱ X H hX₂ hH C T hHb n t
  have hV₂ (n : ℕ) (t : ℝ≥0) : MemLp (V n t) 2 P :=
    memLp_martingaleDyadicIntegral ℱ Y J hY₂ hJ D T hJb n t
  have hM (n : ℕ) : Martingale (fun t w => U n t w * V n t w - W n t w) ℱ P :=
    martingale_martingaleMeshIntegralProcess_product_compensated ℱ X Y A hX hY hX₂ hY₂ hComp
      (martingaleDyadicTime T n) (monotone_martingaleDyadicTime T n) (2^n)
      (fun j => H (martingaleDyadicTime T n j)) (fun j => J (martingaleDyadicTime T n j))
      (fun _ => hH _) (fun _ => hJ _) C D
      (fun _ => hHb.mono fun _ hw => hw _) (fun _ => hJb.mono fun _ hw => hw _)
  have hWm (n : ℕ) : StronglyAdapted ℱ (W n) := by
    have hm := (((hU n).stronglyAdapted.mul (hV n).stronglyAdapted).sub (hM n).stronglyAdapted)
    convert hm using 1
    funext t w
    simp only [Pi.sub_apply, Pi.mul_apply, sub_sub_cancel]
  let Q (t : ℝ≥0) (w : Ω) := limsup (fun n => W n t w) atTop
  have hQm : StronglyAdapted ℱ Q := fun t =>
    (Measurable.limsup fun n => (hWm n t).measurable).stronglyMeasurable
  have hWlim : ∀ᵐ w ∂P, ∀ t,
      Tendsto (fun n => W n t w) atTop (𝓝 (continuousMartingaleWeightedCompensator H J a T t w)) := by
    filter_upwards [hA,ha,hHc,hJc,haB] with w hAw haw hHw hJw hBw t
    exact tendsto_martingaleDyadicIntegral_weighted_primitive (fun s => A s w)
      (fun s => H s w * J s w) (fun s => a s w) hAw haw (hHw.mul hJw) B hBw T t
  have hQeq : ∀ᵐ w ∂P, ∀ t, Q t w = continuousMartingaleWeightedCompensator H J a T t w :=
    hWlim.mono fun w hw t => (hw t).limsup_eq
  have hWb : ∀ᵐ w ∂P, ∀ n t, ‖W n t w‖ ≤ (C : ℝ) * D * B * T := by
    filter_upwards [hA,ha,hHb,hJb,haB] with w hAw haw hHw hJw hBw n t
    have hb := norm_martingaleDyadicIntegral_weighted_primitive_le (fun s => A s w)
      (fun s => H s w * J s w) (fun s => a s w) hAw haw (C * D) B
      (fun s => by
        rw [norm_mul, NNReal.coe_mul]
        exact mul_le_mul (hHw s) (hJw s) (norm_nonneg _) C.coe_nonneg) hBw T t n
    exact hb.trans (mul_le_mul_of_nonneg_left (show min t T ≤ T from min_le_right _ _) (by positivity))
  have hWQ : ∀ᵐ w ∂P, ∀ t, Tendsto (fun n => W n t w) atTop (𝓝 (Q t w)) := by
    filter_upwards [hWlim,hQeq] with w hw hq t
    rw [hq t]
    exact hw t
  have hQi (t : ℝ≥0) : Integrable (Q t) P := by
    refine (integrable_const ((C : ℝ) * D * B * T)).mono'
      ((hQm t).mono (ℱ.le t)).aestronglyMeasurable ?_
    filter_upwards [hWQ,hWb] with w hwt hwb
    exact le_of_tendsto' ((hwt t).norm) (fun n => hwb n t)
  have hWi (n : ℕ) (t : ℝ≥0) : Integrable (W n t) P :=
    (integrable_const ((C : ℝ) * D * B * T)).mono'
      ((hWm n t).mono (ℱ.le t)).aestronglyMeasurable (hWb.mono fun _ hw => hw n t)
  have hWset (t : ℝ≥0) (s : Set Ω) : Tendsto (fun n => ∫ w in s, W n t w ∂P) atTop
      (𝓝 (∫ w in s, Q t w ∂P)) := by
    apply tendsto_setIntegral_of_mean_abs (fun n => W n t) (Q t) (fun n => hWi n t) (hQi t)
    have hh := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ))
      (F := fun n w => |W n t w - Q t w|) (fun w => (C : ℝ) * D * B * T + ‖Q t w‖)
      (fun n => ((hWi n t).sub (hQi t)).abs.aestronglyMeasurable)
      ((integrable_const _).add (hQi t).norm)
      (fun n => hWb.mono fun w hw => by
        have h := (norm_sub_le (W n t w) (Q t w)).trans (add_le_add (hw n t) (le_refl _))
        simpa only [Real.norm_eq_abs, abs_abs] using h)
      (hWQ.mono fun w hw => by simpa only [sub_self, abs_zero] using ((hw t).sub_const (Q t w)).abs)
    simpa only [integral_zero] using hh
  have hPset (t : ℝ≥0) (s : Set Ω) : Tendsto (fun n => ∫ w in s, U n t w * V n t w ∂P) atTop
      (𝓝 (∫ w in s, L t w * N t w ∂P)) :=
    tendsto_setIntegral_of_mean_abs (fun n w => U n t w * V n t w) (fun w => L t w * N t w)
      (fun n => (hU₂ n t).integrable_mul (hV₂ n t)) ((hL₂ t).1.integrable_mul (hN₂ t).1)
      (tendsto_integral_abs_mul_of_mean_square (fun n => U n t) (fun n => V n t) (L t) (N t)
        (fun n => hU₂ n t) (fun n => hV₂ n t) (hL₂ t).1 (hN₂ t).1 (hL₂ t).2 (hN₂ t).2) s
  have hMset (t : ℝ≥0) (s : Set Ω) : Tendsto (fun n => ∫ w in s, U n t w * V n t w - W n t w ∂P) atTop
      (𝓝 (∫ w in s, L t w * N t w - Q t w ∂P)) := by
    have him (n : ℕ) : Integrable (fun w => U n t w * V n t w) P := (hU₂ n t).integrable_mul (hV₂ n t)
    have hil : Integrable (fun w => L t w * N t w) P := (hL₂ t).1.integrable_mul (hN₂ t).1
    rw [integral_sub hil.integrableOn (hQi t).integrableOn]
    simp_rw [integral_sub (him _).integrableOn (hWi _ t).integrableOn]
    exact (hPset t s).sub (hWset t s)
  refine ⟨Q,hQm,hQeq,?_⟩
  apply Finite.martingale_of_setIntegral_eq ℱ _ ((hL.stronglyAdapted.mul hN.stronglyAdapted).sub hQm)
    (fun t => ((hL₂ t).1.integrable_mul (hN₂ t).1).sub (hQi t))
  intro s t hst e he
  have hc : (fun n => ∫ w in e, U n s w * V n s w - W n s w ∂P) =
      (fun n => ∫ w in e, U n t w * V n t w - W n t w ∂P) :=
    funext fun n => (hM n).setIntegral_eq hst he
  exact tendsto_nhds_unique (hMset t e) (hc ▸ hMset s e)

end ISDE
