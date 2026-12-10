import ISDE.Probability.ContinuousMartingaleIntegralBracket

/-! A bracket-based identification of the constructed predictable integral.
The covariance identities recover a known martingale on any prescribed
finite mesh horizon, independently of the horizon of its own construction. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal (brownianIntervalIntegral)

/-- Constant-one dyadic integration telescopes exactly, also at intermediate times. -/
theorem martingaleDyadicIntegral_one {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    martingaleDyadicIntegral X (fun _ _ => 1) T n t = fun w => X (min t T) w - X 0 w := by
  funext w
  unfold martingaleDyadicIntegral martingaleMeshIntegralProcess
  simp_rw [martingaleIntervalIntegral, brownianIntervalIntegral, one_mul]
  rw [Finset.sum_range_sub (fun k => X (min t (martingaleDyadicTime T n k)) w)]
  simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Bracket identities determine the predictable integral. If `YY` and `XY`
have respective densities `H²·a` and `H·a` where `a` is the `XX` bracket
density, exact dyadic sums of `H` against `X` recover the increment of `Y`
on any chosen horizon. -/
theorem tendsto_integral_sq_martingaleDyadicIntegral_of_covariation
    (ℱ : Filtration ℝ≥0 mΩ) (X Y H A C D : ℝ≥0 → Ω → ℝ) (a c d : ℝ → Ω → ℝ)
    (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hCompA : Martingale (fun t w => X t w * X t w - A t w) ℱ P)
    (hCompC : Martingale (fun t w => X t w * Y t w - C t w) ℱ P)
    (hCompD : Martingale (fun t w => Y t w * Y t w - D t w) ℱ P)
    (hAm : ∀ᵐ w ∂P, Monotone (fun t => A t w))
    (hA : ∀ᵐ w ∂P, ∀ t, A t w = ∫ s in (0 : ℝ)..(t : ℝ≥0), a s w)
    (hC : ∀ᵐ w ∂P, ∀ t, C t w = ∫ s in (0 : ℝ)..(t : ℝ≥0), c s w)
    (hD : ∀ᵐ w ∂P, ∀ t, D t w = ∫ s in (0 : ℝ)..(t : ℝ≥0), d s w)
    (ha : ∀ᵐ w ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s => a s w) volume 0 (t : ℝ))
    (hc : ∀ᵐ w ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s => c s w) volume 0 (t : ℝ))
    (hd : ∀ᵐ w ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s => d s w) volume 0 (t : ℝ))
    (Ca Cc Cd : ℝ≥0)
    (haB : ∀ᵐ w ∂P, ∀ s ≥ 0, ‖a s w‖ ≤ (Ca : ℝ))
    (hcB : ∀ᵐ w ∂P, ∀ s ≥ 0, ‖c s w‖ ≤ (Cc : ℝ))
    (hdB : ∀ᵐ w ∂P, ∀ s ≥ 0, ‖d s w‖ ≤ (Cd : ℝ))
    (hH : StronglyAdapted ℱ H) (hHc : ∀ᵐ w ∂P, Continuous (fun t => H t w))
    (R T : ℝ≥0) (hHb : ∀ᵐ w ∂P, ∀ t, ‖H t w‖ ≤ (R : ℝ))
    (hrel : ∀ᵐ w ∂P, ∀ s : ℝ,
      c s w = H s.toNNReal w * a s w ∧ d s w = (H s.toNNReal w)^2 * a s w) (t : ℝ≥0) :
    Tendsto (fun n => ∫ w, (martingaleDyadicIntegral X H T n t w -
          (Y (min t T) w - Y 0 w))^2 ∂P) atTop (𝓝 0) := by
  let K : ℝ≥0 → Ω → ℝ := fun _ _ => 1
  have hKm : StronglyAdapted ℱ K := fun _ => stronglyMeasurable_const
  have hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w) := Eventually.of_forall fun _ => continuous_const
  have hKb : ∀ᵐ w ∂P, ∀ t, ‖K t w‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    exact Eventually.of_forall fun _ _ => by simp [K]
  obtain ⟨L, k, _, hL, _, hL0, hL₂⟩ := exists_martingaleDyadicIntegral_limit ℱ X A H hX hX₂ hXc
    hCompA hAm hH hHc R T hHb
  let Z := martingaleDyadicIntegral Y K T 0
  have hZm : Martingale Z ℱ P := martingale_martingaleDyadicIntegral ℱ Y K hY hY₂ hKm 1 T hKb 0
  have hZ (r : ℝ≥0) : Z r = fun w => Y (min r T) w - Y 0 w :=
    martingaleDyadicIntegral_one Y T 0 r
  have hZ0 : Z 0 = 0 := by
    rw [hZ]
    funext w
    simp
  have hZ₂ (r : ℝ≥0) : MemLp (Z r) 2 P ∧ Tendsto (fun n => ∫ w,
      (martingaleDyadicIntegral Y K T n r w - Z r w)^2 ∂P) atTop (𝓝 0) := by
    refine ⟨memLp_martingaleDyadicIntegral ℱ Y K hY₂ hKm 1 T hKb 0 r,?_⟩
    simp only [K, martingaleDyadicIntegral_one, hZ, sub_self, zero_pow (by decide : 2 ≠ 0),
      integral_zero]
    exact tendsto_const_nhds
  obtain ⟨V, _, hV, hVm⟩ := exists_martingaleDyadicIntegral_limit_product_compensated ℱ X X A H H a
    hX hX hX₂ hX₂ hCompA hA ha hH hH hHc hHc R R Ca T hHb hHb haB L L hL hL hL₂ hL₂
  obtain ⟨W, _, hW, hWm⟩ := exists_martingaleDyadicIntegral_limit_product_compensated ℱ X Y C H K c
    hX hY hX₂ hY₂ hCompC hC hc hH hKm hHc hKc R 1 Cc T hHb hKb hcB L Z hL hZm hL₂ hZ₂
  obtain ⟨U, _, hU, hUm⟩ := exists_martingaleDyadicIntegral_limit_product_compensated ℱ Y Y D K K d
    hY hY hY₂ hY₂ hCompD hD hd hKm hKm hKc hKc 1 1 Cd T hKb hKb hdB Z Z hZm hZm hZ₂ hZ₂
  have hEq (r : ℝ≥0) : ∀ᵐ w ∂P, V r w = W r w ∧ U r w = W r w := by
    filter_upwards [hV,hW,hU,hrel] with w hv hw hu hr
    rw [hv r, hw r, hu r]
    constructor <;> unfold continuousMartingaleWeightedCompensator <;> congr 1 <;> funext s
    · rw [(hr s).1]
      simp only [K, mul_one]
      ring
    · rw [(hr s).1, (hr s).2]
      simp only [K, mul_one, one_mul, pow_two]
      ring
  let F := L - Z
  have hF := (hL.sub hZm).stronglyAdapted
  have hSquared : Martingale (fun r w => F r w ^ 2) ℱ P := by
    have hFa : StronglyAdapted ℱ (fun r w => F r w ^ 2) := by
      simp only [pow_two]
      exact hF.mul hF
    refine ((hVm.add hUm).sub hWm |>.sub hWm).congr hFa ?_
    intro r
    filter_upwards [hEq r] with w hw
    simp only [Pi.add_apply, Pi.sub_apply, F, hw.1, hw.2]
    ring
  have hzero : ∫ w, F t w ^ 2 ∂P = 0 := by
    have hm := hSquared.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le)
      (show MeasurableSet[ℱ 0] (univ : Set Ω) from MeasurableSet.univ)
    simp only [setIntegral_univ] at hm
    rw [← hm]
    have h₀ : (fun w => F 0 w ^ 2) =ᵐ[P] (fun _ => 0) := by
      filter_upwards [hL0] with w hw
      simp only [F, Pi.sub_apply, hZ0, hw, Pi.zero_apply, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
    rw [integral_congr_ae h₀, integral_zero]
  have hLZ : L t =ᵐ[P] Z t := by
    have hsq := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun w => sq_nonneg (F t w))
      (hSquared.integrable t)).mp hzero
    filter_upwards [hsq] with w hw
    have hz : F t w * F t w = 0 := by simpa only [pow_two, Pi.zero_apply] using hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)
  have he (n : ℕ) : (∫ w, (martingaleDyadicIntegral X H T n t w - (Y (min t T) w - Y 0 w))^2 ∂P) =
      ∫ w, (martingaleDyadicIntegral X H T n t w - L t w)^2 ∂P := by
    apply integral_congr_ae
    filter_upwards [hLZ] with w hw
    rw [hw, hZ]
  simp only [he]
  exact (hL₂ t).2

end ISDE
