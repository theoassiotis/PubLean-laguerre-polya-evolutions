import ISDE.Probability.ContinuousMartingaleIntegralBracket
import ISDE.Probability.L2BoundedMartingaleLimit
import ISDE.Probability.LevyDeterministicBracketFamily
import LaguerreEvolution.Internal.CountableStoppingApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exhausting localization with a bounded deterministic bracket density.
The nested stopped terminal observations are orthogonal projections at
bounded stopping times, and their exact second moments control the limit. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A continuous martingale at a bounded stopping time is the conditional
expectation of its terminal observation in the stopping-time sigma algebra. -/
theorem stoppedEval_ae_eq_condExp_of_continuous_bounded
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hMc : ∀ w, Continuous (fun t => M t w)) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime ℱ (fun w => (ρ w : WithTop ℝ≥0))) (t : ℝ≥0)
    (hρt : ∀ w, ρ w ≤ t) :
    (fun w => M (ρ w) w) =ᵐ[P] P[M t | hρ.measurableSpace] := by
  let σ (k : ℕ) (w : Ω) := (min t (upwardTimeGrid k (ρ w)) : ℝ≥0)
  let τ (k : ℕ) (w : Ω) := (σ k w : WithTop ℝ≥0)
  let Z (w : Ω) := M (ρ w) w
  have hτ (k : ℕ) : IsStoppingTime ℱ (τ k) := by
    simpa only [τ, σ, WithTop.coe_min, min_comm] using
      (upwardTimeGrid_isStoppingTime ℱ ρ hρ k).min_const t
  have hτt (k : ℕ) (w : Ω) : τ k w ≤ (t : WithTop ℝ≥0) :=
    WithTop.coe_le_coe.mpr (min_le_left _ _)
  have hρτ (k : ℕ) : (fun w => (ρ w : WithTop ℝ≥0)) ≤ τ k :=
    fun w => WithTop.coe_le_coe.mpr (le_min (hρt w) (upwardTimeGrid_bounds k (ρ w)).1)
  have hcount (k : ℕ) : (range (τ k)).Countable := by
    apply (countable_range (fun j : ℕ =>
      ((min t ((j : ℝ≥0) / ((k:ℝ≥0)+1))) : WithTop ℝ≥0))).mono
    rintro _ ⟨w, rfl⟩
    exact ⟨Nat.ceil (((k : ℝ≥0) + 1) * ρ w), rfl⟩
  have hlim : ∀ᵐ w ∂P, Tendsto (fun k => (τ k w).untopA) atTop (𝓝 (ρ w)) := by
    filter_upwards with w
    simpa only [τ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, σ,
      min_eq_right (hρt w)] using
      (tendsto_const_nhds (x := t)).min (upwardTimeGrid_tendsto (ρ w))
  obtain ⟨hi, hl, _⟩ := continuous_martingale_bounded_time_limit ℱ M hM
    (Eventually.of_forall hMc) τ hτ t hτt hcount ρ hlim
  have hZ : StronglyMeasurable[hρ.measurableSpace] Z := by
    have hsm := (measurable_stoppedValue
      (hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc) hρ).stronglyMeasurable
    have he : stoppedValue M (fun w => (ρ w : WithTop ℝ≥0)) = Z := by
      funext w
      simp only [stoppedValue, Z, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [← he]
    exact hsm
  refine ae_eq_condExp_of_forall_setIntegral_eq hρ.measurableSpace_le (hM.integrable t)
    (fun _ _ _ => hi.integrableOn) (fun A hA _ => ?_) hZ.aestronglyMeasurable
  have hI := tendsto_setIntegral_of_L1' Z (Eventually.of_forall fun k =>
    bounded_countable_stopped_integrable ℱ M hM (τ k) (hτ k) t (hτt k) (hcount k)) hl A
  have hId (k : ℕ) : (∫ w in A, stoppedValue M (τ k) w ∂P) = ∫ w in A, M t w ∂P := by
    have hA' := hρ.measurableSpace_mono (hτ k) (hρτ k) A hA
    have h := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτ k) (hτt k) (hcount k)
    rw [integral_congr_ae (ae_restrict_of_ae h),
      setIntegral_condExp (hτ k).measurableSpace_le (hM.integrable t) hA']
  exact tendsto_nhds_unique hI (tendsto_const_nhds.congr fun k => (hId k).symm)

private theorem measurable_bounded_clock (ℱ : Filtration ℝ≥0 mΩ) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime ℱ (fun w => (ρ w : WithTop ℝ≥0))) : Measurable ρ := by
  convert WithTop.measurable_untopA.comp hρ.measurable' using 1
  funext w
  simp only [Function.comp_apply, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

private theorem expect_nested_stopped_difference_sq
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (hXc : ∀ w, Continuous (fun t => X t w)) (τ : ℕ → Ω → ℝ≥0)
    (hτ : ∀ m, IsStoppingTime ℱ (fun w => (τ m w : WithTop ℝ≥0)))
    (hMono : ∀ w, Monotone (fun m => τ m w))
    (hX : ∀ m, Martingale (fun t w => X (min t (τ m w)) w) ℱ P)
    (h2 : ∀ m t, MemLp (fun w => X (min t (τ m w)) w) 2 P)
    {m n : ℕ} (hmn : m ≤ n) (t : ℝ≥0) :
    (∫ w, (X (min t (τ n w)) w - X (min t (τ m w)) w)^2 ∂P) =
      (∫ w, X (min t (τ n w)) w ^ 2 ∂P) - ∫ w, X (min t (τ m w)) w ^ 2 ∂P := by
  let ρ (w : Ω) := min t (τ m w)
  let M (r : ℝ≥0) (w : Ω) := X (min r (τ n w)) w
  let L (w : Ω) := X (ρ w) w
  let V (w : Ω) := M t w
  have hρ : IsStoppingTime ℱ (fun w => (ρ w : WithTop ℝ≥0)) := by
    simpa only [ρ, WithTop.coe_min, min_comm] using (hτ m).min_const t
  have hMc (w : Ω) : Continuous (fun r => M r w) :=
    (hXc w).comp (continuous_id.min continuous_const)
  have hlit (w : Ω) : M (ρ w) w = L w := by
    have hle : ρ w ≤ τ n w := (min_le_right _ _).trans (hMono w hmn)
    simp only [M, L, min_eq_left hle]
  have hCE : L =ᵐ[P] P[V | hρ.measurableSpace] := by
    simpa only [hlit, V] using stoppedEval_ae_eq_condExp_of_continuous_bounded ℱ M
      (hX n) hMc ρ hρ t (fun _ => min_le_left _ _)
  have hL : StronglyMeasurable[hρ.measurableSpace] L := by
    have hs := (measurable_stoppedValue
      ((hX n).stronglyAdapted.isStronglyProgressive_of_continuous hMc) hρ).stronglyMeasurable
    have he : stoppedValue M (fun w => (ρ w : WithTop ℝ≥0)) = L := by
      funext w
      simpa only [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        using hlit w
    rw [← he]
    exact hs
  have hLi : MemLp L 2 P := h2 m t
  have hVi : MemLp V 2 P := h2 n t
  have hLVint : Integrable (L * V) P := hLi.integrable_mul hVi
  have h := condExp_mul_of_stronglyMeasurable_left hL hLVint (hVi.integrable (by norm_num))
  have hEq : P[L * V | hρ.measurableSpace] =ᵐ[P] fun w => L w ^ 2 := by
    filter_upwards [h,hCE] with w hw he
    simpa only [Pi.mul_apply, ← he, pow_two] using hw
  have hCross : (∫ w, L w * V w ∂P) = ∫ w, L w ^ 2 ∂P := by
    have hI := integral_congr_ae hEq
    rwa [integral_condExp hρ.measurableSpace_le] at hI
  change (∫ w, (V w - L w)^2 ∂P) = _
  have hAlg : (fun w => (V w - L w)^2) =
      fun w => (V w ^ 2 + L w ^ 2) - 2 * (L w * V w) := by
    funext w
    ring
  have hS : Integrable (fun w => V w ^ 2 + L w ^ 2) P := hVi.integrable_sq.add hLi.integrable_sq
  have hT : Integrable (fun w => 2 * (L w * V w)) P := hLVint.const_mul 2
  rw [hAlg, integral_sub hS hT, integral_add hVi.integrable_sq hLi.integrable_sq, integral_const_mul, hCross]
  change _ = (∫ w, V w ^ 2 ∂P) - ∫ w, L w ^ 2 ∂P
  ring

/-- Exhausting unit-bracket stopped martingales give a true martingale
and converge in mean square at each deterministic time. -/
theorem martingale_and_meanSquare_tendsto_of_stopped_unitBracket
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ w, Continuous (fun t => X t w)) (hX0 : X 0 =ᵐ[P] 0)
    (τ : ℕ → Ω → ℝ≥0) (hτ : ∀ m, IsStoppingTime ℱ (fun w => (τ m w : WithTop ℝ≥0)))
    (hMono : ∀ w, Monotone (fun m => τ m w))
    (hExhaust : ∀ᵐ w ∂P, Tendsto (fun m => τ m w) atTop atTop)
    (hX : ∀ m, Martingale (fun t w => X (min t (τ m w)) w) ℱ P)
    (hXX : ∀ m, Martingale (fun (t : ℝ≥0) w =>
      (X (min t (τ m w)) w)^2 - (min t (τ m w) : ℝ)) ℱ P) :
    Martingale X ℱ P ∧ (∀ m t, MemLp (fun w => X (min t (τ m w)) w) 2 P) ∧
      ∀ t, MemLp (X t) 2 P ∧ (∫ w, X t w ^ 2 ∂P) ≤ (t : ℝ) ∧
      Tendsto (fun m => ∫ w, (X (min t (τ m w)) w - X t w)^2 ∂P) atTop (𝓝 0) := by
  let V (m : ℕ) (t : ℝ≥0) (w : Ω) := X (min t (τ m w)) w
  let ρ (m : ℕ) (t : ℝ≥0) (w : Ω) := ((min t (τ m w) : ℝ≥0) : ℝ)
  have hρ (m : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (ρ m t) P :=
    (continuous_subtype_val.comp_aestronglyMeasurable
      ((continuous_const.min continuous_id).measurable.comp (measurable_bounded_clock ℱ _ (hτ m))).aestronglyMeasurable)
  have hρle (m : ℕ) (t : ℝ≥0) (w : Ω) : ρ m t w ≤ (t : ℝ) :=
    NNReal.coe_le_coe.mpr (min_le_left _ _)
  have hρi (m : ℕ) (t : ℝ≥0) : Integrable (ρ m t) P :=
    (integrable_const (t : ℝ)).mono' (hρ m t) (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (show 0 ≤ ρ m t w from NNReal.coe_nonneg _)]
      exact hρle m t w)
  have hraw (t : ℝ≥0) : ∀ᵐ w ∂P, ∀ᶠ m in atTop, t ≤ τ m w :=
    hExhaust.mono fun _ hw => hw.eventually (eventually_ge_atTop t)
  have hConv (t : ℝ≥0) : ∀ᵐ w ∂P, Tendsto (fun m => V m t w) atTop (𝓝 (X t w)) := by
    filter_upwards [hraw t] with w hw
    exact tendsto_const_nhds.congr' (hw.mono fun _ h => by simp only [V,min_eq_left h])
  have hρlim (t : ℝ≥0) : Tendsto (fun m => ∫ w, ρ m t w ∂P) atTop (𝓝 (t : ℝ)) := by
    have hh := tendsto_integral_of_dominated_convergence (fun _ : Ω => (t : ℝ))
      (f := fun _ => (t : ℝ)) (fun m => hρ m t) (integrable_const _)
      (fun m => Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (show 0 ≤ ρ m t w from NNReal.coe_nonneg _)]
        exact hρle m t w)
      ((hraw t).mono fun w hw => tendsto_const_nhds.congr' (hw.mono fun _ h => by simp only [ρ,min_eq_left h]))
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  have hSecond (m : ℕ) (t : ℝ≥0) : Integrable (fun w => V m t w ^ 2) P :=
    ((hXX m).integrable t |>.add (hρi m t)).congr (Eventually.of_forall fun w => by
      change (V m t w ^ 2 - ρ m t w) + ρ m t w = _
      ring)
  have h2 (m : ℕ) (t : ℝ≥0) : MemLp (V m t) 2 P :=
    (memLp_two_iff_integrable_sq ((hX m).integrable t).aestronglyMeasurable).mpr (hSecond m t)
  have hMoment (m : ℕ) (t : ℝ≥0) : (∫ w, V m t w ^ 2 ∂P) = ∫ w, ρ m t w ∂P := by
    have he := (hXX m).setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) (@MeasurableSet.univ Ω (ℱ 0))
    simp only [Measure.restrict_univ] at he
    change (∫ w, V m 0 w ^ 2 - ρ m 0 w ∂P) = ∫ w, V m t w ^ 2 - ρ m t w ∂P at he
    rw [integral_sub (hSecond m t) (hρi m t)] at he
    have hz : (∫ w, V m 0 w ^ 2 - ρ m 0 w ∂P) = 0 := by
      rw [integral_congr_ae (hX0.mono fun w hw => show V m 0 w ^ 2 - ρ m 0 w = (0 : Ω → ℝ) w by
        simp only [V,ρ,zero_min, NNReal.coe_zero, Pi.zero_apply, hw, zero_pow (by decide : 2 ≠ 0),
          sub_zero])]
      simp
    linarith only [he,hz]
  have hMoment_le (m : ℕ) (t : ℝ≥0) : (∫ w, V m t w ^ 2 ∂P) ≤ (t : ℝ) := by
    rw [hMoment]
    have h := integral_mono (hρi m t) (integrable_const (t : ℝ)) (hρle m t)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  obtain ⟨hMart, hXSq⟩ := martingale_of_ae_tendsto_of_uniform_secondMoment ℱ V X hX hXa hConv
    (fun t => (t : ℝ)) (fun m t => ⟨hSecond m t, hMoment_le m t⟩)
  refine ⟨hMart, h2, fun t => ⟨(memLp_two_iff_integrable_sq (hMart.integrable t).aestronglyMeasurable).mpr
    (hXSq t).1, (hXSq t).2, ?_⟩⟩
  have hDiff (m : ℕ) : (∫ w, (X t w - V m t w)^2 ∂P) ≤ (t : ℝ) - ∫ w, ρ m t w ∂P := by
    let f (k : ℕ) (w : Ω) := V (m+k) t w - V m t w
    let g (w : Ω) := X t w - V m t w
    have hF (k : ℕ) := (h2 (m+k) t).sub (h2 m t)
    have hg := ((memLp_two_iff_integrable_sq (hMart.integrable t).aestronglyMeasurable).mpr
      (hXSq t).1).sub (h2 m t)
    have hC : ∀ᵐ w ∂P, Tendsto (fun k => f k w) atTop (𝓝 (g w)) := by
      filter_upwards [hConv t] with w hw
      exact (hw.comp (tendsto_atTop_mono (fun k => Nat.le_add_left _ _) tendsto_id)).sub_const _
    have hE (k : ℕ) : (∫ w, f k w ^ 2 ∂P) ≤ (t : ℝ) - ∫ w, ρ m t w ∂P := by
      have he := expect_nested_stopped_difference_sq ℱ X hXc τ hτ hMono hX h2
        (Nat.le_add_right m k) t
      change (∫ w, f k w ^ 2 ∂P) =
        (∫ w, V (m+k) t w ^ 2 ∂P) - ∫ w, V m t w ^ 2 ∂P at he
      rw [he,hMoment m t]
      exact sub_le_sub_right (hMoment_le (m+k) t) _
    exact (l1_tendsto_of_ae_tendsto_of_uniform_secondMoment f g (fun k => (hF k).aestronglyMeasurable)
      hg.aestronglyMeasurable hC _ (fun k => ⟨(hF k).integrable_sq,hE k⟩)).1.2
  have hDlim : Tendsto (fun m => (t : ℝ) - ∫ w, ρ m t w ∂P) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (t : ℝ))).sub (hρlim t)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m => ?_) hDlim
  calc
    _ = ∫ w, (X t w - V m t w)^2 ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by dsimp only [V]; ring
    _ ≤ _ := hDiff m

/-- Individual and mixed compensated products pass from an exhausting
sequence of bounded observations to the full pair of martingales. Each
pair may use its own common localizing sequence. -/
theorem martingale_pair_of_stopped_deterministicBrackets
    (ℱ : Filtration ℝ≥0 mΩ) (X Y : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ w, Continuous (fun t => X t w)) (hYc : ∀ w, Continuous (fun t => Y t w))
    (hX0 : X 0 =ᵐ[P] 0) (hY0 : Y 0 =ᵐ[P] 0)
    (τ : ℕ → Ω → ℝ≥0) (hτ : ∀ m, IsStoppingTime ℱ (fun w => (τ m w : WithTop ℝ≥0)))
    (hMono : ∀ w, Monotone (fun m => τ m w))
    (hExhaust : ∀ᵐ w ∂P, Tendsto (fun m => τ m w) atTop atTop)
    (hX : ∀ m, Martingale (fun t w => X (min t (τ m w)) w) ℱ P)
    (hY : ∀ m, Martingale (fun t w => Y (min t (τ m w)) w) ℱ P)
    (hXX : ∀ m, Martingale (fun (t : ℝ≥0) w =>
      (X (min t (τ m w)) w)^2 - (min t (τ m w) : ℝ)) ℱ P)
    (hYY : ∀ m, Martingale (fun (t : ℝ≥0) w =>
      (Y (min t (τ m w)) w)^2 - (min t (τ m w) : ℝ)) ℱ P)
    (d : ℝ) (hXY : ∀ m, Martingale (fun (t : ℝ≥0) w =>
      X (min t (τ m w)) w * Y (min t (τ m w)) w - d * (min t (τ m w) : ℝ)) ℱ P) :
    Martingale X ℱ P ∧ Martingale Y ℱ P ∧
      Martingale (fun (t : ℝ≥0) w => X t w * Y t w - d * (t : ℝ)) ℱ P := by
  let U (m : ℕ) (t : ℝ≥0) (w : Ω) := X (min t (τ m w)) w
  let V (m : ℕ) (t : ℝ≥0) (w : Ω) := Y (min t (τ m w)) w
  let ρ (m : ℕ) (t : ℝ≥0) (w : Ω) := ((min t (τ m w) : ℝ≥0) : ℝ)
  let Q (t : ℝ≥0) (w : Ω) := X t w * Y t w - d * (t : ℝ)
  obtain ⟨hXm, hU₂, hX₂⟩ := martingale_and_meanSquare_tendsto_of_stopped_unitBracket
    ℱ X hXa hXc hX0 τ hτ hMono hExhaust hX hXX
  obtain ⟨hYm, hV₂, hY₂⟩ := martingale_and_meanSquare_tendsto_of_stopped_unitBracket
    ℱ Y hYa hYc hY0 τ hτ hMono hExhaust hY hYY
  have hRawA (m : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (ρ m t) P :=
    continuous_subtype_val.comp_aestronglyMeasurable
      ((continuous_const.min continuous_id).measurable.comp (measurable_bounded_clock ℱ _ (hτ m))).aestronglyMeasurable
  have hRawB (m : ℕ) (t : ℝ≥0) (w : Ω) : ‖ρ m t w‖ ≤ (t : ℝ) := by
    rw [Real.norm_of_nonneg (show 0 ≤ ρ m t w from NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.mpr (min_le_left _ _)
  have hRawI (m : ℕ) (t : ℝ≥0) : Integrable (ρ m t) P :=
    (integrable_const (t : ℝ)).mono' (hRawA m t) (Eventually.of_forall fun w => hRawB m t w)
  have hClock (t : ℝ≥0) (A : Set Ω) :
      Tendsto (fun m => ∫ w in A, d * ρ m t w ∂P) atTop (𝓝 (∫ w in A, d * (t : ℝ) ∂P)) := by
    have hClock0 : Tendsto (fun m => ∫ w in A, ρ m t w ∂P) atTop (𝓝 (∫ _ in A, (t : ℝ) ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (t : ℝ))
        (fun m => (hRawA m t).restrict) (integrable_const _)
        (fun m => Eventually.of_forall fun w => hRawB m t w)
      apply ae_restrict_of_ae
      filter_upwards [hExhaust] with w hw
      exact tendsto_const_nhds.congr' ((hw.eventually (eventually_ge_atTop t)).mono fun _ h =>
        by simp only [ρ, min_eq_left h])
    simpa only [integral_const_mul] using hClock0.const_mul d
  have hProd (t : ℝ≥0) (A : Set Ω) :
      Tendsto (fun m => ∫ w in A, U m t w * V m t w ∂P) atTop (𝓝 (∫ w in A, X t w * Y t w ∂P)) :=
    tendsto_setIntegral_of_mean_abs (fun m w => U m t w * V m t w) (fun w => X t w * Y t w)
      (fun m => (hU₂ m t).integrable_mul (hV₂ m t)) ((hX₂ t).1.integrable_mul (hY₂ t).1)
      (tendsto_integral_abs_mul_of_mean_square (fun m => U m t) (fun m => V m t) (X t) (Y t)
        (fun m => hU₂ m t) (fun m => hV₂ m t) (hX₂ t).1 (hY₂ t).1 (hX₂ t).2.2 (hY₂ t).2.2) A
  have hLim (t : ℝ≥0) (A : Set Ω) :
      Tendsto (fun m => ∫ w in A, U m t w * V m t w - d * ρ m t w ∂P) atTop
        (𝓝 (∫ w in A, Q t w ∂P)) := by
    have hi (m : ℕ) : Integrable (fun w => U m t w * V m t w) P := (hU₂ m t).integrable_mul (hV₂ m t)
    have hc (m : ℕ) : Integrable (fun w => d * ρ m t w) P := (hRawI m t).const_mul d
    have hPi : Integrable (fun w => X t w * Y t w) P := (hX₂ t).1.integrable_mul (hY₂ t).1
    have hCi : Integrable (fun _ : Ω => d * (t : ℝ)) P := integrable_const _
    simp only [Q, integral_sub (hi _).integrableOn (hc _).integrableOn,
      integral_sub hPi.integrableOn hCi.integrableOn]
    exact (hProd t A).sub (hClock t A)
  have hQa : StronglyAdapted ℱ Q :=
    fun t => ((hXa t).mul (hYa t)).sub stronglyMeasurable_const
  have hQi (t : ℝ≥0) : Integrable (Q t) P :=
    ((hX₂ t).1.integrable_mul (hY₂ t).1).sub (integrable_const _)
  refine ⟨hXm, hYm, ⟨hQa, fun s t hst => ?_⟩⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hQi t)
    (fun _ _ _ => (hQi s).integrableOn) (fun A hA _ => ?_) (hQa s).aestronglyMeasurable
  exact tendsto_nhds_unique (hLim s A) ((hLim t A).congr fun m => ((hXY m).setIntegral_eq hst hA).symm)

/-- Pairwise exhausting localizations of one continuous adapted family
suffice for the exact Brownian driver property in the common filtration. -/
theorem brownianDrivers_of_stopped_deterministicBrackets
    {ι : Type*} [DecidableEq ι]
    (ℱ : Filtration Time mΩ) (B : ι → Ω → Path ℝ)
    (hBa : ∀ i, StronglyAdapted ℱ (fun t w => B i w t))
    (hB0 : ∀ᵐ w ∂P, ∀ i, B i w 0 = 0)
    (hLocal : ∀ i j, ∃ τ : ℕ → Ω → Time,
      (∀ m, IsStoppingTime ℱ (fun w => (τ m w : WithTop Time))) ∧
      (∀ w, Monotone (fun m => τ m w)) ∧
      (∀ᵐ w ∂P, Tendsto (fun m => τ m w) atTop atTop) ∧
      (∀ m, Martingale (fun t w => B i w (min t (τ m w))) ℱ P) ∧
      (∀ m, Martingale (fun t w => B j w (min t (τ m w))) ℱ P) ∧
      (∀ m, Martingale (fun (t : Time) w =>
        (B i w (min t (τ m w)))^2 - (min t (τ m w) : ℝ)) ℱ P) ∧
      (∀ m, Martingale (fun (t : Time) w =>
        (B j w (min t (τ m w)))^2 - (min t (τ m w) : ℝ)) ℱ P) ∧
      (∀ m, Martingale (fun (t : Time) w => B i w (min t (τ m w)) * B j w (min t (τ m w)) -
        if i = j then (min t (τ m w) : ℝ) else 0) ℱ P)) :
    BrownianDrivers P ℱ B := by
  have hBoth (i j : ι) :
      Martingale (fun t w => B i w t) ℱ P ∧
        Martingale (fun (t : Time) w => B i w t * B j w t - if i = j then (t : ℝ) else 0) ℱ P := by
    obtain ⟨τ, hτ, hm, he, hI, hJ, hII, hJJ, hIJ⟩ := hLocal i j
    let d : ℝ := if i = j then 1 else 0
    have hScale (r : ℝ) : d * r = if i = j then r else 0 := by
      by_cases hij : i = j <;> simp [d, hij]
    have h := martingale_pair_of_stopped_deterministicBrackets ℱ
      (fun t w => B i w t) (fun t w => B j w t) (hBa i) (hBa j)
      (fun w => (B i w).continuous) (fun w => (B j w).continuous)
      (hB0.mono fun _ hw => hw i) (hB0.mono fun _ hw => hw j) τ hτ hm he
      hI hJ hII hJJ d (fun m => by simpa only [hScale] using hIJ m)
    exact ⟨h.1, by simpa only [hScale] using h.2.2⟩
  exact brownianDrivers_of_deterministicBrackets ℱ B (fun i => (hBoth i i).1) hB0
    (fun i j => (hBoth i j).2)

end ISDE
