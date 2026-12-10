module

public import InterlacingDiffusions.Kernel.CoalescingCDFProduct
public import InterlacingDiffusions.Kernel.CoalescingCDFEvents
import Mathlib.Tactic

/-! Genuine stopped means for the full CDF-determinant product action, with
strictly positive residual time. Terminal indicator discontinuities are not
replaced by an unproved zero-time Feller or terminal recovery assertion. -/

set_option maxSynthPendingDepth 4
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
namespace InterlacingDiffusions

lemma measurable_coalescingCDFTerminal {n : ℕ} (v : Fin n → ℝ) :
    Measurable (coalescingCDFTerminal v) := by
  unfold coalescingCDFTerminal coalescingCDFDet
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro σ _
  apply measurable_const.mul
  apply Finset.measurable_prod
  intro i _
  exact ((measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply (σ i))).sub measurable_const

lemma norm_coalescingCDFTerminal_le {n : ℕ} (v y : Fin n → ℝ) :
    ‖coalescingCDFTerminal v y‖ ≤ (n.factorial : ℝ) := by
  classical
  unfold coalescingCDFTerminal coalescingCDFDet
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, coalescingCDFMatrix
        (fun a b => if a ≤ b then 1 else 0) y v (σ i) i‖ := norm_sum_le ..
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [norm_mul,hs,one_mul,norm_prod]
      calc
        (∏ i, ‖coalescingCDFMatrix (fun a b => if a ≤ b then 1 else 0) y v (σ i) i‖) ≤
            ∏ _i : Fin n, (1 : ℝ) := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro i _
          dsimp [coalescingCDFMatrix]
          split_ifs <;> norm_num
        _ = 1 := by simp

    _ = _ := by simp [Fintype.card_perm]

/-- Freeze the actual independent backward product action at an observation
horizon S, retaining the original later terminal horizon T. -/
def truncatedBackwardIndependentTransition {n : ℕ}
    (q : ℝ≥0 → ℝ → Measure ℝ) (T S : ℝ≥0) (F : (Fin n → ℝ) → ℝ) {Ω : Type*}
    (X : ℝ≥0 → Ω → Fin n → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  independentTransitionAction q (T-min s S) F (X (min s S) ω)

/-- The genuine deterministic-time product Markov identity constructs a true
martingale before a strictly earlier observation horizon. Continuity is only
required for the displayed positively truncated action, not at terminal time. -/
theorem truncatedBackwardIndependentTransition_martingale {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (q : ℝ≥0 → ℝ → Measure ℝ) (T S : ℝ≥0)
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (B : ℝ) (hbound : ∀ y, ‖F y‖ ≤ B)
    (hwindow : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q (T-min rz.1 S) F rz.2))
    (hmarkov : ∀ s, s ≤ S → P[fun ω => F (X T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction q (T-s) F (X s ω)) :
    Martingale (truncatedBackwardIndependentTransition q T S F X) ℱ P := by
  have hFi : Integrable (fun ω => F (X T ω)) P :=
    (integrable_const B).mono' (hF.comp ((hXa T).mono (ℱ.le T)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun ω => hbound _)
  let Y := P[fun ω => F (X T ω) | ℱ S]
  have hYi : Integrable Y P := integrable_condExp
  have hYa : StronglyMeasurable[ℱ S] Y := stronglyMeasurable_condExp
  have hMa : StronglyAdapted ℱ (truncatedBackwardIndependentTransition q T S F X) := by
    intro s
    have hact : Continuous (independentTransitionAction q (T-min s S) F) :=
      hwindow.comp (continuous_const.prodMk continuous_id)
    exact hact.comp_stronglyMeasurable ((hXa (min s S)).mono (ℱ.mono (min_le_left _ _)))
  apply (martingale_condExp Y ℱ P).congr hMa
  intro s
  by_cases hs : s ≤ S
  · have hh := condExp_condExp_of_le (μ := P) (f := fun ω => F (X T ω)) (ℱ.mono hs) (ℱ.le S)
    change P[P[fun ω => F (X T ω) | ℱ S] | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction q (T-min s S) F (X (min s S) ω)
    simpa only [min_eq_left hs] using hh.trans (hmarkov s hs)
  · have hSs : S ≤ s := le_of_not_ge hs
    have hYas : StronglyMeasurable[ℱ s] Y := hYa.mono (ℱ.mono hSs)
    rw [condExp_of_stronglyMeasurable (ℱ.le s) hYas hYi]
    change Y =ᵐ[P] fun ω => independentTransitionAction q (T-min s S) F (X (min s S) ω)
    rw [min_eq_right hSs]
    exact hmarkov S le_rfl

/-- Actual bounded-stopping expectation before S. The terminal test is only
measurable and bounded, and may therefore contain the literal CDF indicators. -/
theorem truncated_independentTransitionAction_bounded_stopping_mean {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) (T S : ℝ≥0)
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (B : ℝ) (hbound : ∀ y, ‖F y‖ ≤ B)
    (hwindow : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q (T-min rz.1 S) F rz.2))
    (hmarkov : ∀ s, s ≤ S → P[fun ω => F (X T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction q (T-s) F (X s ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) (hρS : ∀ ω, ρ ω ≤ S) :
    Integrable (fun ω => independentTransitionAction q (T-ρ ω) F (X (ρ ω) ω)) P ∧
      (∫ ω, independentTransitionAction q (T-ρ ω) F (X (ρ ω) ω) ∂P) = ∫ ω, F (X T ω) ∂P := by
  have hm := truncatedBackwardIndependentTransition_martingale P ℱ X hXa q T S F hF B hbound hwindow hmarkov
  have hmc : ∀ᵐ ω ∂P, Continuous (fun s => truncatedBackwardIndependentTransition q T S F X s ω) := by
    filter_upwards [hc] with ω hω
    exact hwindow.comp (continuous_id.prodMk (hω.comp (continuous_id.min continuous_const)))
  obtain ⟨hi,_,he⟩ := continuous_martingale_bounded_stopping_mean ℱ _ hm hmc ρ hρ S hρS
  have hval : (fun ω => truncatedBackwardIndependentTransition q T S F X (ρ ω) ω) =
      (fun ω => independentTransitionAction q (T-ρ ω) F (X (ρ ω) ω)) := by
    funext ω
    simp only [truncatedBackwardIndependentTransition,min_eq_left (hρS ω)]
  have hzero : (∫ ω, truncatedBackwardIndependentTransition q T S F X 0 ω ∂P) = ∫ ω, F (X T ω) ∂P := by
    have hh := hmarkov 0 bot_le
    calc
      _ = ∫ ω, P[fun ω => F (X T ω) | ℱ 0] ω ∂P := by
        apply integral_congr_ae
        exact hh.symm.mono fun ω hω => by simpa only [truncatedBackwardIndependentTransition,zero_min,tsub_zero] using hω
      _ = _ := integral_condExp (ℱ.le 0)
  exact ⟨hval ▸ hi,(congrArg (fun G => ∫ ω, G ω ∂P) hval).symm.trans (he.trans hzero)⟩

/-- Actual bounded stopping of the corrected full-CDF determinant, with a
strictly positive residual time. No continuity at zero residual time is used. -/
theorem coalescingCDFDet_bounded_stopping_mean {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, IsProbabilityMeasure (q t a)]
    (T S : ℝ≥0) (hST : S < T) (v : Fin n → ℝ)
    (hpositive : ContinuousOn (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      coalescingCDFDet (fullScalarCDF q rz.1) rz.2 v) (Ioi (0 : ℝ≥0) ×ˢ Set.univ))
    (hmarkov : ∀ s, s ≤ S → P[fun ω => coalescingCDFTerminal v (X T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction q (T-s) (coalescingCDFTerminal v) (X s ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) (hρS : ∀ ω, ρ ω ≤ S) :
    Integrable (fun ω => coalescingCDFDet (fullScalarCDF q (T-ρ ω)) (X (ρ ω) ω) v) P ∧
      (∫ ω, coalescingCDFDet (fullScalarCDF q (T-ρ ω)) (X (ρ ω) ω) v ∂P) =
        ∫ ω, coalescingCDFTerminal v (X T ω) ∂P := by
  have hwindowCDF : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      coalescingCDFDet (fullScalarCDF q (T-min rz.1 S)) rz.2 v) :=
    hpositive.comp_continuous
      ((continuous_const.sub (continuous_fst.min continuous_const)).prodMk continuous_snd)
      (fun rz => ⟨tsub_pos_iff_lt.mpr ((min_le_right rz.1 S).trans_lt hST),Set.mem_univ _⟩)
  have hwindow : Continuous (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction q (T-min rz.1 S) (coalescingCDFTerminal v) rz.2) := by
    simpa only [independentTransitionAction_coalescingCDFTerminal] using hwindowCDF
  have hh := truncated_independentTransitionAction_bounded_stopping_mean P ℱ X hXa hc q T S
    (coalescingCDFTerminal v) (measurable_coalescingCDFTerminal v) (n.factorial : ℝ)
    (norm_coalescingCDFTerminal_le v) hwindow hmarkov ρ hρ hρS
  simpa only [independentTransitionAction_coalescingCDFTerminal] using hh

/-- With the actual deterministic initial state, the stopped full-CDF mean is
the literal Proposition2.5 determinant at that state. -/
theorem coalescingCDFDet_bounded_stopping_mean_of_start {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, IsProbabilityMeasure (q t a)]
    (T S : ℝ≥0) (hST : S < T) (v : Fin n → ℝ)
    (hpositive : ContinuousOn (fun rz : ℝ≥0 × (Fin n → ℝ) =>
      coalescingCDFDet (fullScalarCDF q rz.1) rz.2 v) (Ioi (0 : ℝ≥0) ×ˢ Set.univ))
    (hmarkov : ∀ s, s ≤ S → P[fun ω => coalescingCDFTerminal v (X T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction q (T-s) (coalescingCDFTerminal v) (X s ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) (hρS : ∀ ω, ρ ω ≤ S)
    (x : Fin n → ℝ) (hinit : ∀ᵐ ω ∂P, X 0 ω = x) :
    Integrable (fun ω => coalescingCDFDet (fullScalarCDF q (T-ρ ω)) (X (ρ ω) ω) v) P ∧
      (∫ ω, coalescingCDFDet (fullScalarCDF q (T-ρ ω)) (X (ρ ω) ω) v ∂P) =
        coalescingCDFDet (fullScalarCDF q T) x v := by
  have hh := coalescingCDFDet_bounded_stopping_mean P ℱ X hXa hc q T S hST v hpositive hmarkov ρ hρ hρS
  refine ⟨hh.1,hh.2.trans ?_⟩
  calc
    (∫ ω, coalescingCDFTerminal v (X T ω) ∂P) =
        ∫ ω, P[fun ω => coalescingCDFTerminal v (X T ω) | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
    _ = ∫ ω, independentTransitionAction q T (coalescingCDFTerminal v) (X 0 ω) ∂P := by
      apply integral_congr_ae
      simpa only [tsub_zero] using hmarkov 0 bot_le
    _ = ∫ _ω : Ω, coalescingCDFDet (fullScalarCDF q T) x v ∂P := by
      apply integral_congr_ae
      filter_upwards [hinit] with ω hω
      rw [hω,independentTransitionAction_coalescingCDFTerminal]
    _ = _ := by simp

/-- At an actual stopped adjacent collision the genuine stopped expectation
reduces to the determinant with the later source and threshold deleted.
This is a boundary recursion for independent CDF products, not construction or
identification of a coalescing stochastic process. -/
theorem coalescingCDFDet_stopped_adjacent_collision_mean {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Fin (n+1) → ℝ) (hXa : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (q : ℝ≥0 → ℝ → Measure ℝ) [∀ t a, IsProbabilityMeasure (q t a)]
    (T S : ℝ≥0) (hST : S < T) (v : Fin (n+1) → ℝ)
    (hpositive : ContinuousOn (fun rz : ℝ≥0 × (Fin (n+1) → ℝ) =>
      coalescingCDFDet (fullScalarCDF q rz.1) rz.2 v) (Ioi (0 : ℝ≥0) ×ˢ Set.univ))
    (hmarkov : ∀ s, s ≤ S → P[fun ω => coalescingCDFTerminal v (X T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction q (T-s) (coalescingCDFTerminal v) (X s ω))
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) (hρS : ∀ ω, ρ ω ≤ S)
    (i : Fin n) (hcollision : ∀ᵐ ω ∂P, X (ρ ω) ω i.castSucc = X (ρ ω) ω i.succ) :
    Integrable (fun ω => coalescingCDFDet (fullScalarCDF q (T-ρ ω))
      (X (ρ ω) ω ∘ i.succ.succAbove) (v ∘ i.succ.succAbove)) P ∧
      (∫ ω, coalescingCDFDet (fullScalarCDF q (T-ρ ω))
        (X (ρ ω) ω ∘ i.succ.succAbove) (v ∘ i.succ.succAbove) ∂P) =
          ∫ ω, coalescingCDFTerminal v (X T ω) ∂P := by
  have hh := coalescingCDFDet_bounded_stopping_mean P ℱ X hXa hc q T S hST v hpositive hmarkov ρ hρ hρS
  have he : (fun ω => coalescingCDFDet (fullScalarCDF q (T-ρ ω)) (X (ρ ω) ω) v) =ᵐ[P]
      (fun ω => coalescingCDFDet (fullScalarCDF q (T-ρ ω))
        (X (ρ ω) ω ∘ i.succ.succAbove) (v ∘ i.succ.succAbove)) :=
    hcollision.mono fun ω hω => coalescingCDFDet_adjacent_collision _ _ _ i hω
  exact ⟨hh.1.congr he,(integral_congr_ae he).symm.trans hh.2⟩

end InterlacingDiffusions
