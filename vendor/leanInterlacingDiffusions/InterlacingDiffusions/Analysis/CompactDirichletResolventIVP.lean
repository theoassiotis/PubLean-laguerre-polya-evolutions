module

public import InterlacingDiffusions.Analysis.ScalarPoissonEnergy
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

/-! Constructive finite-segment linear flux IVPs. Actual state clipping gives
a bounded Picard field; an independent Gronwall bound removes that clipping. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped NNReal Topology
namespace InterlacingDiffusions

private def compactODEClip (N : ℝ≥0) (x : ℝ) : ℝ := max (-(N : ℝ)) (min (N : ℝ) x)

private lemma compactODEClip_lipschitz (N : ℝ≥0) : LipschitzWith 1 (compactODEClip N) := by
  have he : compactODEClip N = fun x : ℝ => max (-(N : ℝ)) (min x (N : ℝ)) := by
    funext x
    change max (-(N : ℝ)) (min (N : ℝ) x) = _
    rw [min_comm]
  rw [he]
  exact (LipschitzWith.id.min_const (N : ℝ)).const_max (-(N : ℝ))

private lemma compactODEClip_zero (N : ℝ≥0) : compactODEClip N 0 = 0 := by
  simp [compactODEClip,N.coe_nonneg]

private lemma compactODEClip_bound (N : ℝ≥0) (x : ℝ) : ‖compactODEClip N x‖ ≤ (N : ℝ) := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith [N.coe_nonneg]) (min_le_left _ _)⟩

private lemma compactODEClip_norm_le (N : ℝ≥0) (x : ℝ) : ‖compactODEClip N x‖ ≤ ‖x‖ := by
  simpa only [compactODEClip_zero,dist_zero_right,NNReal.coe_one,one_mul] using
    (compactODEClip_lipschitz N).dist_le_mul x 0

private lemma compactODEClip_eq (N : ℝ≥0) (x : ℝ) (hx : ‖x‖ ≤ (N : ℝ)) : compactODEClip N x = x := by
  have h := abs_le.mp (show |x| ≤ (N : ℝ) from hx)
  simp only [compactODEClip,min_eq_right h.2,max_eq_right h.1]

private def compactODEClipState (N : ℝ≥0) (y : ℝ × ℝ) : ℝ × ℝ :=
  (compactODEClip N y.1,compactODEClip N y.2)

private lemma compactODEClipState_lipschitz (N : ℝ≥0) : LipschitzWith 1 (compactODEClipState N) := by
  change LipschitzWith 1 (fun y : ℝ × ℝ => (compactODEClip N y.1,compactODEClip N y.2))
  simpa only [one_mul,max_self,Function.comp_def] using
    ((compactODEClip_lipschitz N).comp LipschitzWith.prod_fst).prodMk
      ((compactODEClip_lipschitz N).comp LipschitzWith.prod_snd)

private lemma compactODEClipState_bound (N : ℝ≥0) (y : ℝ × ℝ) : ‖compactODEClipState N y‖ ≤ (N : ℝ) :=
  max_le (compactODEClip_bound N _) (compactODEClip_bound N _)

private lemma compactODEClipState_norm_le (N : ℝ≥0) (y : ℝ × ℝ) : ‖compactODEClipState N y‖ ≤ ‖y‖ :=
  max_le_max (compactODEClip_norm_le N _) (compactODEClip_norm_le N _)

private lemma compactODEClipState_eq (N : ℝ≥0) (y : ℝ × ℝ) (hy : ‖y‖ ≤ (N : ℝ)) :
    compactODEClipState N y = y := by
  apply Prod.ext
  · exact compactODEClip_eq N _ ((le_max_left _ _).trans hy)
  · exact compactODEClip_eq N _ ((le_max_right _ _).trans hy)

/-- The genuine first-order flux system u′=p v, v′=q u−r. -/
def compactLinearFluxField (p q r : ℝ → ℝ) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (p t*y.2,q t*y.1-r t)

lemma compactLinearFluxField_lipschitz (p q r : ℝ → ℝ) (K : ℝ≥0) (t : ℝ)
    (hp : |p t| ≤ (K : ℝ)) (hq : |q t| ≤ (K : ℝ)) :
    LipschitzWith K (compactLinearFluxField p q r t) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  change max |p t*y.2-p t*z.2| |(q t*y.1-r t)-(q t*z.1-r t)| ≤
    (K : ℝ)*max |y.1-z.1| |y.2-z.2|
  have he : (q t*y.1-r t)-(q t*z.1-r t) = q t*(y.1-z.1) := by ring
  rw [he,← mul_sub,abs_mul,abs_mul]
  exact max_le
    (mul_le_mul hp (le_max_right _ _) (abs_nonneg _) K.coe_nonneg)
    (mul_le_mul hq (le_max_left _ _) (abs_nonneg _) K.coe_nonneg)

private lemma compactLinearFluxField_growth (p q r : ℝ → ℝ) (K : ℝ≥0) (t : ℝ)
    (hp : |p t| ≤ (K : ℝ)) (hq : |q t| ≤ (K : ℝ)) (hr : |r t| ≤ (K : ℝ))
    (y : ℝ × ℝ) : ‖compactLinearFluxField p q r t y‖ ≤ (K : ℝ)*‖y‖+(K : ℝ) := by
  change max |p t*y.2| |q t*y.1-r t| ≤ (K : ℝ)*max |y.1| |y.2|+(K : ℝ)
  apply max_le
  · rw [abs_mul]
    exact (mul_le_mul hp (le_max_right _ _) (abs_nonneg _) K.coe_nonneg).trans
      (le_add_of_nonneg_right K.coe_nonneg)
  · exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul hq (le_max_left _ _) (abs_nonneg _) K.coe_nonneg) hr)

/-- Actual compact coefficient continuity supplies a uniform state-Lipschitz
constant for the genuine, unclipped linear flux field. -/
theorem compactLinearFluxField_lipschitz_on_compact (p q r : ℝ → ℝ) (A C : ℝ)
    (hp : ContinuousOn p (Icc A C)) (hq : ContinuousOn q (Icc A C)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc A C, LipschitzWith K (compactLinearFluxField p q r t) := by
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc A C)).exists_bound_of_continuousOn (hp.prodMk hq)
  let K : ℝ≥0 := ⟨max D 0,le_max_right _ _⟩
  refine ⟨K,?_⟩
  intro t ht
  have hDt := hD t ht
  change max |p t| |q t| ≤ D at hDt
  exact compactLinearFluxField_lipschitz p q r K t
    (((le_max_left _ _).trans hDt).trans (le_max_left D 0))
    (((le_max_right _ _).trans hDt).trans (le_max_left D 0))

/-- Actual finite-segment existence for a linear flux system. The displayed
coefficient caps are a compactness datum, not an existence assumption. -/
theorem exists_compact_linear_flux_ivp_bounded (p q r : ℝ → ℝ) (A C : ℝ) (hAC : A < C)
    (hp : ContinuousOn p (Icc A C)) (hq : ContinuousOn q (Icc A C)) (hr : ContinuousOn r (Icc A C))
    (K : ℝ≥0) (hbound : ∀ t ∈ Icc A C, |p t| ≤ (K : ℝ) ∧ |q t| ≤ (K : ℝ) ∧ |r t| ≤ (K : ℝ))
    (y₀ : ℝ × ℝ) :
    ∃ Y : ℝ → ℝ × ℝ, Y A = y₀ ∧
      ∀ t ∈ Icc A C, HasDerivWithinAt Y (compactLinearFluxField p q r t (Y t)) (Icc A C) t := by
  let G := gronwallBound ‖y₀‖ (K : ℝ) (K : ℝ) (C-A)
  let N : ℝ≥0 := ⟨max G 0+1,by positivity⟩
  let L : ℝ≥0 := K*N+K
  let Δ : ℝ≥0 := ⟨C-A,sub_nonneg.mpr hAC.le⟩
  let radius : ℝ≥0 := L*Δ+1
  let t₀ : Icc A C := ⟨A,le_rfl,hAC.le⟩
  let V : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun t y => compactLinearFluxField p q r t (compactODEClipState N y)
  have hv : IsPicardLindelof V t₀ y₀ radius 0 L K := by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      have hLip : LipschitzWith K (V t) := by
        change LipschitzWith K (compactLinearFluxField p q r t ∘ compactODEClipState N)
        simpa only [mul_one] using (compactLinearFluxField_lipschitz p q r K t
          (hbound t ht).1 (hbound t ht).2.1).comp (compactODEClipState_lipschitz N)
      exact hLip.lipschitzOnWith
    · intro y _
      exact (hp.mul continuousOn_const).prodMk ((hq.mul continuousOn_const).sub hr)
    · intro t ht y _
      exact (compactLinearFluxField_growth p q r K t (hbound t ht).1 (hbound t ht).2.1
        (hbound t ht).2.2 _).trans (by
          change (K : ℝ)*‖compactODEClipState N y‖+(K : ℝ) ≤ (K : ℝ)*(N : ℝ)+(K : ℝ)
          nlinarith [compactODEClipState_bound N y,K.coe_nonneg])
    · change (L : ℝ)*max (C-A) (A-A) ≤ ((L*Δ+1 : ℝ≥0) : ℝ)-0
      simp only [sub_self,max_eq_left (sub_nonneg.mpr hAC.le),NNReal.coe_add,NNReal.coe_mul,NNReal.coe_one,sub_zero]
      change (L : ℝ)*(C-A) ≤ (L : ℝ)*(C-A)+1
      linarith
  obtain ⟨Y,hY0,hY⟩ := hv.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hYc : ContinuousOn Y (Icc A C) := HasDerivWithinAt.continuousOn hY
  have hYr (t) (ht : t ∈ Ico A C) : HasDerivWithinAt Y (V t (Y t)) (Ici t) t :=
    (hY t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have hGrowth (t) (ht : t ∈ Ico A C) : ‖V t (Y t)‖ ≤ (K : ℝ)*‖Y t‖+(K : ℝ) :=
    (compactLinearFluxField_growth p q r K t (hbound t ⟨ht.1,ht.2.le⟩).1
      (hbound t ⟨ht.1,ht.2.le⟩).2.1 (hbound t ⟨ht.1,ht.2.le⟩).2.2 _).trans
        (by nlinarith [compactODEClipState_norm_le N (Y t),K.coe_nonneg])
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hYc hYr
    (show ‖Y A‖ ≤ ‖y₀‖ by rw [show Y A = y₀ from hY0]) hGrowth
  have hinside (t) (ht : t ∈ Icc A C) : ‖Y t‖ ≤ (N : ℝ) := by
    have hg := (hG t ht).trans (gronwallBound_mono (norm_nonneg y₀) K.coe_nonneg K.coe_nonneg
      (show t-A ≤ C-A by linarith [ht.2]))
    exact hg.trans (by change G ≤ max G 0+1; linarith [le_max_left G 0])
  refine ⟨Y,hY0,?_⟩
  intro t ht
  simpa only [V,compactODEClipState_eq N _ (hinside t ht)] using hY t ht

/-- Continuous compact coefficients alone construct the full linear flux IVP;
every coefficient cap is derived from actual compactness. -/
theorem exists_compact_linear_flux_ivp (p q r : ℝ → ℝ) (A C : ℝ) (hAC : A < C)
    (hp : ContinuousOn p (Icc A C)) (hq : ContinuousOn q (Icc A C)) (hr : ContinuousOn r (Icc A C))
    (y₀ : ℝ × ℝ) :
    ∃ Y : ℝ → ℝ × ℝ, Y A = y₀ ∧
      ∀ t ∈ Icc A C, HasDerivWithinAt Y (compactLinearFluxField p q r t (Y t)) (Icc A C) t := by
  obtain ⟨P,hP⟩ := (isCompact_Icc : IsCompact (Icc A C)).exists_bound_of_continuousOn hp
  obtain ⟨Q,hQ⟩ := (isCompact_Icc : IsCompact (Icc A C)).exists_bound_of_continuousOn hq
  obtain ⟨R,hR⟩ := (isCompact_Icc : IsCompact (Icc A C)).exists_bound_of_continuousOn hr
  let K : ℝ≥0 := ⟨max P 0+max Q 0+max R 0+1,by positivity⟩
  have hPK : P ≤ (K : ℝ) := by
    change P ≤ max P 0+max Q 0+max R 0+1
    linarith [le_max_left P 0,le_max_right Q 0,le_max_right R 0]
  have hQK : Q ≤ (K : ℝ) := by
    change Q ≤ max P 0+max Q 0+max R 0+1
    linarith [le_max_right P 0,le_max_left Q 0,le_max_right R 0]
  have hRK : R ≤ (K : ℝ) := by
    change R ≤ max P 0+max Q 0+max R 0+1
    linarith [le_max_right P 0,le_max_right Q 0,le_max_left R 0]
  apply exists_compact_linear_flux_ivp_bounded p q r A C hAC hp hq hr K _ y₀
  intro t ht
  exact ⟨(hP t ht).trans hPK,(hQ t ht).trans hQK,(hR t ht).trans hRK⟩

end InterlacingDiffusions
