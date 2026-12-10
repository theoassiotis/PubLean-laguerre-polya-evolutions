module

public import LaguerreEvolution.Internal.C2BoundedCutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! Literal smooth one-sided barriers for cube invariance. Their derivatives
vanish on the positive half-line; both derivatives are globally bounded. -/

@[expose] public section

open Set Filter
open scoped NNReal Topology

namespace LaguerreGeneral.Internal

noncomputable def lowerCubeBarrier (ε x : ℝ) : ℝ := Real.smoothTransition (-x / ε)

lemma lowerCubeBarrier_contDiff (ε : ℝ) : ContDiff ℝ 2 (lowerCubeBarrier ε) := by
  exact Real.smoothTransition.contDiff.comp (contDiff_id.neg.div_const ε)

lemma lowerCubeBarrier_range (ε x : ℝ) : lowerCubeBarrier ε x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma lowerCubeBarrier_zero (ε : ℝ) (hε : 0 < ε) (x : ℝ) (hx : 0 ≤ x) :
    lowerCubeBarrier ε x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hε.le)

lemma lowerCubeBarrier_one (ε : ℝ) (hε : 0 < ε) (x : ℝ) (hx : x ≤ -ε) :
    lowerCubeBarrier ε x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hε).mpr
  linarith only [hx]

lemma lowerCubeBarrier_deriv_nonpos (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    deriv (lowerCubeBarrier ε) x ≤ 0 := by
  have ha : Antitone (lowerCubeBarrier ε) := by
    intro u v huv
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (neg_le_neg huv) hε.le)
  exact ha.deriv_nonpos

lemma lowerCubeBarrier_flat_pos (ε : ℝ) (hε : 0 < ε) (x : ℝ) (hx : 0 < x) :
    deriv (lowerCubeBarrier ε) x = 0 ∧ iteratedDeriv 2 (lowerCubeBarrier ε) x = 0 := by
  have he : lowerCubeBarrier ε =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact lowerCubeBarrier_zero ε hε y hy.le
  constructor
  · simpa only [deriv_const] using he.deriv_eq
  · have ht (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [ht]
    have hzero : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
      funext y
      exact deriv_const y 0
    simpa only [hzero, deriv_const] using he.deriv.deriv_eq

lemma lowerCubeBarrier_deriv_zero_outside (ε : ℝ) (hε : 0 < ε) (x : ℝ)
    (hx : x ∉ Icc (-ε) 0) : deriv (lowerCubeBarrier ε) x = 0 := by
  by_cases hl : x < -ε
  · have he : lowerCubeBarrier ε =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds hl] with y hy
      exact lowerCubeBarrier_one ε hε y hy.le
    simpa only [deriv_const] using he.deriv_eq
  · have hp : 0 < x := by
      by_contra! hh
      exact hx ⟨le_of_not_gt hl, hh⟩
    exact (lowerCubeBarrier_flat_pos ε hε x hp).1

lemma lowerCubeBarrier_deriv_compactSupport (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (deriv (lowerCubeBarrier ε)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-ε) 0))
  intro x hx
  by_contra hn
  exact hx (lowerCubeBarrier_deriv_zero_outside ε hε x hn)

lemma lowerCubeBarrier_derivative_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ≥0, (∀ x, ‖deriv (lowerCubeBarrier ε) x‖ ≤ (C₁ : ℝ)) ∧
      ∀ x, ‖iteratedDeriv 2 (lowerCubeBarrier ε) x‖ ≤ (C₂ : ℝ) := by
  have hc := lowerCubeBarrier_contDiff ε
  have hd : Continuous (deriv (lowerCubeBarrier ε)) := by
    simpa only [iteratedDeriv_one] using hc.continuous_iteratedDeriv 1 (by norm_num)
  obtain ⟨C₁, hC₁⟩ := continuous_compactSupport_real_bound _ hd (lowerCubeBarrier_deriv_compactSupport ε hε)
  have ht (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hs : HasCompactSupport (iteratedDeriv 2 (lowerCubeBarrier ε)) := by
    rw [ht]
    exact (lowerCubeBarrier_deriv_compactSupport ε hε).deriv
  obtain ⟨C₂, hC₂⟩ := continuous_compactSupport_real_bound _ (hc.continuous_iteratedDeriv' 2) hs
  exact ⟨C₁, C₂, hC₁, hC₂⟩

end LaguerreGeneral.Internal
