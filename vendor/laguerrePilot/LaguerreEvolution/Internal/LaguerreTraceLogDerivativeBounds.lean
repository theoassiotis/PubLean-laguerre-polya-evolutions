module

public import LaguerreEvolution.Internal.JacobiLogVandermondeDifferentials
import Mathlib.Tactic

/-! Actual global derivative caps for the existing smooth pair-log test.
These caps allow its Itô formula on regularized Laguerre solutions without
assuming that the entire unstopped process lies in a fixed compact set. -/

public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma smoothLogGap_global_derivative_bounds (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ C₂ : ℝ≥0, (∀ x, ‖deriv (jacobiSmoothLogGap δ) x‖ ≤ (C₁ : ℝ)) ∧
      (∀ x, ‖iteratedDeriv 2 (jacobiSmoothLogGap δ) x‖ ≤ (C₂ : ℝ)) := by
  have hc₁ : Continuous (deriv (jacobiSmoothLogGap δ)) := by
    simpa only [iteratedDeriv_one] using
      (jacobiSmoothLogGap_contDiff δ hδ).continuous_iteratedDeriv 1 (by norm_num)
  have hc₂ : Continuous (iteratedDeriv 2 (jacobiSmoothLogGap δ)) :=
    (jacobiSmoothLogGap_contDiff δ hδ).continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact (Icc (-δ) δ)).exists_bound_of_continuousOn hc₁.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (-δ) δ)).exists_bound_of_continuousOn hc₂.continuousOn
  refine ⟨⟨|A|+1/δ,by positivity⟩,⟨|D|+1/δ^2,by positivity⟩,?_,?_⟩
  · intro x
    change ‖deriv (jacobiSmoothLogGap δ) x‖ ≤ |A|+1/δ
    by_cases hx : |x| ≤ δ
    · exact (hA x (abs_le.mp hx)).trans (le_add_of_le_of_nonneg (le_abs_self A) (by positivity))
    · have hlarge : δ ≤ |x| := (le_of_not_ge hx)
      rw [(jacobiSmoothLogGap_log_jets δ hδ x hlarge).2.1,Real.norm_eq_abs,abs_div,abs_one]
      exact (one_div_le_one_div_of_le hδ hlarge).trans (le_add_of_nonneg_left (abs_nonneg A))
  · intro x
    change ‖iteratedDeriv 2 (jacobiSmoothLogGap δ) x‖ ≤ |D|+1/δ^2
    by_cases hx : |x| ≤ δ
    · exact (hD x (abs_le.mp hx)).trans (le_add_of_le_of_nonneg (le_abs_self D) (by positivity))
    · have hlarge : δ ≤ |x| := le_of_not_ge hx
      rw [(jacobiSmoothLogGap_log_jets δ hδ x hlarge).2.2,norm_neg,Real.norm_eq_abs,abs_div,abs_one,abs_sq]
      have hs : δ^2 ≤ x^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ hδ.le (abs_nonneg x)).mpr hlarge
      exact (one_div_le_one_div_of_le (sq_pos_of_pos hδ) hs).trans (le_add_of_nonneg_left (abs_nonneg D))

lemma smoothLogV_vectorSecondPartial_formula (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (k l : Fin n) :
    vectorSecondPartial (jacobiSmoothLogVandermonde n δ) k l z=
      (1/2)*∑ i,∑ j ∈ Finset.univ.erase i,iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i-z j)*
        ((Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j)*
        ((Pi.single l (1 : ℝ) : Fin n → ℝ) i-(Pi.single l (1 : ℝ) : Fin n → ℝ) j) := by
  unfold vectorSecondPartial
  rw [(jacobiSmoothLogVandermonde_fderiv_hasFDerivAt n δ hδ z).fderiv]
  simp only [smul_apply,sum_apply,ContinuousLinearMap.smulRight_apply,
    sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]

lemma half_pair_sum_norm_bound (n : ℕ) (a : ℝ) (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, ‖f i j‖ ≤ a) :
    ‖(1/2 : ℝ)*∑ i,∑ j ∈ Finset.univ.erase i,f i j‖ ≤ (n : ℝ)^2*a := by
  have hr (i : Fin n) : ‖∑ j ∈ Finset.univ.erase i,f i j‖ ≤ (n : ℝ)*a := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i,‖f i j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n,‖f i j‖ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun j _ _ => norm_nonneg _)
      _ ≤ ∑ _j : Fin n,a := Finset.sum_le_sum fun j _ => hf i j
      _ = _ := by simp
  have hs : ‖∑ i,∑ j ∈ Finset.univ.erase i,f i j‖ ≤ (n : ℝ)^2*a := by
    calc
      _ ≤ ∑ i,‖∑ j ∈ Finset.univ.erase i,f i j‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n,(n : ℝ)*a := Finset.sum_le_sum fun i _ => hr i
      _ = _ := by simp; ring
  rw [norm_mul]
  have hh : ‖(1/2 : ℝ)‖=1/2 := by norm_num
  rw [hh]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2 : ℝ) ≤ 1)).trans hs

lemma smoothLogV_global_derivative_bounds (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ C₂ : ℝ≥0,
      (∀ z i, ‖vectorPartial (jacobiSmoothLogVandermonde n δ) i z‖ ≤ (C₁ : ℝ)) ∧
      (∀ z i j, ‖vectorSecondPartial (jacobiSmoothLogVandermonde n δ) i j z‖ ≤ (C₂ : ℝ)) := by
  obtain ⟨A,D,hA,hD⟩ := smoothLogGap_global_derivative_bounds δ hδ
  have hsingle (k i j : Fin n) :
      ‖(Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j‖ ≤ 2 := by
    by_cases hki : i=k <;> by_cases hkj : j=k <;> simp [hki,hkj]
  refine ⟨⟨(n : ℝ)^2*(2*A),by positivity⟩,⟨(n : ℝ)^2*(4*D),by positivity⟩,?_,?_⟩
  · intro z k
    rw [jacobiSmoothLogVandermonde_vectorPartial_formula n δ hδ z k]
    apply half_pair_sum_norm_bound n (2*A)
    intro i j
    rw [norm_mul]
    exact (mul_le_mul (hA _) (hsingle k i j) (norm_nonneg _) A.coe_nonneg).trans_eq (by ring)
  · intro z k l
    rw [smoothLogV_vectorSecondPartial_formula n δ hδ z k l]
    apply half_pair_sum_norm_bound n (4*D)
    intro i j
    rw [norm_mul,norm_mul]
    have h₁ := mul_le_mul (hD (z i-z j)) (hsingle k i j) (norm_nonneg _) D.coe_nonneg
    exact (mul_le_mul h₁ (hsingle l i j) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end LaguerreGeneral.Internal
