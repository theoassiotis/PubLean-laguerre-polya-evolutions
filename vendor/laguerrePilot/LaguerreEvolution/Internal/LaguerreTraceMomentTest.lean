module

public import LaguerreEvolution.Internal.LaguerreTraceAlgebra
public import LaguerreEvolution.Internal.VectorItoDerivatives
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! Literal smooth upper cutoff of trace powers, with actual jets through
the trace cap and derivative bounds on the whole nonnegative half-line. -/

@[expose] public section

open Set Filter
open scoped BigOperators NNReal Topology

namespace LaguerreGeneral.Internal

noncomputable def traceUpperSmoothCap (R s : ℝ) : ℝ :=
  s-(s-(R+1))*Real.smoothTransition (s-(R+1))

lemma traceUpperSmoothCap_contDiff (R : ℝ) : ContDiff ℝ 2 (traceUpperSmoothCap R) := by
  unfold traceUpperSmoothCap
  fun_prop

lemma traceUpperSmoothCap_eq_self (R s : ℝ) (hs : s ≤ R+1) : traceUpperSmoothCap R s=s := by
  rw [traceUpperSmoothCap,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs),mul_zero,sub_zero]

lemma traceUpperSmoothCap_eq_const (R s : ℝ) (hs : R+2 ≤ s) : traceUpperSmoothCap R s=R+1 := by
  rw [traceUpperSmoothCap,Real.smoothTransition.one_of_one_le (by linarith only [hs]),mul_one]
  ring

noncomputable def traceMomentScalar (R : ℝ) (k : ℕ) (s : ℝ) : ℝ := (traceUpperSmoothCap R s)^k

lemma traceMomentScalar_contDiff (R : ℝ) (k : ℕ) : ContDiff ℝ 2 (traceMomentScalar R k) :=
  (traceUpperSmoothCap_contDiff R).pow k

lemma traceMomentScalar_eventually_eq_pow (R : ℝ) (k : ℕ) (s : ℝ) (hs : s ≤ R) :
    traceMomentScalar R k =ᶠ[𝓝 s] (fun y => y^k) := by
  filter_upwards [eventually_lt_nhds (show s<R+1 by linarith only [hs])] with y hy
  exact congrArg (fun z : ℝ => z^k) (traceUpperSmoothCap_eq_self R y hy.le)

lemma traceMomentScalar_jets (R : ℝ) (k : ℕ) (s : ℝ) (hs : s ≤ R) :
    traceMomentScalar R k s=s^k ∧
      deriv (traceMomentScalar R k) s=(k : ℝ)*s^(k-1) ∧
      iteratedDeriv 2 (traceMomentScalar R k) s=(k.descFactorial 2 : ℝ)*s^(k-2) := by
  have he := traceMomentScalar_eventually_eq_pow R k s hs
  refine ⟨he.eq_of_nhds,?_,?_⟩
  · rw [he.deriv_eq,deriv_pow_field]
  · rw [he.iteratedDeriv_eq 2,iteratedDeriv_pow]

lemma traceMomentScalar_global_nonneg_derivative_bounds (R : ℝ) (_hR : 0 ≤ R) (k : ℕ) :
    ∃ C₁ C₂ : ℝ≥0,
      (∀ s,0 ≤ s → ‖deriv (traceMomentScalar R k) s‖ ≤ (C₁ : ℝ)) ∧
      (∀ s,0 ≤ s → ‖iteratedDeriv 2 (traceMomentScalar R k) s‖ ≤ (C₂ : ℝ)) := by
  have hc₁ : Continuous (deriv (traceMomentScalar R k)) := by
    simpa only [iteratedDeriv_one] using (traceMomentScalar_contDiff R k).continuous_iteratedDeriv 1 (by norm_num)
  have hc₂ : Continuous (iteratedDeriv 2 (traceMomentScalar R k)) :=
    (traceMomentScalar_contDiff R k).continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (R+3))).exists_bound_of_continuousOn hc₁.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (R+3))).exists_bound_of_continuousOn hc₂.continuousOn
  have he (s : ℝ) (hs : R+3 < s) : traceMomentScalar R k =ᶠ[𝓝 s] (fun _ => (R+1)^k) := by
    filter_upwards [eventually_gt_nhds (show R+2<s by linarith only [hs])] with y hy
    exact congrArg (fun z : ℝ => z^k) (traceUpperSmoothCap_eq_const R y hy.le)
  refine ⟨⟨|A|,abs_nonneg A⟩,⟨|D|,abs_nonneg D⟩,?_,?_⟩
  · intro s hs
    by_cases hh : s ≤ R+3
    · exact (hA s ⟨hs,hh⟩).trans (le_abs_self A)
    · rw [(he s (lt_of_not_ge hh)).deriv_eq,deriv_const,norm_zero]
      exact abs_nonneg _
  · intro s hs
    by_cases hh : s ≤ R+3
    · exact (hD s ⟨hs,hh⟩).trans (le_abs_self D)
    · rw [(he s (lt_of_not_ge hh)).iteratedDeriv_eq 2,iteratedDeriv_const]
      change ‖(0 : ℝ)‖ ≤ |D|
      simpa only [norm_zero] using (abs_nonneg D)

noncomputable def traceSumCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i,ContinuousLinearMap.proj i

lemma traceSumCLM_apply (n : ℕ) (z : Fin n → ℝ) : traceSumCLM n z=laguerreTrace n z := by
  simp only [traceSumCLM,sum_apply,ContinuousLinearMap.proj_apply,laguerreTrace]

lemma traceSumCLM_single (n : ℕ) (i : Fin n) : traceSumCLM n (Pi.single i (1 : ℝ))=1 := by
  rw [traceSumCLM_apply,laguerreTrace]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma scalar_trace_composition_hasFDerivAt (n : ℕ) (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (z : Fin n → ℝ) :
    HasFDerivAt (fun w => F (laguerreTrace n w))
      (deriv F (laguerreTrace n z) • traceSumCLM n) z := by
  have htr : HasFDerivAt (laguerreTrace n) (traceSumCLM n) z := by
    have he : (traceSumCLM n : (Fin n → ℝ) → ℝ)=laguerreTrace n := funext (traceSumCLM_apply n)
    rw [← he]
    exact (traceSumCLM n).hasFDerivAt
  have h := ((hF.differentiable (by norm_num)) (laguerreTrace n z)).hasDerivAt.comp_hasFDerivAt z
    htr
  simpa only [traceSumCLM_apply,Function.comp_def] using h

set_option backward.isDefEq.respectTransparency false in
lemma scalar_trace_composition_second_hasFDerivAt (n : ℕ) (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (z : Fin n → ℝ) :
    HasFDerivAt (fderiv ℝ (fun w => F (laguerreTrace n w)))
      ((iteratedDeriv 2 F (laguerreTrace n z) • traceSumCLM n).smulRight (traceSumCLM n)) z := by
  have hp : HasDerivAt (deriv F) (iteratedDeriv 2 F (laguerreTrace n z)) (laguerreTrace n z) := by
    rw [show (2 : ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact (hF.differentiable_deriv_two _).hasDerivAt
  have htr : HasFDerivAt (laguerreTrace n) (traceSumCLM n) z := by
    have he : (traceSumCLM n : (Fin n → ℝ) → ℝ)=laguerreTrace n := funext (traceSumCLM_apply n)
    rw [← he]
    exact (traceSumCLM n).hasFDerivAt
  have h := ((hp.comp_hasFDerivAt z htr).smul_const (traceSumCLM n))
  have he : fderiv ℝ (fun w => F (laguerreTrace n w))=
      fun w => deriv F (laguerreTrace n w) • traceSumCLM n := by
    funext w
    exact (scalar_trace_composition_hasFDerivAt n F hF w).fderiv
  rw [he]
  simpa only [traceSumCLM_apply,Function.comp_def] using h

lemma scalar_trace_composition_vector_jets (n : ℕ) (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (z : Fin n → ℝ) (i j : Fin n) :
    vectorPartial (fun w => F (laguerreTrace n w)) i z=deriv F (laguerreTrace n z) ∧
    vectorSecondPartial (fun w => F (laguerreTrace n w)) i j z=iteratedDeriv 2 F (laguerreTrace n z) := by
  constructor
  · unfold vectorPartial
    rw [(scalar_trace_composition_hasFDerivAt n F hF z).fderiv]
    simp only [smul_apply,traceSumCLM_single,smul_eq_mul,mul_one]
  · unfold vectorSecondPartial
    rw [(scalar_trace_composition_second_hasFDerivAt n F hF z).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply,smul_apply,traceSumCLM_single,smul_eq_mul,mul_one]

noncomputable def traceMomentTest (n : ℕ) (W : ℝ) (k : ℕ) (z : Fin n → ℝ) : ℝ :=
  traceMomentScalar W k (laguerreTrace n z)

lemma traceMomentTest_contDiff (n : ℕ) (W : ℝ) (k : ℕ) : ContDiff ℝ 2 (traceMomentTest n W k) := by
  have ht : ContDiff ℝ 2 (laguerreTrace n) := by
    have he : laguerreTrace n=(traceSumCLM n : (Fin n → ℝ) → ℝ) := (funext (traceSumCLM_apply n)).symm
    rw [he]
    exact (traceSumCLM n).contDiff
  exact (traceMomentScalar_contDiff W k).comp ht

lemma traceMomentTest_vector_jets (n : ℕ) (W : ℝ) (k : ℕ) (z : Fin n → ℝ) (i j : Fin n) :
    vectorPartial (traceMomentTest n W k) i z=deriv (traceMomentScalar W k) (laguerreTrace n z) ∧
    vectorSecondPartial (traceMomentTest n W k) i j z=iteratedDeriv 2 (traceMomentScalar W k) (laguerreTrace n z) :=
  scalar_trace_composition_vector_jets n _ (traceMomentScalar_contDiff W k) z i j

end LaguerreGeneral.Internal
