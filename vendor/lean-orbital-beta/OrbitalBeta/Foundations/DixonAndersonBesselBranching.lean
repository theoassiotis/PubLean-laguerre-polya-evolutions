module

public import OrbitalBeta.Foundations.DixonAndersonSymmetricTaylorBranching
public import OrbitalBeta.Foundations.SymmetricDunklTaylorIntegral

/-! Actual Dixon--Anderson branching for the constructed symmetric entire
kernel, with real spectrum extended by an exact zero. Signed weak rows and
collisions are included. This is not yet the full orbital representation. -/
@[expose] public section
noncomputable section
open MvPolynomial MeasureTheory
namespace OrbitalBeta.Foundations
open Draft

theorem aeval_ofReal_eq_ofReal_eval {σ : Type*}
    (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    aeval (fun i => (x i : ℂ)) p = (eval x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, Complex.ofReal_add]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, Complex.ofReal_mul]

theorem integral_symmetricDunklTaylorSum_actualWeightedRootKernel
    (t : PositiveTheta) (N : ℕ) (a : Fin N → ℝ) (b : Row (N+1)) :
    (∫ y : Row N, symmetricDunklTaylorSum t.val t.property.le a
      (fun i => (y.val i : ℂ))
      ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) =
      symmetricDunklTaylorSum t.val t.property.le (Fin.lastCases 0 a)
        (fun i => (b.val i : ℂ)) := by
  let μ := weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b
  have hz : Measurable (fun y : Row N => fun i => (y.val i : ℂ)) := by
    apply Measurable.of_eval
    intro i
    exact Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  have hbnd : ∀ᵐ y : Row N ∂μ, ∀ i, ‖(y.val i : ℂ)‖ ≤ ‖b.val‖ := by
    filter_upwards [weightedRootKernel_ae_interlaces N (OrbitalBeta.weightedRootExistence N) (.finite t) b] with y hy
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    have hl : |b.val i.succ| ≤ ‖b.val‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm b.val i.succ
    have hu : |b.val i.castSucc| ≤ ‖b.val‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm b.val i.castSucc
    exact ⟨(abs_le.mp hl).1.trans (hy i).1, (hy i).2.trans (abs_le.mp hu).2⟩
  have hi := hasSum_integral_symmetricDunklHomogeneousTaylor t.val t.property.le a μ
    (fun y : Row N => fun i => (y.val i : ℂ)) hz ‖b.val‖ (norm_nonneg _) hbnd
  have hc (n : ℕ) :
      (∫ y : Row N, aeval (fun i => (y.val i : ℂ))
        (symmetricDunklHomogeneousTaylor t.val t.property.le a n) ∂μ) =
        aeval (fun i => (b.val i : ℂ))
          (symmetricDunklHomogeneousTaylor t.val t.property.le (Fin.lastCases 0 a) n) := by
    simp_rw [aeval_ofReal_eq_ofReal_eval]
    rw [integral_complex_ofReal]
    exact congrArg (fun r : ℝ => (r : ℂ))
      (integral_symmetricDunklHomogeneousTaylor_actualWeightedRootKernel t N a n b)
  apply hi.unique
  have hr := hasSum_aeval_symmetricDunklHomogeneousTaylor t.val t.property.le
    (Fin.lastCases 0 a) (fun i => (b.val i : ℂ))
  convert hr using 1
  funext n
  exact hc n

theorem integral_symmetricDunklTaylorSum_dixonAnderson
    (t : PositiveTheta) (r : ℕ) (a : Fin (r+1) → ℝ) (b : Row (r+2)) :
    (∫ y : Row (r+1), symmetricDunklTaylorSum t.val t.property.le a
      (fun i => (y.val i : ℂ)) ∂OrbitalBeta.dixonAnderson (.finite t) r b) =
      symmetricDunklTaylorSum t.val t.property.le (Fin.lastCases 0 a)
        (fun i => (b.val i : ℂ)) :=
  integral_symmetricDunklTaylorSum_actualWeightedRootKernel t (r+1) a b

end OrbitalBeta.Foundations
