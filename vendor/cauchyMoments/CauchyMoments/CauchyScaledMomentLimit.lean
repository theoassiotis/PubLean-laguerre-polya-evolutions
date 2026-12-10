module
public import CauchyMoments.CauchyDensityBound
public import CauchyMoments.CauchyDensityTailBound
public import CauchyMoments.Theorem61
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dominated convergence for the actual scaled positive-half-line moments. -/
public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CauchyMoments

@[expose] def cauchyMomentEnvelope (s y C D x : ℝ) : ℝ :=
  if x<1 then C*x^(y-2) else D*x^(y-2*s-2)

theorem integrableOn_cauchyMomentEnvelope (s y C D : ℝ) (hy : 1<y) (hys : y<2*s+1) :
    IntegrableOn (cauchyMomentEnvelope s y C D) (Ioi 0) := by
  have hi : IntegrableOn (fun x : ℝ => C*x^(y-2)) (Ioo 0 1) := ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mpr
    (show -1<y-2 by linarith)).const_mul C
  have ht : IntegrableOn (fun x : ℝ => D*x^(y-2*s-2)) (Ioi 1) := (integrableOn_Ioi_rpow_of_lt (show y-2*s-2< -1 by linarith)
    (by norm_num : (0:ℝ)<1)).const_mul D
  have hi' : IntegrableOn (cauchyMomentEnvelope s y C D) (Ioo 0 1) :=
    hi.congr_fun (fun x hx => by simp [cauchyMomentEnvelope,hx.2]) measurableSet_Ioo
  have ht' : IntegrableOn (cauchyMomentEnvelope s y C D) (Ici 1) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr ht).congr_fun
      (fun x hx => by simp [cauchyMomentEnvelope,not_lt.mpr hx]) measurableSet_Ici
  exact (hi'.union ht').mono_set (fun x hx => by
    by_cases h : x<1
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr (le_of_not_gt h))

theorem continuous_pseudoJacobiKernelDensity (s : ℝ) (N : ℕ) (hs : 0<s) :
    Continuous (pseudoJacobiKernelDensity s N hs) := by
  unfold pseudoJacobiKernelDensity cauchyWeight
  exact ((pseudoJacobiKernelPolynomial s N hs).continuous).mul ((continuous_const.add (continuous_id.pow 2)).rpow_const
    (fun x => Or.inl (ne_of_gt (by positivity : (0:ℝ)<1+x^2))))

theorem continuousOn_scaledCauchyMoment (s y : ℝ) (N : ℕ) (hs : 0<s) :
    ContinuousOn (fun x : ℝ => x^y*((N:ℝ)*pseudoJacobiKernelDensity s N hs ((N:ℝ)*x))) (Ioi 0) := by
  have hp : ContinuousOn (fun x : ℝ => x^y) (Ioi 0) :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl hx.ne')
  have hd : Continuous (fun x : ℝ => (N:ℝ)*pseudoJacobiKernelDensity s N hs ((N:ℝ)*x)) :=
    ((continuous_pseudoJacobiKernelDensity s N hs).comp (continuous_const.mul continuous_id)).const_mul _
  exact hp.mul hd.continuousOn

/-- A single envelope controls every actual finite scaled moment integrand. -/
theorem exists_cauchyMomentEnvelope (s y : ℝ) (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    ∃ bound : ℝ→ℝ,IntegrableOn bound (Ioi 0) ∧ ∀N : ℕ,∀x : ℝ,0<x→
      ‖x^y*(((N+1:ℕ):ℝ)*pseudoJacobiKernelDensity s (N+1) (by linarith) (((N+1:ℕ):ℝ)*x))‖≤bound x := by
  obtain ⟨D,hD,hDb⟩ := exists_scaled_cauchyDensity_tail_bound s (by linarith)
  refine ⟨cauchyMomentEnvelope s y (cauchyDensityBoundConstant s) D,
    integrableOn_cauchyMomentEnvelope s y _ _ hy hys,?_⟩
  intro N x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _)
    (mul_nonneg (by positivity) (pseudoJacobiKernelDensity_nonneg _ _ _ _)))]
  by_cases h : x<1
  · rw [cauchyMomentEnvelope,ite_eq_left h]
    calc
      _ ≤ x^y*(cauchyDensityBoundConstant s/x^2) :=
        mul_le_mul_of_nonneg_left (scaled_cauchyDensity_le_inv_sq s N hs x hx) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [Real.rpow_sub hx,Real.rpow_two];ring
  · rw [cauchyMomentEnvelope,ite_eq_right h]
    calc
      _ ≤ x^y*(D*x^(-2*s-2)) :=
        mul_le_mul_of_nonneg_left (hDb N x (le_of_not_gt h)) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [show y-2*s-2=y+(-2*s-2) by ring,Real.rpow_add hx];ring

/-- Actual scaled finite density moments converge on the full source strip;
all endpoint estimates and integrability are discharged internally. -/
theorem tendsto_scaledCauchyMoment_succ (s y : ℝ) (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ => ∫x : ℝ in Ioi 0,
      x^y*(((N+1:ℕ):ℝ)*pseudoJacobiKernelDensity s (N+1) (by linarith) (((N+1:ℕ):ℝ)*x)))
      atTop (𝓝 (∫x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)) := by
  obtain ⟨bound,hbi,hb⟩ := exists_cauchyMomentEnvelope s y hs hy hys
  apply tendsto_integral_of_dominated_convergence bound
  · intro N
    exact (continuousOn_scaledCauchyMoment s y (N+1) (by linarith)).aestronglyMeasurable measurableSet_Ioi
  · exact hbi
  · intro N
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact hb N x hx
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact (tendsto_scaledCauchyDensity s x hs hx |>.comp (tendsto_add_atTop_nat 1)).const_mul (x^y)

/-- Equation(46), as a limit of actual positive-half-line scaled intensities,
with the unshifted size N used in the paper. -/
theorem tendsto_scaledCauchyMoment (s y : ℝ) (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    Tendsto (fun N : ℕ => ∫x : ℝ in Ioi 0,
      x^y*((N:ℝ)*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x)))
      atTop (𝓝 (∫x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)) := by
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_scaledCauchyMoment_succ s y hs hy hys)

end CauchyMoments
end
