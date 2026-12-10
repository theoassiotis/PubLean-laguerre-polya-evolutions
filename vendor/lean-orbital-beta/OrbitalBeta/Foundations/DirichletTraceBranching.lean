module

public import OrbitalBeta.Foundations.DirichletTraceCoherence
public import OrbitalBeta.Foundations.DirichletDuality
public import OrbitalBeta.Foundations.GeneralizedStieltjesUniqueness

/-! All-rank Dirichlet trace coherence through the actual Dixon--Anderson
links. Euler duality supplies the transform identity, and bounded support
supplies uniqueness for the positive order `(n+1)*theta`. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

theorem integral_rpow_rowPolynomial_eval_eq_trace (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) {z : ℝ} (hz : b.val 0 < z) :
    (∫ a, ((rowPolynomial a).eval z)^(-t.val)
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      ∫ w, (z-weightedTrace b.val w)^(-(((n+1:ℕ):ℝ)*t.val))
        ∂dirichletWeights (n+2) t := by
  rw [integral_rpow_rowPolynomial_eval_dixonAnderson,
    integral_rpow_deletionPolynomial_eval t n b hz]
  have hc (i : Fin (n+2)) : 0 < z-b.val i :=
    sub_pos.mpr ((b.property (Fin.zero_le i)).trans_lt hz)
  rw [← Real.finsetProd_rpow Finset.univ (fun i => z-b.val i)
    (fun i _ => (hc i).le) (-t.val)]
  have h := integral_dirichletWeights_resolvent_duality (by omega : 0 < n+2)
    t b.val z (fun i => sub_pos.mp (hc i))
  have ha : ((n+2:ℕ):ℝ)*t.val-t.val = ((n+1:ℕ):ℝ)*t.val := by
    push_cast
    ring
  rw [ha] at h
  exact h

/-- Generalized Stieltjes transforms agree at every real point above the
largest upper entry. This includes every collision stratum. -/
theorem integral_rpow_sub_dirichletTraceKernel_branching (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) {z : ℝ} (hz : b.val 0 < z) :
    (∫ x, (z-x)^(-(((n+1:ℕ):ℝ)*t.val))
      ∂(dirichletTraceKernel t n ∘ₖ OrbitalBeta.dixonAnderson (.finite t) n) b) =
      ∫ x, (z-x)^(-(((n+1:ℕ):ℝ)*t.val)) ∂dirichletTraceKernel t (n+1) b := by
  rw [integral_rpow_sub_dirichletTraceKernel_comp t n b hz]
  have he : (∫ a, ∫ w, (z-weightedTrace a.val w)^(-(((n+1:ℕ):ℝ)*t.val))
      ∂dirichletWeights (n+1) t ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      ∫ a, ((rowPolynomial a).eval z)^(-t.val)
        ∂OrbitalBeta.dixonAnderson (.finite t) n b := by
    apply integral_congr_ae
    filter_upwards [((OrbitalBeta.dixonAnderson_spec (.finite t)).2 n b).1] with a ha
    have hza (i : Fin (n+1)) : a.val i < z :=
      (interlaces_entry_mem_Icc ha i).2.trans_lt hz
    rw [integral_sub_weightedTrace_rpow_total (Nat.succ_pos n) t a.val z hza,
      rowPolynomial_eval]
    exact Real.finsetProd_rpow Finset.univ (fun i => z-a.val i)
      (fun i _ => (sub_pos.mpr (hza i)).le) (-t.val)
  rw [he, integral_rpow_rowPolynomial_eval_eq_trace t n b hz,
    dirichletTraceKernel_apply]
  exact (integral_map (measurable_weightedTrace b.val).aemeasurable
    ((measurable_real_rpow_const (-(((n+1:ℕ):ℝ)*t.val))).comp
      (show Measurable (fun x : ℝ => z-x) from measurable_const.sub measurable_id)).aestronglyMeasurable).symm

/-- Actual Dirichlet trace laws are coherent under every positive-theta
Dixon--Anderson link, for arbitrary weak decreasing real upper rows. -/
theorem dirichletTraceKernel_comp_dixonAnderson (t : PositiveTheta) (n : ℕ) :
    dirichletTraceKernel t n ∘ₖ OrbitalBeta.dixonAnderson (.finite t) n =
      dirichletTraceKernel t (n+1) := by
  ext b : 1
  apply probabilityMeasure_eq_of_Icc_generalizedStieltjes
    (dirichletTraceKernel_comp_ae_mem_Icc t n b) (dirichletTrace_ae_mem_Icc t (n+1) b)
    (mul_pos (by positivity : 0 < ((n+1:ℕ):ℝ)) t.property)
  filter_upwards [eventually_gt_atTop (b.val 0)] with z hz
  exact integral_rpow_sub_dirichletTraceKernel_branching t n b hz

/-- Proposition5.1: the actual finite bottom entry has the Dirichlet trace law.
The number of weights is exactly the upper-row length, including rank one. -/
theorem finiteBottomKernel_dirichlet (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) :
    finiteBottomKernel (.finite t) n b =
      Measure.map (weightedTrace b.val) (dirichletWeights (n+1) t) := by
  have h := (finiteBottomKernel_eq_dirichletTraceKernel_iff t).mpr
    (dirichletTraceKernel_comp_dixonAnderson t)
  exact congrArg (fun κ : Kernel (Row (n+1)) ℝ => κ b) (h n)

end OrbitalBeta.Foundations
