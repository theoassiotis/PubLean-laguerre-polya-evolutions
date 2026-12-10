module

public import OrbitalBeta.Foundations.FiniteBottomSupport
public import OrbitalBeta.Foundations.SamplingKernel

/-! The measurable Dirichlet trace kernel and the precise one-step identity
equivalent to the finite bottom law. No one-step intertwining is assumed globally. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

theorem measurable_weightedTrace_joint (N : ℕ) :
    Measurable (fun p : Row N × (Fin N → ℝ) => weightedTrace p.1.val p.2) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact ((measurable_pi_apply i).comp measurable_snd).mul
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst))

def dirichletTraceKernel (t : PositiveTheta) (n : ℕ) : Kernel (Row (n+1)) ℝ :=
  samplingKernel (dirichletWeights (n+1) t).toProbabilityMeasure
    (fun p => weightedTrace p.1.val p.2) (measurable_weightedTrace_joint (n+1))

instance dirichletTraceKernel_isMarkov (t : PositiveTheta) (n : ℕ) :
    IsMarkovKernel (dirichletTraceKernel t n) := by
  unfold dirichletTraceKernel
  infer_instance

@[simp] theorem dirichletTraceKernel_apply (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) :
    dirichletTraceKernel t n b =
      Measure.map (weightedTrace b.val) (dirichletWeights (n+1) t) := rfl

/-- The exact all-rank bottom-law target reduces to a single family of one-step
Dirichlet trace identities. The first level is proved, rather than hypothesized. -/
theorem finiteBottomKernel_eq_dirichletTraceKernel_iff (t : PositiveTheta) :
    (∀ n, finiteBottomKernel (.finite t) n = dirichletTraceKernel t n) ↔
    (∀ n, dirichletTraceKernel t n ∘ₖ OrbitalBeta.dixonAnderson (.finite t) n =
      dirichletTraceKernel t (n+1)) := by
  constructor
  · intro h n
    rw [← h n, ← h (n+1), finiteBottomKernel_succ]
  · intro h n
    induction n with
    | zero =>
        ext b : 1
        exact finiteBottomKernel_zero_dirichlet t b
    | succ n ih =>
        rw [finiteBottomKernel_succ, ih, h n]

end OrbitalBeta.Foundations
