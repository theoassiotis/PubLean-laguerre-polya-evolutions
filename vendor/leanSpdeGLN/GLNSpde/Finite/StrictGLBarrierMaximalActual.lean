import GLNSpde.Finite.StrictGLBarrierMaximal
import GLNSpde.Finite.ClosedGLStrictSupport

/-! The exact finite GL nonnegative-barrier maximal bound used in the
natural-language nonintersection proof of Proposition 2.5. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ContDiff
namespace GLNSpde
open Draft LaguerreGeneral.Internal

/-- The finite strict GL maximal estimate, with the exact formal generator
hypothesis and the actual closed canonical finite GL path law. -/
theorem closedGLFiniteLaw_barrier_maximal (θ : ℝ) {n : ℕ} (x : StrictWPlus n)
    (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n, ContDiffAt ℝ ∞ F z)
    (hF0 : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n, 0 ≤ F z)
    (hL : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n,
      (∑ i, ((z i)^2 / 2 * vectorSecondPartial F i i z + glFiniteDrift θ z i * vectorPartial F i z)) ≤ 0)
    (T : Time) {r : ℝ} (hr : 0 < r) :
    r * (closedGLFiniteLaw θ x.val : Measure (Path (WPlus n))).real
      {p | ∃ t ≤ T, r ≤ F (p t).val} ≤ F x.val.val := by
  exact strictGL_barrier_maximal_of_strict_support θ x
    (closedGLFiniteLaw_strict_positive_everywhere θ x) F hF hF0 hL T hr

end GLNSpde
