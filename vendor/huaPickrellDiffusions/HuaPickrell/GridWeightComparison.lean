module

public import HuaPickrell.GridKilling
import Mathlib.Tactic

/-! Finite-grid comparison for measurable positive finite kernel weights. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace HuaPickrell.GridWeightComparison

open InterlacingDiffusions

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [MeasurableSpace E]

/-- Terminal restriction commutes with a measurable kernel weighting. -/
theorem weightedKernel_restrict (K : Kernel E E) [IsSFiniteKernel K]
    (a : ℝ≥0∞) (w : E → ℝ≥0∞) (hw : Measurable w)
    {U : Set E} (hU : MeasurableSet U) :
    weightedKernel (K.restrict hU) a w w = (weightedKernel K a w w).restrict hU := by
  apply Kernel.ext
  intro x
  unfold weightedKernel
  rw [Kernel.restrict_apply,
    Kernel.withDensity_apply (K.restrict hU) (measurable_weight hw hw a),
    Kernel.withDensity_apply K (measurable_weight hw hw a),
    Kernel.restrict_apply]
  exact (restrict_withDensity hU _).symm

/-- Unit weighting fixes the identity kernel when the state weight is
strictly positive and finite. -/
theorem weightedKernel_id (w : E → ℝ≥0∞) (hw : Measurable w)
    (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞) :
    weightedKernel (Kernel.id : Kernel E E) 1 w w = Kernel.id := by
  apply Kernel.ext_fun
  intro x f hf
  rw [lintegral_weightedKernel _ _ hw hw _ hf,
    Kernel.lintegral_id' (by fun_prop), Kernel.lintegral_id' hf]
  rw [one_mul, ENNReal.div_self (hw0 x) (hwtop x), one_mul]

/-- Weight cancellation is exact along every finite surviving observation
grid. The time weight need not be finite. -/
theorem weighted_grid_eq (Q : Time → Kernel E E) [∀ h, IsSFiniteKernel (Q h)]
    (r : Time → ℝ≥0∞) (hr0 : r 0 = 1)
    (hradd : ∀ u v, r (u + v) = r u * r v)
    (w : E → ℝ≥0∞) (hw : Measurable w)
    (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞)
    {U : Set E} (hU : MeasurableSet U) (l : List Time) :
    weightedKernel (GridKilling.kernel Q hU l) (r l.sum) w w =
      GridKilling.kernel (fun h => weightedKernel (Q h) (r h) w w) hU l := by
  induction l with
  | nil => simpa only [List.sum_nil, hr0, GridKilling.kernel] using weightedKernel_id w hw hw0 hwtop
  | cons h l ih =>
    change weightedKernel ((GridKilling.kernel Q hU l).comp ((Q h).restrict hU))
      (r (h + l.sum)) w w =
        (GridKilling.kernel (fun h => weightedKernel (Q h) (r h) w w) hU l).comp
          ((weightedKernel (Q h) (r h) w w).restrict hU)
    rw [hradd, mul_comm (r h) (r l.sum),
      weightedKernel_comp ((Q h).restrict hU) (GridKilling.kernel Q hU l)
        (r h) (r l.sum) hw hw hw hw0 hwtop,
      ih, weightedKernel_restrict _ _ _ hw hU]

/-- Composition is monotone in both kernel measures, pointwise in the source. -/
theorem comp_mono (K K' L L' : Kernel E E)
    (hK : ∀ x, K x ≤ K' x) (hL : ∀ x, L x ≤ L' x) (x : E) :
    (L.comp K) x ≤ (L'.comp K') x := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Kernel.comp_apply' _ _ _ hA, Kernel.comp_apply' _ _ _ hA]
  exact (lintegral_mono fun y => hL y A).trans (lintegral_mono' (hK x) le_rfl)

/-- Pointwise one-step domination is preserved by the same surviving grid. -/
theorem grid_mono (Q P : Time → Kernel E E)
    (hQP : ∀ h x, Q h x ≤ P h x) {U : Set E} (hU : MeasurableSet U)
    (l : List Time) (x : E) :
    GridKilling.kernel Q hU l x ≤ GridKilling.kernel P hU l x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons h l ih =>
    apply comp_mono _ _ _ _ (fun y => ?_) ih x
    exact Measure.restrict_mono (Subset.refl U) (hQP h y)

/-- Abstract measurewise order of the actual finite surviving-grid kernels
under a positive finite Doob weight. -/
theorem weighted_grid_le (Q P : Time → Kernel E E) [∀ h, IsSFiniteKernel (Q h)]
    (r : Time → ℝ≥0∞) (hr0 : r 0 = 1)
    (hradd : ∀ u v, r (u + v) = r u * r v)
    (w : E → ℝ≥0∞) (hw : Measurable w)
    (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞)
    (hstep : ∀ h x, weightedKernel (Q h) (r h) w w x ≤ P h x)
    {U : Set E} (hU : MeasurableSet U) (l : List Time) (x : E) :
    weightedKernel (GridKilling.kernel Q hU l) (r l.sum) w w x ≤
      GridKilling.kernel P hU l x := by
  rw [weighted_grid_eq Q r hr0 hradd w hw hw0 hwtop hU l]
  exact grid_mono _ P hstep hU l x

/-- The corresponding lower bound for every nonnegative measurable payoff. -/
theorem lintegral_weighted_grid_le (Q P : Time → Kernel E E) [∀ h, IsSFiniteKernel (Q h)]
    (r : Time → ℝ≥0∞) (hr0 : r 0 = 1)
    (hradd : ∀ u v, r (u + v) = r u * r v)
    (w : E → ℝ≥0∞) (hw : Measurable w)
    (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞)
    (hstep : ∀ h x, weightedKernel (Q h) (r h) w w x ≤ P h x)
    {U : Set E} (hU : MeasurableSet U) (l : List Time) (x : E)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, (r l.sum * w y / w x) * f y ∂GridKilling.kernel Q hU l x) ≤
      ∫⁻ y, f y ∂GridKilling.kernel P hU l x := by
  rw [← lintegral_weightedKernel _ _ hw hw _ hf]
  exact lintegral_mono' (weighted_grid_le Q P r hr0 hradd w hw hw0 hwtop hstep hU l x) le_rfl

/-- A surviving grid is dominated by the unrestricted semigroup at its total time. -/
theorem grid_le_semigroup (P : MarkovSemigroup E) {U : Set E} (hU : MeasurableSet U)
    (l : List Time) (x : E) : GridKilling.kernel P.kernel hU l x ≤ P.kernel l.sum x := by
  induction l generalizing x with
  | nil => simp only [List.sum_nil, GridKilling.kernel, P.zero]; exact le_rfl
  | cons h l ih =>
    change ((GridKilling.kernel P.kernel hU l).comp ((P.kernel h).restrict hU)) x ≤
      P.kernel (h + l.sum) x
    rw [P.add]
    exact comp_mono _ _ _ _ (fun _ => Measure.restrict_le_self) ih x

/-- A one-step weighted domination gives the direct bound by a semigroup at
the total grid horizon. -/
theorem weighted_grid_le_semigroup (Q : Time → Kernel E E) [∀ h, IsSFiniteKernel (Q h)]
    (P : MarkovSemigroup E) (r : Time → ℝ≥0∞) (hr0 : r 0 = 1)
    (hradd : ∀ u v, r (u + v) = r u * r v)
    (w : E → ℝ≥0∞) (hw : Measurable w)
    (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞)
    (hstep : ∀ h x, weightedKernel (Q h) (r h) w w x ≤ P.kernel h x)
    {U : Set E} (hU : MeasurableSet U) (l : List Time) (x : E) :
    weightedKernel (GridKilling.kernel Q hU l) (r l.sum) w w x ≤ P.kernel l.sum x :=
  (weighted_grid_le Q P.kernel r hr0 hradd w hw hw0 hwtop hstep hU l x).trans
    (grid_le_semigroup P hU l x)

 theorem lintegral_weighted_grid_le_semigroup (Q : Time → Kernel E E)
    [∀ h, IsSFiniteKernel (Q h)] (P : MarkovSemigroup E)
    (r : Time → ℝ≥0∞) (hr0 : r 0 = 1) (hradd : ∀ u v, r (u + v) = r u * r v)
    (w : E → ℝ≥0∞) (hw : Measurable w)
    (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞)
    (hstep : ∀ h x, weightedKernel (Q h) (r h) w w x ≤ P.kernel h x)
    {U : Set E} (hU : MeasurableSet U) (l : List Time) (x : E)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, (r l.sum * w y / w x) * f y ∂GridKilling.kernel Q hU l x) ≤
      ∫⁻ y, f y ∂P.kernel l.sum x := by
  rw [← lintegral_weightedKernel _ _ hw hw _ hf]
  exact lintegral_mono'
    (weighted_grid_le_semigroup Q P r hr0 hradd w hw hw0 hwtop hstep hU l x) le_rfl

end HuaPickrell.GridWeightComparison
