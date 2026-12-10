module

public import OV.FiniteMarkov

/-!
# Coherent array laws and their row laws

AN Definition 1.6 is formulated on the existing `InterlacingArray` space, using
the proved finite orbital laws. Its row marginals satisfy Definition 1.8.
The construction of the unique infinite law from a coherent sequence is proved
in `OV.InfiniteOrbital`, using Kolmogorov extension; it is not assumed here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OV.Orbital
namespace Rows

/-- The finite restriction of an infinite interlacing array. -/
def ofArray : (N : ℕ) → InterlacingArray → Rows N
  | 0 => fun a => a.row 0
  | N + 1 => fun a => (a.row (N + 1), ofArray N a)

theorem measurable_ofArray (N : ℕ) : Measurable (ofArray N) := by
  induction N with
  | zero => exact InterlacingArray.measurable_row 0
  | succ N ih => exact (InterlacingArray.measurable_row (N + 1)).prodMk ih

@[simp] theorem top_ofArray (N : ℕ) (a : InterlacingArray) : top N (ofArray N a) = a.row N := by
  cases N <;> rfl

theorem restrict_ofArray {K N : ℕ} (h : K ≤ N) (a : InterlacingArray) :
    restrict N K h (ofArray N a) = ofArray K a := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst K
    rfl
  | succ N ih =>
    by_cases he : K = N + 1
    · subst K
      rw [restrict_self]
      rfl
    · rw [restrict_succ (by omega : K ≤ N)]
      exact ih (by omega)

@[simp] theorem row_ofArray {K N : ℕ} (h : K ≤ N) (a : InterlacingArray) :
    row K h (ofArray N a) = a.row K := by
  rw [row, Function.comp_apply, restrict_ofArray, top_ofArray]

theorem ofArray_interlacing (N : ℕ) (a : InterlacingArray) : Interlacing N (ofArray N a) := by
  induction N with
  | zero => trivial
  | succ N ih =>
    change Interlaces (top N (ofArray N a)) (a.row (N + 1)) ∧ Interlacing N (ofArray N a)
    rw [top_ofArray]
    exact ⟨a.interlaces N, ih⟩

end Rows

/-- The probability law of the raw `N`th row. -/
noncomputable def rowLaw (M : ProbabilityMeasure InterlacingArray) (N : ℕ) :
    ProbabilityMeasure (Tuple N) := M.map (fun a => a.row N)

/-- AN Definition 1.6: each finite restriction has the orbital factorisation (4). -/
def CoherentArrayLaw (θ : ℝ) (hθ : 0 < θ) (M : ProbabilityMeasure InterlacingArray) : Prop :=
  ∀ N, (M : Measure InterlacingArray).map (Rows.ofArray N) =
    finiteLaw θ hθ N (rowLaw M N)

theorem coherentArrayLaw_iff_positive (θ : ℝ) (hθ : 0 < θ)
    (M : ProbabilityMeasure InterlacingArray) :
    CoherentArrayLaw θ hθ M ↔ ∀ N, 0 < N →
      (M : Measure InterlacingArray).map (Rows.ofArray N) =
        finiteLaw θ hθ N (rowLaw M N) := by
  constructor
  · intro hc N _
    exact hc N
  · intro hc N
    cases N with
    | zero => simp [finiteLaw, orbitalKernel, rowLaw, Rows.ofArray]
    | succ N => exact hc _ (Nat.succ_pos N)

/-- Coherent arrays have coherent row marginals, AN (7). -/
theorem CoherentArrayLaw.coherentRows {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hc : CoherentArrayLaw θ hθ M) :
    CoherentRows θ hθ (rowLaw M) := by
  intro N
  have he := congrArg (fun ν : Measure (Rows (N + 1)) => ν.map (Rows.row N (Nat.le_succ N)))
    (hc (N + 1))
  rw [Measure.map_map (Rows.measurable_row N (Nat.le_succ N)) (Rows.measurable_ofArray _)] at he
  have hf : Rows.row N (Nat.le_succ N) ∘ Rows.ofArray (N + 1) =
      fun a : InterlacingArray => a.row N := by
    funext a
    exact Rows.row_ofArray _ a
  rw [hf, finiteLaw, Measure.map_comp _ _ (Rows.measurable_row N (Nat.le_succ N)),
    orbitalKernel_row, downLink_adjacent] at he
  exact he.symm

/-- Coherent array row marginals are consistent under every composed link. -/
theorem CoherentArrayLaw.downLink {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hc : CoherentArrayLaw θ hθ M)
    {K N : ℕ} (h : K ≤ N) :
    downLink θ hθ N K ∘ₘ (rowLaw M N : Measure (Tuple N)) =
      (rowLaw M K : Measure (Tuple K)) := hc.coherentRows.downLink h

/-- Finite-tail test-function identity on the infinite array space.
Only the displayed finite block of higher rows is used here. -/
theorem CoherentArrayLaw.finite_tail_lintegral {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hc : CoherentArrayLaw θ hθ M)
    (K d : ℕ) {f : TailRows K d × Tuple K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f (Rows.tail K d (Rows.ofArray (K + (d + 1)) a), a.row K) ∂(M : Measure _) =
      ∫⁻ a, ∫⁻ x, f (Rows.tail K d (Rows.ofArray (K + (d + 1)) a), x)
        ∂dixonAndersonKernel K θ hθ (a.row (K + 1)) ∂(M : Measure _) := by
  have := tailTransition_isMarkovKernel θ hθ K d
  have hl := hf.comp ((Rows.measurable_tail K d).prodMk (Rows.measurable_below K d))
  have hr := (hf.lintegral_kernel_prod_right' (κ := tailTransition θ hθ K d)).comp
    (Rows.measurable_tail K d)
  have he := finiteLaw_tail_lintegral θ hθ K d (rowLaw M (K + (d + 1))) hf
  erw [← hc _, lintegral_map hl (Rows.measurable_ofArray _),
    lintegral_map hr (Rows.measurable_ofArray _)] at he
  have hb (a : InterlacingArray) :
      Rows.below K d (Rows.ofArray (K + (d + 1)) a) = a.row K := by
    rw [Rows.below_eq_row, Rows.row_ofArray]
  have ht (a : InterlacingArray) :
      TailRows.bottom K d (Rows.tail K d (Rows.ofArray (K + (d + 1)) a)) = a.row (K + 1) := by
    have := congrFun (Rows.bottom_tail_eq_row K d) (Rows.ofArray (K + (d + 1)) a)
    simpa using this
  simpa only [Function.comp_apply, hb, tailTransition, Kernel.comap_apply, ht] using he

end OV.Orbital
