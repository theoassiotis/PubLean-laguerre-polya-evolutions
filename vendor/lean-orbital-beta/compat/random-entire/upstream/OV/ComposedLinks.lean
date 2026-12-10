module

public import OV.DixonAnderson
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Composed orbital links and coherent row laws

Assiotis–Najnudel, Definition 1.8 and the composition immediately following it.
`downLink θ hθ N K` is used for `K ≤ N`; outside that range it is the zero kernel.
The zeroth chamber is empty and adds a harmless terminal level.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace OV.Orbital

instance tupleZero_subsingleton : Subsingleton (Tuple 0) :=
  ⟨fun _ _ => Tuple.ext (funext (fun i => Fin.elim0 i))⟩

theorem tupleZero_probability_unique (μ ν : Measure (Tuple 0))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  by_cases h : s.Nonempty
  · have hs : s = Set.univ := Set.eq_univ_of_forall (fun a =>
      (Subsingleton.elim h.choose a) ▸ h.choose_spec)
    simp [hs]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

/-- The successive Dixon–Anderson links from level `N` down to `K`. -/
noncomputable def downLink (θ : ℝ) (hθ : 0 < θ) :
    (N K : ℕ) → Kernel (Tuple N) (Tuple K)
  | 0, 0 => Kernel.id
  | 0, _ + 1 => 0
  | N + 1, K => if h : K = N + 1 then h ▸ Kernel.id
      else downLink θ hθ N K ∘ₖ dixonAndersonKernel N θ hθ

@[simp] theorem downLink_self (θ : ℝ) (hθ : 0 < θ) (N : ℕ) :
    downLink θ hθ N N = Kernel.id := by
  cases N <;> simp [downLink]

theorem downLink_succ (θ : ℝ) (hθ : 0 < θ) {K N : ℕ} (h : K ≤ N) :
    downLink θ hθ (N + 1) K = downLink θ hθ N K ∘ₖ dixonAndersonKernel N θ hθ := by
  simp only [downLink, dite_eq_right (show K ≠ N + 1 by omega)]

theorem downLink_isMarkovKernel (θ : ℝ) (hθ : 0 < θ) (N K : ℕ) (h : K ≤ N) :
    IsMarkovKernel (downLink θ hθ N K) := by
  induction N with
  | zero => have : K = 0 := by omega
            subst K
            rw [downLink_self]
            infer_instance
  | succ N ih =>
    by_cases he : K = N + 1
    · subst K
      rw [downLink_self]
      infer_instance
    · rw [downLink_succ θ hθ (by omega : K ≤ N)]
      have := ih (by omega : K ≤ N)
      infer_instance

@[simp] theorem downLink_adjacent (θ : ℝ) (hθ : 0 < θ) (N : ℕ) :
    downLink θ hθ (N + 1) N = dixonAndersonKernel N θ hθ := by
  rw [downLink_succ θ hθ le_rfl, downLink_self, Kernel.id_comp]

/-- Chapman–Kolmogorov for the varying row spaces. -/
theorem downLink_comp (θ : ℝ) (hθ : 0 < θ) {K M N : ℕ}
    (hKM : K ≤ M) (hMN : M ≤ N) :
    downLink θ hθ M K ∘ₖ downLink θ hθ N M = downLink θ hθ N K := by
  induction N with
  | zero =>
    have : M = 0 := by omega
    subst M
    simp
  | succ N ih =>
    by_cases he : M = N + 1
    · subst M
      simp
    · have hm : M ≤ N := by omega
      rw [downLink_succ θ hθ hm, downLink_succ θ hθ (hKM.trans hm),
        ← Kernel.comp_assoc, ih hm]

/-- AN Definition 1.8, including the unique empty row. -/
def CoherentRows (θ : ℝ) (hθ : 0 < θ) (μ : (N : ℕ) → ProbabilityMeasure (Tuple N)) : Prop :=
  ∀ N, dixonAndersonKernel N θ hθ ∘ₘ (μ (N + 1) : Measure (Tuple (N + 1))) =
    (μ N : Measure (Tuple N))

/-- Adding the empty zeroth level imposes no extra coherence condition. -/
theorem coherentRows_iff_positive (θ : ℝ) (hθ : 0 < θ)
    (μ : (N : ℕ) → ProbabilityMeasure (Tuple N)) :
    CoherentRows θ hθ μ ↔ ∀ N, 0 < N →
      dixonAndersonKernel N θ hθ ∘ₘ (μ (N + 1) : Measure (Tuple (N + 1))) =
        (μ N : Measure (Tuple N)) := by
  constructor
  · intro hc N _
    exact hc N
  · intro hc N
    cases N with
    | zero => exact tupleZero_probability_unique _ _
    | succ N => exact hc _ (Nat.succ_pos N)

/-- One-step consistency implies consistency under every composed link. -/
theorem CoherentRows.downLink {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ)
    {K N : ℕ} (h : K ≤ N) :
    downLink θ hθ N K ∘ₘ (μ N : Measure (Tuple N)) = (μ K : Measure (Tuple K)) := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst K
    simp
  | succ N ih =>
    by_cases he : K = N + 1
    · subst K
      simp
    · rw [downLink_succ θ hθ (by omega : K ≤ N), ← Measure.comp_assoc, hc N,
        ih (by omega)]

end OV.Orbital
