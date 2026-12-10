import ISDE.Intertwiners.FellerDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Feller part of the boundary construction in Theorem 2.6 of
arXiv:2408.00717v2, using the dense span of link functions from Lemma 2.4. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology ZeroAtInfty

namespace ISDE.ProbabilityBoundary

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
  [∀ n, TopologicalSpace (E n)] [∀ n, OpensMeasurableSpace (E n)]
  {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [OpensMeasurableSpace S]
  {L : ∀ n, Kernel (E (n + 1)) (E n)} (B : ProbabilityBoundary L S)

noncomputable def linkOperator (hL : ∀ n, PreservesC0 (B.link n)) (n : ℕ) :
    C₀(E n, ℝ) →L[ℝ] C₀(S, ℝ) :=
  letI := B.link_markov n
  c0Kernel (B.link n) (hL n)

@[simp]
theorem linkOperator_apply (hL : ∀ n, PreservesC0 (B.link n)) (n : ℕ)
    (f : C₀(E n, ℝ)) (x : S) :
    B.linkOperator hL n f x = ∫ y, f y ∂B.link n x := by
  letI := B.link_markov n
  exact c0Kernel_apply _ _ _ _

/-- The individual link functions of Lemma 2.4 whose span is dense. -/
def linkTests (hL : ∀ n, PreservesC0 (B.link n)) : Set C₀(S, ℝ) :=
  {f | ∃ (n : ℕ) (g : C₀(E n, ℝ)), f = B.linkOperator hL n g}

variable {B}
variable {P : ∀ n, MarkovSemigroup (E n)}
variable (hP : ∀ n t, L n ∘ₖ (P (n + 1)).kernel t = (P n).kernel t ∘ₖ L n)
variable (hF : ∀ n, IsFeller (P n)) (hL : ∀ n, PreservesC0 (B.link n))

/-- On a linked test the boundary operator is forced by the finite
semigroup. This lemma precedes the extension to all (C_0) tests. -/
theorem boundary_integral_link (t : Time) (n : ℕ) (g : C₀(E n, ℝ)) (x : S) :
    (∫ y, B.linkOperator hL n g y ∂(B.boundaryMarkovSemigroup P hP).kernel t x) =
      B.linkOperator hL n ((hF n).operator t g) x := by
  let Q := B.boundaryMarkovSemigroup P hP
  letI := Q.markov t
  letI := B.link_markov n
  letI := (P n).markov t
  simp only [linkOperator_apply, IsFeller.operator_apply]
  have hl := Kernel.integral_comp (κ := Q.kernel t) (η := B.link n) (a := x)
    (f := fun y => g y) (g.toBCF.integrable (μ := (B.link n ∘ₖ Q.kernel t) x))
  have hr := Kernel.integral_comp (κ := B.link n) (η := (P n).kernel t) (a := x)
    (f := fun y => g y) (g.toBCF.integrable (μ := ((P n).kernel t ∘ₖ B.link n) x))
  exact hl.symm.trans ((by rw [B.boundaryMarkovSemigroup_intertwines P hP t n] :
    (∫ y, g y ∂(B.link n ∘ₖ Q.kernel t) x) =
      ∫ y, g y ∂((P n).kernel t ∘ₖ B.link n) x).trans hr)

include hF in
private theorem tendsto_boundary_integral_link (n : ℕ) (g : C₀(E n, ℝ)) (x : S) :
    Tendsto (fun t => ∫ y, B.linkOperator hL n g y ∂(B.boundaryMarkovSemigroup P hP).kernel t x)
      (𝓝 0) (𝓝 (B.linkOperator hL n g x)) := by
  letI := B.link_markov n
  simp_rw [boundary_integral_link hP hF hL]
  simp only [linkOperator_apply]
  refine tendsto_integral_filter_of_dominated_convergence (μ := B.link n x)
    (l := 𝓝 (0 : Time))
    (F := fun t y => (hF n).operator t g y) (f := fun y => g y)
    (fun _ => ‖g‖) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun t =>
      ((hF n).operator t g).continuous.measurable.aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    letI := (P n).markov t
    exact Eventually.of_forall fun y => by
      rw [IsFeller.operator_apply]
      exact g.toBCF.norm_integral_le_norm ((P n).kernel t y)
  · exact Eventually.of_forall fun y => by
      simpa only [IsFeller.operator_apply] using (hF n).2 g y

/-- The Feller conclusion of Theorem 2.6, with the density conclusion of
Lemma 2.4 as an explicit input. -/
theorem boundaryMarkovSemigroup_isFeller_of_dense
    (hF : ∀ n, IsFeller (P n))
    (hdense : Dense (Submodule.span ℝ (B.linkTests hL) : Set C₀(S, ℝ))) :
    IsFeller (B.boundaryMarkovSemigroup P hP) := by
  let Q := B.boundaryMarkovSemigroup P hP
  let D := Submodule.span ℝ (B.linkTests hL)
  apply isFeller_of_dense Q D hdense
  · intro t
    letI := Q.markov t
    apply preservesC0_of_dense (Q.kernel t) D hdense
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, g, rfl⟩ := hf
      exact ⟨B.linkOperator hL n ((hF n).operator t g),
        fun x => (boundary_integral_link hP hF hL t n g x).symm⟩
    | zero => exact ⟨0, fun _ => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨u, hu⟩ := hf
      obtain ⟨v, hv⟩ := hg
      refine ⟨u + v, fun x => ?_⟩
      rw [ZeroAtInftyContinuousMap.add_apply, hu, hv]
      exact (integral_add (f.toBCF.integrable (μ := Q.kernel t x))
        (g.toBCF.integrable (μ := Q.kernel t x))).symm
    | smul r f _ hf =>
      obtain ⟨u, hu⟩ := hf
      refine ⟨r • u, fun x => ?_⟩
      rw [ZeroAtInftyContinuousMap.smul_apply, hu]
      exact (integral_smul r f).symm
  · intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, g, rfl⟩ := hf
      exact tendsto_boundary_integral_link hP hF hL n g
    | zero =>
      intro x
      simpa using (tendsto_const_nhds : Tendsto (fun _ : Time => (0 : ℝ)) (𝓝 0) (𝓝 0))
    | add f g _ _ hf hg =>
      intro x
      simp only [ZeroAtInftyContinuousMap.add_apply]
      have he (t) : (∫ y, f y + g y ∂Q.kernel t x) =
          (∫ y, f y ∂Q.kernel t x) + (∫ y, g y ∂Q.kernel t x) := by
        letI := Q.markov t
        exact integral_add (f.toBCF.integrable (μ := Q.kernel t x))
          (g.toBCF.integrable (μ := Q.kernel t x))
      simp_rw [he]
      exact (hf x).add (hg x)
    | smul r f _ hf =>
      intro x
      simp only [ZeroAtInftyContinuousMap.smul_apply, integral_smul]
      exact (hf x).const_smul r

end ISDE.ProbabilityBoundary
