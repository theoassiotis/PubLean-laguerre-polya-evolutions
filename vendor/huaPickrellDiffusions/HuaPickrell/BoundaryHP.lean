module

public import HuaPickrell.BoundaryLift

/-! The deduction of Corollary 5.3 from finite Hua–Pickrell results and the
precisely isolated boundary classification and Feller-link input. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ZeroAtInfty CompactlySupported

namespace HuaPickrell

universe u

/-- The remaining classification obligation: the source boundary links and adjacent
spectral links form the Feller boundary with the affine mixture bijection. -/
def BoundaryClassificationInput : Prop :=
  ∀ links : BoundaryLinks, (∀ k, IsBoundaryLink (links k)) →
    ∃ K : AdjacentLinks, (∀ k, IsSpectralLink (K k)) ∧ HasFellerBoundary K links

namespace BoundaryHP

/-- Real `C₀` tests separate finite-level Markov kernels. -/
theorem chamberKernel_ext_of_c0 {X : Type*} [MeasurableSpace X] {n : ℕ}
    {L M : Kernel X (Chamber n)} [IsMarkovKernel L] [IsMarkovKernel M]
    (htest : ∀ (f : C₀(Chamber n, ℝ)) (x : X),
      kernelAction L f x = kernelAction M f x) : L = M := by
  ext x s hs
  have heq : L x = M x := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    exact htest (BoundaryLift.compactToC0 f) x
  exact congrArg (fun μ : Measure (Chamber n) => μ s) heq

/-- The test-function intertwining of Theorem 5.1 is the full kernel identity
required by the lifting theorem. -/
theorem finiteCompatible_of_theorem51 (h51 : Theorem51.{u})
    (s : ℂ) (P : FiniteFamily) (K : AdjacentLinks)
    (hP : ∀ k, IsFiniteHPSemigroup.{u} s (k + 1) (P k))
    (hK : ∀ k, IsSpectralLink (K k)) : FiniteCompatible K P := by
  intro k t
  have := (hK k).1
  have := (P k).isMarkov t
  have := (P (k + 1)).isMarkov t
  apply chamberKernel_ext_of_c0
  intro f x
  rw [BoundaryLift.kernelAction_comp, BoundaryLift.kernelAction_comp]
  exact h51 s (k + 1) (Nat.zero_lt_succ k) (P k) (P (k + 1)) (K k)
    (hP k) (hP (k + 1)) (hK k) t f x

theorem boundaryCompatible_iff_kernel {links : BoundaryLinks} {P : FiniteFamily}
    (hlinks : ∀ k, IsMarkovKernel (links k)) (Q : MarkovSemigroup Boundary) :
    BoundaryCompatible links P Q ↔
      ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k) := by
  constructor
  · intro hQ k t
    have := hlinks k
    have := Q.isMarkov t
    have := (P k).isMarkov t
    apply chamberKernel_ext_of_c0
    intro f w
    rw [BoundaryLift.kernelAction_comp, BoundaryLift.kernelAction_comp]
    exact hQ k t f w
  · intro hQ k t f w
    have := hlinks k
    have := Q.isMarkov t
    have := (P k).isMarkov t
    rw [← BoundaryLift.kernelAction_comp, hQ, BoundaryLift.kernelAction_comp]

/-- Corollary 5.3 follows from the three named finite results and the boundary
classification input; the Borodin–Olshanski lifting theorem is proved internally. -/
theorem corollary53_of_finite_and_classification
    (hclass : BoundaryClassificationInput) (h43 : Lemma43.{u})
    (h44 : Proposition44.{u}) (h51 : Theorem51.{u}) : Corollary53.{u} := by
  intro s P links hP hlinks
  obtain ⟨K, hK, hboundary⟩ := hclass links hlinks
  have hcompat : FiniteCompatible K P := finiteCompatible_of_theorem51 h51 s P K hP hK
  have hF : ∀ k, IsFeller (P k) := fun k => h43 s (k + 1) (Nat.zero_lt_succ k) (P k) (hP k)
  obtain ⟨Q, hQ, huniq⟩ := BoundaryLift.boundaryLiftingInput K links P hboundary hcompat hF
  refine ⟨Q, hQ.1, (boundaryCompatible_iff_kernel (fun k => (hlinks k).1) Q).2 hQ.2, ?_, ?_⟩
  · intro Q' hQ'F hQ'compat
    exact huniq Q' ⟨hQ'F,
      (boundaryCompatible_iff_kernel (fun k => (hlinks k).1) Q').1 hQ'compat⟩
  · intro hs
    have hex (k : ℕ) : ∃ ν : ProbabilityMeasure (Chamber (k + 1)),
        IsFiniteHPLaw s (k + 1) ν ∧ IsUniqueInvariant (P k) ν :=
      h44 s (k + 1) (Nat.zero_lt_succ k) hs (P k) (hP k)
    choose ν hνlaw hνinv using hex
    have hνcoherent : Coherent K ν :=
      BoundaryLift.invariant_laws_coherent (fun k => (hK k).1) hcompat ν hνinv
    obtain ⟨μ, hμ, _⟩ := hboundary.2.2.2 ν hνcoherent
    refine ⟨μ, ?_, BoundaryLift.invariant_unique_of_finite hboundary hQ.2 ν hνinv hμ⟩
    intro k
    exact ⟨ν k, hνlaw k, hμ k⟩

end BoundaryHP

end HuaPickrell
