module

public import LaguerreGeneral.Internal.GeneratorDegreeBounds
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

public section

open MvPolynomial

namespace LaguerreGeneral.Internal

/-- The literal intersection of symmetry and bounded total degree is finite dimensional. -/
lemma finiteDimensional_symmetric_degree_space (n k : ℕ) : FiniteDimensional ℝ
    ↥((MvPolynomial.symmetricSubalgebra (Fin n) ℝ).toSubmodule ⊓
      MvPolynomial.restrictTotalDegree (Fin n) ℝ k) := by
  infer_instance

lemma mem_symmetric_degree_space (n k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    p ∈ ((MvPolynomial.symmetricSubalgebra (Fin n) ℝ).toSubmodule ⊓
      MvPolynomial.restrictTotalDegree (Fin n) ℝ k) ↔ p.IsSymmetric ∧ p.totalDegree ≤ k := by
  change p ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℝ ∧
    p ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ k ↔ _
  rw [MvPolynomial.mem_symmetricSubalgebra, MvPolynomial.mem_restrictTotalDegree]

/-- Both source generators preserve every finite symmetric degree space. -/
lemma bounded_symmetric_generators_invariant (n k : ℕ) (d θ a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p ∈ ((MvPolynomial.symmetricSubalgebra (Fin n) ℝ).toSubmodule ⊓
      MvPolynomial.restrictTotalDegree (Fin n) ℝ k)) :
    ∃ L J : MvPolynomial (Fin n) ℝ,
      L ∈ ((MvPolynomial.symmetricSubalgebra (Fin n) ℝ).toSubmodule ⊓
        MvPolynomial.restrictTotalDegree (Fin n) ℝ k) ∧
      J ∈ ((MvPolynomial.symmetricSubalgebra (Fin n) ℝ).toSubmodule ⊓
        MvPolynomial.restrictTotalDegree (Fin n) ℝ k) ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
        laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x L ∧
        jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x J := by
  obtain ⟨hps, hpd⟩ := (mem_symmetric_degree_space n k p).mp hp
  obtain ⟨L, J, hLs, hJs, hLd, hJd, hrep⟩ := exists_symmetric_generator_polynomials_degree n d θ a b p hps
  refine ⟨L, J, (mem_symmetric_degree_space n k L).mpr ⟨hLs, ?_⟩,
    (mem_symmetric_degree_space n k J).mpr ⟨hJs, hJd.trans hpd⟩, hrep⟩
  exact hLd.trans ((Nat.sub_le _ _).trans hpd)

/-- The actual Dixon–Anderson link maps the lower finite degree space to the
upper one, on the signed strict chamber and for every positive shape. -/
lemma bounded_symmetric_link_invariant (n k : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p ∈ ((MvPolynomial.symmetricSubalgebra (Fin n) ℝ).toSubmodule ⊓
      MvPolynomial.restrictTotalDegree (Fin n) ℝ k)) :
    ∃ q : MvPolynomial (Fin (n + 1)) ℝ,
      q ∈ ((MvPolynomial.symmetricSubalgebra (Fin (n + 1)) ℝ).toSubmodule ⊓
        MvPolynomial.restrictTotalDegree (Fin (n + 1)) ℝ k) ∧
      ∀ x : Fin (n + 1) → ℝ, StrictMono x →
        dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x q := by
  obtain ⟨hps, hpd⟩ := (mem_symmetric_degree_space n k p).mp hp
  obtain ⟨q, hqs, hqd, hq⟩ := dixonAnderson_symmetricPolynomial_image_of_pos n θ hθ p hps
  exact ⟨q, (mem_symmetric_degree_space (n + 1) k q).mpr ⟨hqs, hqd.trans hpd⟩, hq⟩

end LaguerreGeneral.Internal
