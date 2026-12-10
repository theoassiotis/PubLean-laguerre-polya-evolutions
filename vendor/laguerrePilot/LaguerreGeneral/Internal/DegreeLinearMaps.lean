module

public import LaguerreGeneral.Internal.BoundedSymmetricSpaces
public import LaguerreGeneral.Internal.UniquePolynomialRepresentatives
public import LaguerreGeneral.Internal.PolynomialOperatorLinearity
import Mathlib.Tactic

@[expose] public section

open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Symmetric real polynomials of bounded total degree, as the literal Mathlib submodule intersection. -/
noncomputable def symmetricDegreeSubmodule (n k : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  (MvPolynomial.symmetricSubalgebra (Fin n) ℝ).toSubmodule ⊓ MvPolynomial.restrictTotalDegree (Fin n) ℝ k

lemma mem_symmetricDegreeSubmodule (n k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    p ∈ symmetricDegreeSubmodule n k ↔ p.IsSymmetric ∧ p.totalDegree ≤ k :=
  mem_symmetric_degree_space n k p

lemma finiteDimensional_symmetricDegreeSubmodule (n k : ℕ) :
    FiniteDimensional ℝ (symmetricDegreeSubmodule n k) :=
  finiteDimensional_symmetric_degree_space n k

/-- The unique actual polynomial representative; existence and uniqueness are proved before this choice. -/
noncomputable def laguerrePolynomialRepresentative (n : ℕ) (d θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) : MvPolynomial (Fin n) ℝ :=
  Classical.choose (exists_unique_laguerre_polynomial n d θ p hp)

lemma laguerrePolynomialRepresentative_spec (n : ℕ) (d θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (laguerrePolynomialRepresentative n d θ p hp).IsSymmetric ∧
      (laguerrePolynomialRepresentative n d θ p hp).totalDegree ≤ p.totalDegree - 1 ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
        laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x (laguerrePolynomialRepresentative n d θ p hp) :=
  (Classical.choose_spec (exists_unique_laguerre_polynomial n d θ p hp)).1

lemma laguerrePolynomialRepresentative_add (n : ℕ) (d θ : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    laguerrePolynomialRepresentative n d θ (p + q) (hp.add hq) =
      laguerrePolynomialRepresentative n d θ p hp + laguerrePolynomialRepresentative n d θ q hq := by
  apply polynomial_eq_of_eq_on_strictChamber n
  intro x hx
  rw [← (laguerrePolynomialRepresentative_spec n d θ (p + q) (hp.add hq)).2.2 x hx.injective,
    map_add, ← (laguerrePolynomialRepresentative_spec n d θ p hp).2.2 x hx.injective,
    ← (laguerrePolynomialRepresentative_spec n d θ q hq).2.2 x hx.injective]
  exact laguerreGenerator_polynomial_add n d θ p q x

lemma laguerrePolynomialRepresentative_smul (n : ℕ) (d θ : ℝ)
    (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    laguerrePolynomialRepresentative n d θ (c • p) (hp.smul c) =
      c • laguerrePolynomialRepresentative n d θ p hp := by
  apply polynomial_eq_of_eq_on_strictChamber n
  intro x hx
  rw [← (laguerrePolynomialRepresentative_spec n d θ (c • p) (hp.smul c)).2.2 x hx.injective]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  rw [← (laguerrePolynomialRepresentative_spec n d θ p hp).2.2 x hx.injective]
  simpa only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] using laguerreGenerator_polynomial_smul n d θ c p x

/-- The exact source polynomial operator restricted to the finite degree space.
This is a linear polynomial map, not a diffusion transition kernel. -/
noncomputable def laguerreDegreeLinearMap (n k : ℕ) (d θ : ℝ) :
    symmetricDegreeSubmodule n k →ₗ[ℝ] symmetricDegreeSubmodule n k where
  toFun p :=
    ⟨laguerrePolynomialRepresentative n d θ p.val ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1,
      (mem_symmetricDegreeSubmodule n k _).mpr
        ⟨(laguerrePolynomialRepresentative_spec n d θ p.val
          ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1).1,
        (laguerrePolynomialRepresentative_spec n d θ p.val
          ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1).2.1.trans
          ((Nat.sub_le _ _).trans ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).2)⟩⟩
  map_add' p q := Subtype.ext (laguerrePolynomialRepresentative_add n d θ p.val q.val
    ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1
    ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1)
  map_smul' c p := Subtype.ext (laguerrePolynomialRepresentative_smul n d θ c p.val
    ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1)

/-- The unique actual polynomial representative; existence and uniqueness are proved before this choice. -/
noncomputable def jacobiPolynomialRepresentative (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) : MvPolynomial (Fin n) ℝ :=
  Classical.choose (exists_unique_jacobi_polynomial n a b θ p hp)

lemma jacobiPolynomialRepresentative_spec (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (jacobiPolynomialRepresentative n a b θ p hp).IsSymmetric ∧
      (jacobiPolynomialRepresentative n a b θ p hp).totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin n → ℝ, Function.Injective x →
        jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x (jacobiPolynomialRepresentative n a b θ p hp) :=
  (Classical.choose_spec (exists_unique_jacobi_polynomial n a b θ p hp)).1

lemma jacobiPolynomialRepresentative_add (n : ℕ) (a b θ : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    jacobiPolynomialRepresentative n a b θ (p + q) (hp.add hq) =
      jacobiPolynomialRepresentative n a b θ p hp + jacobiPolynomialRepresentative n a b θ q hq := by
  apply polynomial_eq_of_eq_on_strictChamber n
  intro x hx
  rw [← (jacobiPolynomialRepresentative_spec n a b θ (p + q) (hp.add hq)).2.2 x hx.injective,
    map_add, ← (jacobiPolynomialRepresentative_spec n a b θ p hp).2.2 x hx.injective,
    ← (jacobiPolynomialRepresentative_spec n a b θ q hq).2.2 x hx.injective]
  exact jacobiGenerator_polynomial_add n a b θ p q x

lemma jacobiPolynomialRepresentative_smul (n : ℕ) (a b θ : ℝ)
    (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    jacobiPolynomialRepresentative n a b θ (c • p) (hp.smul c) =
      c • jacobiPolynomialRepresentative n a b θ p hp := by
  apply polynomial_eq_of_eq_on_strictChamber n
  intro x hx
  rw [← (jacobiPolynomialRepresentative_spec n a b θ (c • p) (hp.smul c)).2.2 x hx.injective]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  rw [← (jacobiPolynomialRepresentative_spec n a b θ p hp).2.2 x hx.injective]
  simpa only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] using jacobiGenerator_polynomial_smul n a b θ c p x

/-- The exact source polynomial operator restricted to the finite degree space.
This is a linear polynomial map, not a diffusion transition kernel. -/
noncomputable def jacobiDegreeLinearMap (n k : ℕ) (a b θ : ℝ) :
    symmetricDegreeSubmodule n k →ₗ[ℝ] symmetricDegreeSubmodule n k where
  toFun p :=
    ⟨jacobiPolynomialRepresentative n a b θ p.val ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1,
      (mem_symmetricDegreeSubmodule n k _).mpr
        ⟨(jacobiPolynomialRepresentative_spec n a b θ p.val
          ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1).1,
        (jacobiPolynomialRepresentative_spec n a b θ p.val
          ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1).2.1.trans
          ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).2⟩⟩
  map_add' p q := Subtype.ext (jacobiPolynomialRepresentative_add n a b θ p.val q.val
    ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1
    ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1)
  map_smul' c p := Subtype.ext (jacobiPolynomialRepresentative_smul n a b θ c p.val
    ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1)

/-- The unique actual polynomial representative; existence and uniqueness are proved before this choice. -/
noncomputable def linkPolynomialRepresentative (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) : MvPolynomial (Fin (n + 1)) ℝ :=
  Classical.choose (exists_unique_link_polynomial n θ hθ p hp)

lemma linkPolynomialRepresentative_spec (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (linkPolynomialRepresentative n θ hθ p hp).IsSymmetric ∧
      (linkPolynomialRepresentative n θ hθ p hp).totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin (n + 1) → ℝ, StrictMono x →
        dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x (linkPolynomialRepresentative n θ hθ p hp) :=
  (Classical.choose_spec (exists_unique_link_polynomial n θ hθ p hp)).1

lemma linkPolynomialRepresentative_add (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p q : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    linkPolynomialRepresentative n θ hθ (p + q) (hp.add hq) =
      linkPolynomialRepresentative n θ hθ p hp + linkPolynomialRepresentative n θ hθ q hq := by
  apply polynomial_eq_of_eq_on_strictChamber (n + 1)
  intro x hx
  rw [← (linkPolynomialRepresentative_spec n θ hθ (p + q) (hp.add hq)).2.2 x hx,
    map_add, ← (linkPolynomialRepresentative_spec n θ hθ p hp).2.2 x hx,
    ← (linkPolynomialRepresentative_spec n θ hθ q hq).2.2 x hx]
  exact link_polynomial_add n θ hθ p q x hx

lemma linkPolynomialRepresentative_smul (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    linkPolynomialRepresentative n θ hθ (c • p) (hp.smul c) =
      c • linkPolynomialRepresentative n θ hθ p hp := by
  apply polynomial_eq_of_eq_on_strictChamber (n + 1)
  intro x hx
  rw [← (linkPolynomialRepresentative_spec n θ hθ (c • p) (hp.smul c)).2.2 x hx]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  rw [← (linkPolynomialRepresentative_spec n θ hθ p hp).2.2 x hx]
  simpa only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] using link_polynomial_smul n θ c p x

/-- The exact source polynomial operator restricted to the finite degree space.
This is a linear polynomial map, not a diffusion transition kernel. -/
noncomputable def linkDegreeLinearMap (n k : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    symmetricDegreeSubmodule n k →ₗ[ℝ] symmetricDegreeSubmodule (n + 1) k where
  toFun p :=
    ⟨linkPolynomialRepresentative n θ hθ p.val ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1,
      (mem_symmetricDegreeSubmodule (n + 1) k _).mpr
        ⟨(linkPolynomialRepresentative_spec n θ hθ p.val
          ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1).1,
        (linkPolynomialRepresentative_spec n θ hθ p.val
          ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1).2.1.trans
          ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).2⟩⟩
  map_add' p q := Subtype.ext (linkPolynomialRepresentative_add n θ hθ p.val q.val
    ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1
    ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1)
  map_smul' c p := Subtype.ext (linkPolynomialRepresentative_smul n θ hθ c p.val
    ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1)

/-- Evaluation on the source chamber uniquely characterizes the chosen representative. -/
lemma laguerrePolynomialRepresentative_unique (n : ℕ) (d θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (q : MvPolynomial (Fin n) ℝ)
    (hq : ∀ x : Fin n → ℝ, Function.Injective x →
      laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x q) :
    q = laguerrePolynomialRepresentative n d θ p hp := by
  apply polynomial_eq_of_eq_on_strictChamber n
  intro x hx
  exact (hq x hx.injective).symm.trans
    ((laguerrePolynomialRepresentative_spec n d θ p hp).2.2 x hx.injective)

/-- Evaluation on the source chamber uniquely characterizes the chosen representative. -/
lemma jacobiPolynomialRepresentative_unique (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (q : MvPolynomial (Fin n) ℝ)
    (hq : ∀ x : Fin n → ℝ, Function.Injective x →
      jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x q) :
    q = jacobiPolynomialRepresentative n a b θ p hp := by
  apply polynomial_eq_of_eq_on_strictChamber n
  intro x hx
  exact (hq x hx.injective).symm.trans
    ((jacobiPolynomialRepresentative_spec n a b θ p hp).2.2 x hx.injective)

/-- Evaluation on the source chamber uniquely characterizes the chosen representative. -/
lemma linkPolynomialRepresentative_unique (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (q : MvPolynomial (Fin (n + 1)) ℝ)
    (hq : ∀ x : Fin (n + 1) → ℝ, StrictMono x →
      dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x q) :
    q = linkPolynomialRepresentative n θ hθ p hp := by
  apply polynomial_eq_of_eq_on_strictChamber (n + 1)
  intro x hx
  exact (hq x hx).symm.trans
    ((linkPolynomialRepresentative_spec n θ hθ p hp).2.2 x hx)

end LaguerreGeneral.Internal
