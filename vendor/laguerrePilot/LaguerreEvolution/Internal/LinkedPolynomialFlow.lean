module

public import LaguerreEvolution.Internal.PolynomialLinearFlow
import Mathlib.Tactic

public section

open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Assemble polynomial ODE evolution and the actual source link. The generic
operator identities here are discharged by the proved source operators in each final application. -/
lemma exists_unique_linked_polynomial_flow (n k : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (A : Module.End ℝ (symmetricDegreeSubmodule n k))
    (B : Module.End ℝ (symmetricDegreeSubmodule (n + 1) k))
    (L : MvPolynomial (Fin n) ℝ → (Fin n → ℝ) → ℝ)
    (U : MvPolynomial (Fin (n + 1)) ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (hA : ∀ p : symmetricDegreeSubmodule n k, ∀ y, Function.Injective y →
      L p.val y = MvPolynomial.eval y (A p).val)
    (hB : ∀ p : symmetricDegreeSubmodule (n + 1) k, ∀ x, Function.Injective x →
      U p.val x = MvPolynomial.eval x (B p).val)
    (hcomm : B.comp (linkDegreeLinearMap n k θ hθ) = (linkDegreeLinearMap n k θ hθ).comp A)
    (p : symmetricDegreeSubmodule n k) :
    ∃! FG : (ℝ → MvPolynomial (Fin n) ℝ) × (ℝ → MvPolynomial (Fin (n + 1)) ℝ),
      FG.1 0 = p.val ∧
      (∀ t : ℝ, (FG.1 t).IsSymmetric ∧ (FG.2 t).IsSymmetric ∧
        (FG.1 t).totalDegree ≤ k ∧ (FG.2 t).totalDegree ≤ k) ∧
      (∀ (t : ℝ) (y : Fin n → ℝ), Function.Injective y →
        HasDerivAt (fun s : ℝ => MvPolynomial.eval y (FG.1 s)) (L (FG.1 t) y) t) ∧
      (∀ (t : ℝ) (x : Fin (n + 1) → ℝ), Function.Injective x →
        HasDerivAt (fun s : ℝ => MvPolynomial.eval x (FG.2 s)) (U (FG.2 t) x) t) ∧
      ∀ (t : ℝ) (x : Fin (n + 1) → ℝ), StrictMono x →
        dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (FG.1 t)) x =
          MvPolynomial.eval x (FG.2 t) := by
  let f := degreeLinearFlow n k A p
  let K := linkDegreeLinearMap n k θ hθ
  let g := fun t => K (f t)
  let FG : (ℝ → MvPolynomial (Fin n) ℝ) × (ℝ → MvPolynomial (Fin (n + 1)) ℝ) :=
    (fun t => (f t).val, fun t => (g t).val)
  have hinit : FG.1 0 = p.val := congrArg Subtype.val (degreeLinearFlow_zero n k A p)
  have hbounds (t : ℝ) : (FG.1 t).IsSymmetric ∧ (FG.2 t).IsSymmetric ∧
      (FG.1 t).totalDegree ≤ k ∧ (FG.2 t).totalDegree ≤ k := by
    obtain ⟨hfs, hfd⟩ := (mem_symmetricDegreeSubmodule n k (f t).val).mp (f t).property
    obtain ⟨hgs, hgd⟩ := (mem_symmetricDegreeSubmodule (n + 1) k (g t).val).mp (g t).property
    exact ⟨hfs, hgs, hfd, hgd⟩
  have hlow (t : ℝ) (y : Fin n → ℝ) (hy : Function.Injective y) :
      HasDerivAt (fun s => MvPolynomial.eval y (FG.1 s)) (L (FG.1 t) y) t := by
    rw [show FG.1 t = (f t).val from rfl, hA (f t) y hy]
    exact hasDerivAt_degreeLinearFlow_form n k A p (degreeEvaluation n k y) t
  have hupper (t : ℝ) (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) :
      HasDerivAt (fun s => MvPolynomial.eval x (FG.2 s)) (U (FG.2 t) x) t := by
    have hd := hasDerivAt_degreeLinearFlow_form n k A p ((degreeEvaluation (n + 1) k x).comp K) t
    have hBK : B (K (f t)) = K (A (f t)) := congrArg (fun T => T (f t)) hcomm
    simp only [LinearMap.comp_apply, degreeEvaluation_apply] at hd
    rw [show FG.2 t = (g t).val from rfl, hB (g t) x hx, show g t = K (f t) from rfl, hBK]
    exact hd
  have hlink (t : ℝ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
      dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (FG.1 t)) x = MvPolynomial.eval x (FG.2 t) := by
    exact (linkPolynomialRepresentative_spec n θ hθ (f t).val
      ((mem_symmetricDegreeSubmodule n k (f t).val).mp (f t).property).1).2.2 x hx
  refine ⟨FG, ⟨hinit, hbounds, hlow, hupper, hlink⟩, ?_⟩
  intro Q hQ
  obtain ⟨hQ0, hQbounds, hQL, _, hQlink⟩ := hQ
  let q : ℝ → symmetricDegreeSubmodule n k := fun t =>
    ⟨Q.1 t, (mem_symmetricDegreeSubmodule n k _).mpr ⟨(hQbounds t).1, (hQbounds t).2.2.1⟩⟩
  have hq0 : q 0 = p := Subtype.ext hQ0
  have hqD (t : ℝ) (y : Fin n → ℝ) (hy : StrictMono y) :
      HasDerivAt (fun s => degreeEvaluation n k y (q s)) (degreeEvaluation n k y (A (q t))) t := by
    have hd := hQL t y hy.injective
    rw [show Q.1 t = (q t).val from rfl, hA (q t) y hy.injective] at hd
    exact hd
  have hq : q = f := degreeLinearFlow_unique n k A p q hq0 hqD
  have hQ1 : Q.1 = FG.1 := by
    funext t
    exact congrArg Subtype.val (congrFun hq t)
  apply Prod.ext hQ1
  funext t
  apply polynomial_eq_of_eq_on_strictChamber (n + 1)
  intro x hx
  rw [← hQlink t x hx, hQ1]
  exact hlink t x hx

end LaguerreGeneral.Internal
