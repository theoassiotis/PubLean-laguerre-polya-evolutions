module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

public section

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
/-- A separating family of scalar linear tests detects the derivative of a
finite vector curve, without a prior differentiability assumption on its coefficients. -/
lemma hasDerivAt_of_separating_forms {ι α : Type*} [Fintype ι]
    (L : α → (ι → ℝ) →ₗ[ℝ] ℝ)
    (hsep : ∀ v : ι → ℝ, (∀ a, L a v = 0) → v = 0)
    (f : ℝ → (ι → ℝ)) (v : ι → ℝ) (t : ℝ)
    (h : ∀ a, HasDerivAt (fun s => L a (f s)) (L a v) t) : HasDerivAt f v t := by
  let D : Submodule ℝ (Module.Dual ℝ (ι → ℝ)) :=
    { carrier := {φ | HasDerivAt (fun s => φ (f s)) (φ v) t}
      zero_mem' := by
        change HasDerivAt (fun s => (0 : Module.Dual ℝ (ι → ℝ)) (f s)) ((0 : Module.Dual ℝ (ι → ℝ)) v) t
        simpa only [LinearMap.zero_apply] using hasDerivAt_const t (0 : ℝ)
      add_mem' := by
        intro φ ψ hφ hψ
        change HasDerivAt (fun s => (φ + ψ) (f s)) ((φ + ψ) v) t
        convert! hφ.add hψ using 1
      smul_mem' := by
        intro c φ hφ
        change HasDerivAt (fun s => (c • φ) (f s)) ((c • φ) v) t
        simpa only [LinearMap.smul_apply, smul_eq_mul] using hφ.const_mul c }
  have hspan : Submodule.span ℝ (Set.range L) ≤ D := by
    apply Submodule.span_le.mpr
    rintro φ ⟨a, rfl⟩
    exact h a
  have hc (i : ι) : (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) ∈ Submodule.span ℝ (Set.range L) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro z hz
    have hz0 : z = 0 := hsep z (fun a => (LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hz) a)))
    rw [hz0]
    exact LinearMap.mem_ker.mpr (map_zero _)
  apply hasDerivAt_pi.mpr
  intro i
  exact hspan (hc i)

end LaguerreGeneral.Internal
