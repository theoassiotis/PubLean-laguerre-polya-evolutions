module

public import LaguerreEvolution.Internal.SeparatingDerivatives
import Mathlib.Tactic

/-! Finite-dimensional scalar tests detect continuity and one-sided derivatives.
No regularity of the coordinate curve is assumed in these reconstruction lemmas. -/

public section

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
/-- A separating family of scalar linear tests detects the derivative of a
finite vector curve, without a prior differentiability assumption on its coefficients. -/
lemma hasDerivWithinAt_of_separating_forms {ι α : Type*} [Fintype ι]
    (L : α → (ι → ℝ) →ₗ[ℝ] ℝ)
    (hsep : ∀ v : ι → ℝ, (∀ a, L a v = 0) → v = 0)
    (f : ℝ → (ι → ℝ)) (v : ι → ℝ) (s : Set ℝ) (t : ℝ)
    (h : ∀ a, HasDerivWithinAt (fun u => L a (f u)) (L a v) s t) : HasDerivWithinAt f v s t := by
  let D : Submodule ℝ (Module.Dual ℝ (ι → ℝ)) :=
    { carrier := {φ | HasDerivWithinAt (fun u => φ (f u)) (φ v) s t}
      zero_mem' := by
        change HasDerivWithinAt (fun u => (0 : Module.Dual ℝ (ι → ℝ)) (f u)) ((0 : Module.Dual ℝ (ι → ℝ)) v) s t
        simpa only [LinearMap.zero_apply] using (hasDerivWithinAt_const (x := t) (s := s) (c := (0 : ℝ)))
      add_mem' := by
        intro φ ψ hφ hψ
        change HasDerivWithinAt (fun u => (φ + ψ) (f u)) ((φ + ψ) v) s t
        convert! hφ.add hψ using 1
      smul_mem' := by
        intro c φ hφ
        change HasDerivWithinAt (fun u => (c • φ) (f u)) ((c • φ) v) s t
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
  apply hasDerivWithinAt_pi.mpr
  intro i
  exact hspan (hc i)


set_option backward.isDefEq.respectTransparency false in
lemma continuousOn_of_separating_forms {ι α : Type*} [Fintype ι]
    (L : α → (ι → ℝ) →ₗ[ℝ] ℝ)
    (hsep : ∀ v : ι → ℝ, (∀ a, L a v = 0) → v = 0)
    (f : ℝ → (ι → ℝ)) (s : Set ℝ)
    (h : ∀ a, ContinuousOn (fun t => L a (f t)) s) : ContinuousOn f s := by
  let D : Submodule ℝ (Module.Dual ℝ (ι → ℝ)) :=
    { carrier := {φ | ContinuousOn (fun t => φ (f t)) s}
      zero_mem' := by
        change ContinuousOn (fun t => (0 : Module.Dual ℝ (ι → ℝ)) (f t)) s
        simpa only [LinearMap.zero_apply] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) s)
      add_mem' := by
        intro φ ψ hφ hψ
        convert! hφ.add hψ using 1
      smul_mem' := by
        intro c φ hφ
        change ContinuousOn (fun t => (c • φ) (f t)) s
        convert! hφ.const_smul c using 1 }
  have hspan : Submodule.span ℝ (Set.range L) ≤ D := by
    apply Submodule.span_le.mpr
    rintro φ ⟨a, rfl⟩
    exact h a
  have hc (i : ι) : (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) ∈ Submodule.span ℝ (Set.range L) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro z hz
    have hz0 : z = 0 := hsep z (fun a => LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hz) a))
    rw [hz0]
    exact LinearMap.mem_ker.mpr (map_zero _)
  apply continuousOn_pi.mpr
  intro i
  exact hspan (hc i)

end LaguerreGeneral.Internal
