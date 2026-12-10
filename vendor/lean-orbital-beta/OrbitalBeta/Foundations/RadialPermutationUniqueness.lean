module

public import OrbitalBeta.Foundations.FinitePermutationDissipation
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Energy uniqueness for finite singular radial systems with permutation
coupling. The singular coefficient is dissipative, so no estimate involving
its absolute size near zero is required. -/
@[expose] public section
noncomputable section
open Set Complex
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations

/-- A nonnegative differentiable real energy, initially zero and satisfying
an ordinary one-sided linear differential bound in the interior, vanishes.
This is proved by the actual exponential integrating factor. -/
theorem real_energy_zero_of_deriv_le (U U' : ℝ → ℝ) (C : ℝ)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ U t) (hzero : U 0 = 0)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, U' t ≤ C*U t) :
    ∀ t ∈ Icc (0 : ℝ) 1, U t = 0 := by
  let V : ℝ → ℝ := fun t => Real.exp (-C*t)*U t
  let V' : ℝ → ℝ := fun t => Real.exp (-C*t)*(U' t-C*U t)
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt V (V' t) t := by
    convert (((hasDerivAt_id t).const_mul (-C)).exp.fun_mul (hderiv t ht)) using 1 <;>
      first | rfl | (dsimp [V, V']; ring)
  have hanti : AntitoneOn V (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t ht => (hV t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hV t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
      rw [(hV t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hbound t ht'))
  intro t ht
  have hVle : V t ≤ V 0 := hanti (by simp) ht ht.1
  have hVnonneg : 0 ≤ V t := mul_nonneg (Real.exp_pos _).le (hnonneg t ht)
  have hVzero : V t = 0 := le_antisymm (by simpa [V, hzero] using hVle) hVnonneg
  exact (mul_eq_zero.mp hVzero).resolve_left (Real.exp_ne_zero _)

variable {I S : Type*} [Fintype I] [Fintype S]

def radialPermutationEnergy (g : I → ℝ → ℂ) (t : ℝ) : ℝ := ∑ i, ‖g i t‖^2

def radialPermutationEnergyDerivative (g g' : I → ℝ → ℂ) (t : ℝ) : ℝ :=
  2*∑ i, (star (g i t)*g' i t).re

theorem hasDerivAt_radialPermutationEnergy (g g' : I → ℝ → ℂ) (t : ℝ)
    (hderiv : ∀ i, HasDerivAt (g i) (g' i t) t) :
    HasDerivAt (radialPermutationEnergy g) (radialPermutationEnergyDerivative g g' t) t := by
  convert HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => (hderiv i).norm_sq) using 1
  · rfl
  · simp [radialPermutationEnergyDerivative, Complex.inner,
      mul_comm, Finset.mul_sum]

lemma re_star_mul_mul_self (c x : ℂ) :
    (star x*(c*x)).re = c.re*‖x‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma re_star_mul_real_sub (t κ : ℝ) (x y v w : ℂ)
    (h : (t : ℂ)*y = (t : ℂ)*v*x-(κ : ℂ)*w) :
    t*(star x*y).re = t*(v.re*‖x‖^2)-κ*(star x*w).re := by
  have hh := congrArg (fun a : ℂ => (star x*a).re) h
  have heq : star x*((t : ℂ)*v*x-(κ : ℂ)*w) =
      (t : ℂ)*(star x*(v*x))-(κ : ℂ)*(star x*w) := by ring
  rw [heq] at hh
  have heq' : star x*((t : ℂ)*y) = (t : ℂ)*(star x*y) := by ring
  have hreal (r : ℝ) (a : ℂ) : ((r : ℂ)*a).re = r*a.re := by simp
  rw [heq', Complex.sub_re] at hh
  simpa only [hreal, re_star_mul_mul_self] using hh

/-- The singular permutation term can only decrease the total squared energy. -/
theorem radialPermutation_energyDerivative_le
    (τ : S → Equiv.Perm I) (κ : ℝ) (hκ : 0 ≤ κ) (c : I → ℂ)
    (g g' : I → ℝ → ℂ) (t : ℝ) (ht : 0 < t)
    (hEq : ∀ i : I, (t : ℂ)*g' i t =
      (t : ℂ)*c i*g i t-(κ : ℂ)*(∑ s : S, (g i t - g (τ s i) t))) :
    radialPermutationEnergyDerivative g g' t ≤
      (2*∑ i, ‖c i‖)*radialPermutationEnergy g t := by
  classical
  have hD : 0 ≤ ∑ i, (star (g i t)*(∑ s : S, (g i t - g (τ s i) t))).re := by
    have hs : 0 ≤ ∑ s : S, (∑ i : I, star (g i t)*(g i t-g (τ s i) t)).re :=
      Finset.sum_nonneg fun s _ => by
        simpa only [Complex.star_def] using
          sum_re_conj_mul_sub_permute_nonneg (τ s) (fun i => g i t)
    rw [show (∑ i : I, (star (g i t)*(∑ s : S, (g i t - g (τ s i) t))).re) =
      ∑ s : S, (∑ i : I, star (g i t)*(g i t-g (τ s i) t)).re by
        simp only [Finset.mul_sum, Complex.re_sum]
        exact Finset.sum_comm]
    exact hs
  have hbalance : t*(∑ i, (star (g i t)*g' i t).re) =
      t*(∑ i, (c i).re*‖g i t‖^2)-
        κ*(∑ i, (star (g i t)*(∑ s : S, (g i t - g (τ s i) t))).re) := by
    calc
      _ = ∑ i, t*(star (g i t)*g' i t).re := Finset.mul_sum ..
      _ = ∑ i, (t*((c i).re*‖g i t‖^2)-
          κ*(star (g i t)*(∑ s : S, (g i t - g (τ s i) t))).re) := by
        apply Finset.sum_congr rfl
        intro i _
        exact re_star_mul_real_sub t κ _ _ _ _ (hEq i)
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hdiag : (∑ i, (c i).re*‖g i t‖^2) ≤
      (∑ i, ‖c i‖)*radialPermutationEnergy g t := by
    rw [radialPermutationEnergy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (Complex.re_le_norm (c i)).trans
      (Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_univ i))
  have hscaled := mul_le_mul_of_nonneg_left hdiag ht.le
  have hdiss := mul_nonneg hκ hD
  apply (mul_le_mul_iff_right₀ ht).mp
  dsimp [radialPermutationEnergyDerivative]
  simp only [Complex.star_def] at hbalance hdiss
  nlinarith

/-- Zero initial data have only the zero solution for this actual finite
radial system, despite the singular coefficient at t=0. -/
theorem radialPermutation_ode_zero
    (τ : S → Equiv.Perm I) (κ : ℝ) (hκ : 0 ≤ κ) (c : I → ℂ)
    (g g' : I → ℝ → ℂ)
    (hderiv : ∀ i t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (g i) (g' i t) t)
    (hzero : ∀ i, g i 0 = 0)
    (hEq : ∀ (i : I) (t : ℝ), 0 < t → t ≤ 1 → (t : ℂ)*g' i t =
      (t : ℂ)*c i*g i t-(κ : ℂ)*(∑ s : S, (g i t - g (τ s i) t))) :
    ∀ i t, t ∈ Icc (0 : ℝ) 1 → g i t = 0 := by
  have henergy : ∀ t ∈ Icc (0 : ℝ) 1, radialPermutationEnergy g t = 0 := by
    apply real_energy_zero_of_deriv_le (radialPermutationEnergy g)
      (radialPermutationEnergyDerivative g g') (2*∑ i, ‖c i‖)
    · intro t ht
      exact hasDerivAt_radialPermutationEnergy g g' t (fun i => hderiv i t ht)
    · intro t _
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · simp [radialPermutationEnergy, hzero]
    · intro t ht
      exact radialPermutation_energyDerivative_le τ κ hκ c g g' t ht.1
        (fun i => hEq i t ht.1 ht.2.le)
  intro i t ht
  have hle : ‖g i t‖^2 ≤ radialPermutationEnergy g t :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖g j t‖) (Finset.mem_univ i)
  rw [henergy t ht] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

end OrbitalBeta.Foundations
