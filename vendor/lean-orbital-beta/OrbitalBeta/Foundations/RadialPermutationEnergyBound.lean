module

public import OrbitalBeta.Foundations.RadialPermutationUniqueness

/-! Energy estimates for the actual singular radial permutation systems.
Only the real parts of the diagonal coefficients contribute to growth. -/
@[expose] public section
noncomputable section
open Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations

/-- The actual exponential integrating factor gives the scalar comparison
bound, for arbitrary initial values and any real growth constant. -/
theorem real_energy_le_exp_mul_initial (U U' : ℝ → ℝ) (C : ℝ)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, U' t ≤ C*U t) :
    ∀ t ∈ Icc (0 : ℝ) 1, U t ≤ Real.exp (C*t)*U 0 := by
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
  have hle : Real.exp (-C*t)*U t ≤ U 0 := by simpa [V] using hVle
  have hcancel : Real.exp (C*t)*Real.exp (-C*t) = 1 := by
    rw [← Real.exp_add, show C*t+-C*t = 0 by ring, Real.exp_zero]
  calc
    U t = Real.exp (C*t)*(Real.exp (-C*t)*U t) := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (C*t)*U 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Dissipation and an upper bound on the diagonal real parts control the
actual squared-energy derivative. -/
theorem radialPermutation_energyDerivative_le_of_re_le
    (τ : S → Equiv.Perm I) (κ : ℝ) (hκ : 0 ≤ κ) (c : I → ℂ)
    (g g' : I → ℝ → ℂ) (C : ℝ) (hc : ∀ i, (c i).re ≤ C)
    (t : ℝ) (ht : 0 < t)
    (hEq : ∀ i : I, (t : ℂ)*g' i t =
      (t : ℂ)*c i*g i t-(κ : ℂ)*(∑ s : S, (g i t - g (τ s i) t))) :
    radialPermutationEnergyDerivative g g' t ≤
      (2*C)*radialPermutationEnergy g t := by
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
      C*radialPermutationEnergy g t := by
    rw [radialPermutationEnergy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact hc i
  have hscaled := mul_le_mul_of_nonneg_left hdiag ht.le
  have hdiss := mul_nonneg hκ hD
  apply (mul_le_mul_iff_right₀ ht).mp
  dsimp [radialPermutationEnergyDerivative]
  simp only [Complex.star_def] at hbalance hdiss
  nlinarith

/-- Exponential energy growth bound for arbitrary initial data. -/
theorem radialPermutation_energy_bound
    (τ : S → Equiv.Perm I) (κ : ℝ) (hκ : 0 ≤ κ) (c : I → ℂ)
    (g g' : I → ℝ → ℂ) (C : ℝ) (hc : ∀ i, (c i).re ≤ C)
    (hderiv : ∀ i t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (g i) (g' i t) t)
    (hEq : ∀ (i : I) (t : ℝ), 0 < t → t ≤ 1 → (t : ℂ)*g' i t =
      (t : ℂ)*c i*g i t-(κ : ℂ)*(∑ s : S, (g i t-g (τ s i) t))) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      radialPermutationEnergy g t ≤ Real.exp (2*C*t)*radialPermutationEnergy g 0 := by
  apply real_energy_le_exp_mul_initial (radialPermutationEnergy g)
    (radialPermutationEnergyDerivative g g') (2*C)
  · intro t ht
    exact hasDerivAt_radialPermutationEnergy g g' t (fun i => hderiv i t ht)
  · intro t ht
    exact radialPermutation_energyDerivative_le_of_re_le τ κ hκ c g g' C hc t ht.1
      (fun i => hEq i t ht.1 ht.2.le)

/-- Nonpositive diagonal real parts make the energy contractive. -/
theorem radialPermutation_energy_le_initial
    (τ : S → Equiv.Perm I) (κ : ℝ) (hκ : 0 ≤ κ) (c : I → ℂ)
    (g g' : I → ℝ → ℂ) (hc : ∀ i, (c i).re ≤ 0)
    (hderiv : ∀ i t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (g i) (g' i t) t)
    (hEq : ∀ (i : I) (t : ℝ), 0 < t → t ≤ 1 → (t : ℂ)*g' i t =
      (t : ℂ)*c i*g i t-(κ : ℂ)*(∑ s : S, (g i t-g (τ s i) t))) :
    ∀ t ∈ Icc (0 : ℝ) 1, radialPermutationEnergy g t ≤ radialPermutationEnergy g 0 := by
  simpa using radialPermutation_energy_bound τ κ hκ c g g' 0 hc hderiv hEq

/-- The endpoint contraction used for imaginary-axis kernel estimates. -/
theorem radialPermutation_energy_one_le_initial
    (τ : S → Equiv.Perm I) (κ : ℝ) (hκ : 0 ≤ κ) (c : I → ℂ)
    (g g' : I → ℝ → ℂ) (hc : ∀ i, (c i).re ≤ 0)
    (hderiv : ∀ i t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (g i) (g' i t) t)
    (hEq : ∀ (i : I) (t : ℝ), 0 < t → t ≤ 1 → (t : ℂ)*g' i t =
      (t : ℂ)*c i*g i t-(κ : ℂ)*(∑ s : S, (g i t-g (τ s i) t))) :
    radialPermutationEnergy g 1 ≤ radialPermutationEnergy g 0 :=
  radialPermutation_energy_le_initial τ κ hκ c g g' hc hderiv hEq 1 (by simp)

end OrbitalBeta.Foundations
