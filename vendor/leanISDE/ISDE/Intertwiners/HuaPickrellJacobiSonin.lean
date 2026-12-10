import ISDE.Intertwiners.HuaPickrellJacobiEndpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The Sonin part of Szegő's Jacobi estimate for the two families in
Golinskii's proof. With the first parameter ±1/2 the potential is
monotone, and a uniform lower bound holds in the trimmed interval. -/

open Set
open scoped Topology

namespace ISDE

open Polynomial

/-- The angular distance, in units of one over the polynomial degree,
at which the Jacobi potential is uniformly positive. -/
noncomputable def szegoJacobiTrim (β : ℝ) : ℝ :=
  2 * Real.pi * (1 + |β|)

theorem szegoJacobiTrim_pos (β : ℝ) : 0 < szegoJacobiTrim β := by
  unfold szegoJacobiTrim
  positivity

private theorem cos_half_ge_pi_sub_div {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    (Real.pi - θ) / Real.pi ≤ Real.cos (θ / 2) := by
  have h := Real.mul_le_sin (x := (Real.pi - θ)/2) (by linarith [hθ.2]) (by linarith [hθ.1])
  rw [show (Real.pi - θ)/2 = Real.pi/2 - θ/2 by ring, Real.sin_pi_div_two_sub] at h
  convert h using 1
  ring

/-- In the trimmed interval the exact source potential is at least a
fixed positive multiple of the squared degree. -/
theorem szegoJacobiPotential_trimmed_lower (n : ℕ) {α β θ : ℝ}
    (hα : α^2 = 1/4) (hn : 0 < n) (hRank : |α + β + 1| ≤ (n : ℝ))
    (hθ : θ ∈ Ioo 0 Real.pi) (htrim : θ ≤ Real.pi - szegoJacobiTrim β / (n : ℝ)) :
    (n : ℝ)^2 / 8 ≤ szegoJacobiPotential n α β θ := by
  let N : ℝ := (n : ℝ)
  let B : ℝ := 1 + |β|
  let C : ℝ := Real.cos (θ/2)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 < C := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hcos : 2 * B ≤ N * C := by
    have h₁ : szegoJacobiTrim β / N ≤ Real.pi - θ := by
      linarith only [htrim]
    have h₂ := div_le_div_of_nonneg_right h₁ Real.pi_pos.le
    have h₃ := h₂.trans (cos_half_ge_pi_sub_div ⟨hθ.1.le, hθ.2.le⟩)
    have he : szegoJacobiTrim β / N / Real.pi = (2 * B) / N := by
      unfold szegoJacobiTrim B
      field_simp [hN.ne', Real.pi_pos.ne']
    rw [he] at h₃
    exact (div_le_iff₀ hN).mp h₃ |>.trans_eq (mul_comm C N)
  have hcos₂ : 4 * B^2 ≤ N^2 * C^2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ 2 * B)
      (mul_nonneg hN.le hC.le)).mpr hcos
    nlinarith only [h]
  have hbterm : -(B^2) ≤ 1/4-β^2 := by
    dsimp [B]
    nlinarith only [sq_abs β, abs_nonneg β]
  have hr : -(N^2/16) ≤ (1/4-β^2)/(4*C^2) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*C^2)).mpr
    nlinarith only [hcos₂, hbterm]
  have hn₂ : N^2/4 ≤ (N+(α+β+1)/2)^2 := by
    have hl : N/2 ≤ N+(α+β+1)/2 := by linarith [(neg_le_of_abs_le hRank)]
    have h := (sq_le_sq₀ (by positivity : 0 ≤ N/2) (by linarith)).mpr hl
    nlinarith only [h]
  unfold szegoJacobiPotential
  rw [hα, sub_self, zero_div, zero_add]
  change N^2/8 ≤ (1/4-β^2)/(4*C^2) + (N+(α+β+1)/2)^2
  linarith only [hr, hn₂, sq_nonneg N]

/-- The exact angular Jacobi ODE propagates the two degree-scaled
endpoint bounds across the trimmed interval. The sign of `1/4 - β²`
chooses which anchor controls the Sonin envelope. -/
theorem szegoJacobiAngularValue_trimmed_bound (n : ℕ) {α β : ℝ} (P : ℝ[X])
    (hα : α^2 = 1/4) (hn : 0 < n) (hRank : |α + β + 1| ≤ (n : ℝ))
    (hP : SatisfiesJacobiDifferentialEquation n α β P)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hLeft : szegoJacobiTrim β / (n : ℝ) ≤ Real.pi - szegoJacobiTrim β / (n : ℝ))
    (hlv : |szegoJacobiAngularValue α β P (szegoJacobiTrim β / (n : ℝ))| ≤ A)
    (hlv' : |szegoJacobiAngularSlope α β P (szegoJacobiTrim β / (n : ℝ))| ≤ B*(n : ℝ))
    (hrv : |szegoJacobiAngularValue α β P (Real.pi - szegoJacobiTrim β / (n : ℝ))| ≤ A)
    (hrv' : |szegoJacobiAngularSlope α β P (Real.pi - szegoJacobiTrim β / (n : ℝ))| ≤ B*(n : ℝ))
    {θ : ℝ} (hθ : θ ∈ Icc (szegoJacobiTrim β / (n : ℝ))
      (Real.pi - szegoJacobiTrim β / (n : ℝ))) :
    |szegoJacobiAngularValue α β P θ| ≤ A+3*B := by
  let N : ℝ := (n : ℝ)
  let L := szegoJacobiTrim β / N
  let R := Real.pi - L
  let I := Icc L R
  let y := szegoJacobiAngularValue α β P
  let v := szegoJacobiAngularSlope α β P
  let φ := szegoJacobiPotential n α β
  let φ' (x : ℝ) := (1/4-β^2) * Real.sin (x/2) / (4*Real.cos (x/2)^3)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hLpos : 0 < L := div_pos (szegoJacobiTrim_pos β) hN
  have hSub : I ⊆ Ioo 0 Real.pi := by
    intro x hx
    exact ⟨hLpos.trans_le hx.1, hx.2.trans_lt (sub_lt_self _ hLpos)⟩
  have hLow (x : ℝ) (hx : x ∈ I) : N^2/8 ≤ φ x :=
    szegoJacobiPotential_trimmed_lower n hα hn hRank (hSub hx) hx.2
  have hφ₀ (x : ℝ) (hx : x ∈ I) : 0 < φ x :=
    (div_pos (sq_pos_of_pos hN) (by norm_num)).trans_le (hLow x hx)
  have hMon := szegoSoninEnvelope_monotonicity (I := I) (convex_Icc L R)
    (y := y) (v := v) (φ := φ) (φ' := φ')
    (fun x hx => hasDerivAt_szegoJacobiAngularValue α β P (hSub hx))
    (fun x hx => hasDerivAt_szegoJacobiAngularSlope n α β P hP (hSub hx))
    (fun x hx => hasDerivAt_szegoJacobiPotential_of_firstSquare n hα (hSub hx)) hφ₀
  have hanchor (x : ℝ) (hx : x ∈ I) (hy : |y x| ≤ A) (hv : |v x| ≤ B*N) :
      szegoSoninEnvelope y v φ x ≤ A^2+8*B^2 := by
    have hy₂ := (sq_le_sq₀ (abs_nonneg _) hA).mpr hy
    rw [sq_abs] at hy₂
    have hv₂ := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB hN.le)).mpr hv
    rw [sq_abs, mul_pow] at hv₂
    have hV : (v x)^2/φ x ≤ 8*B^2 := by
      apply (div_le_iff₀ (hφ₀ x hx)).mpr
      have hh := mul_le_mul_of_nonneg_left (hLow x hx) (show 0 ≤ 8*B^2 by positivity)
      nlinarith only [hv₂, hh]
    exact add_le_add hy₂ hV
  have hLi : L ∈ I := ⟨le_rfl, hLeft⟩
  have hRi : R ∈ I := ⟨hLeft, le_rfl⟩
  have hYi : szegoSoninEnvelope y v φ θ ≤ A^2+8*B^2 := by
    by_cases h : 0 ≤ 1/4-β^2
    · have ha : AntitoneOn (szegoSoninEnvelope y v φ) I := hMon.2 fun x hx => by
        have hxθ := hSub hx
        have hSin : 0 ≤ Real.sin (x/2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hxθ.1]) (by linarith [hxθ.2, Real.pi_pos])
        have hCos : 0 < Real.cos (x/2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hxθ.1, Real.pi_pos], by linarith [hxθ.2]⟩
        exact div_nonneg (mul_nonneg h hSin) (by positivity)
      exact (ha hLi hθ hθ.1).trans (hanchor L hLi hlv hlv')
    · have hm : MonotoneOn (szegoSoninEnvelope y v φ) I := hMon.1 fun x hx => by
        have hxθ := hSub hx
        have hSin : 0 ≤ Real.sin (x/2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hxθ.1]) (by linarith [hxθ.2, Real.pi_pos])
        have hCos : 0 < Real.cos (x/2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hxθ.1, Real.pi_pos], by linarith [hxθ.2]⟩
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hSin)
          (by positivity)
      exact (hm hθ hRi hθ.2).trans (hanchor R hRi hrv hrv')
  have hY : (y θ)^2 ≤ szegoSoninEnvelope y v φ θ :=
    le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hφ₀ θ hθ).le)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ A+3*B)).mp
  rw [sq_abs]
  exact hY.trans (hYi.trans (by nlinarith [mul_nonneg hA hB, sq_nonneg B]))

end ISDE
