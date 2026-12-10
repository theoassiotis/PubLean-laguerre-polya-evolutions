import ISDE.Probability.ContinuousMartingaleMeshProcess
import LaguerreEvolution.Internal.BrownianDyadicProbability

/-! Refinement of dyadic predictable meshes on a fixed horizon. The refinement
identities are deterministic and apply to continuous-time partial integrals. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal (brownianDyadicGrid brownianIntervalIntegral)

/-- Rescale the dyadic grid to the horizon `T`. The first `2^n` cells fill `[0,T]`. -/
noncomputable def martingaleDyadicTime (T : ℝ≥0) (n j : ℕ) : ℝ≥0 := brownianDyadicGrid n j * T

@[simp] theorem martingaleDyadicTime_zero (T : ℝ≥0) (n : ℕ) : martingaleDyadicTime T n 0 = 0 := by
  simp [martingaleDyadicTime, brownianDyadicGrid]

@[simp] theorem martingaleDyadicTime_end (T : ℝ≥0) (n : ℕ) : martingaleDyadicTime T n (2^n) = T := by
  have hne : (2 : ℝ≥0)^n ≠ 0 := by positivity
  simp [martingaleDyadicTime, brownianDyadicGrid, hne]

/-- The mesh times are increasing, with constant time increment `T/2^n`. -/
theorem monotone_martingaleDyadicTime (T : ℝ≥0) (n : ℕ) : Monotone (martingaleDyadicTime T n) := by
  intro j k hjk
  unfold martingaleDyadicTime brownianDyadicGrid
  gcongr

/-- A point of a coarse grid is the corresponding multiple on any dyadic refinement. -/
theorem martingaleDyadicTime_refine (T : ℝ≥0) (n d j : ℕ) :
    martingaleDyadicTime T (n + d) (j * 2^d) = martingaleDyadicTime T n j := by
  apply NNReal.eq
  simp only [martingaleDyadicTime, brownianDyadicGrid, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [pow_add]
  field_simp

/-- The real increment on a dyadic cell is the constant mesh width. -/
theorem martingaleDyadicTime_increment (T : ℝ≥0) (n j : ℕ) :
    (martingaleDyadicTime T n (j + 1) : ℝ) - (martingaleDyadicTime T n j : ℝ) =
      (T : ℝ) / (2 : ℝ)^n := by
  simp only [martingaleDyadicTime, brownianDyadicGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  rw [add_div]
  ring

/-- The left endpoint of the coarse cell containing a refined time is at
most one coarse mesh width away. -/
theorem dist_martingaleDyadicTime_refine (T : ℝ≥0) (n d j : ℕ) :
    dist (martingaleDyadicTime T n (j / 2^d)) (martingaleDyadicTime T (n + d) j) ≤
      (T : ℝ) / (2 : ℝ)^n := by
  have h₁ := monotone_martingaleDyadicTime T (n + d) (Nat.div_mul_le_self j (2^d))
  have hp : 0 < (2 : ℕ)^d := by positivity
  have h₂ := monotone_martingaleDyadicTime T (n + d) (Nat.lt_div_mul_add (a := j) hp).le
  rw [← Nat.succ_mul, martingaleDyadicTime_refine] at h₂
  rw [martingaleDyadicTime_refine] at h₁
  have h₁r : (martingaleDyadicTime T n (j / 2^d) : ℝ) ≤ (martingaleDyadicTime T (n + d) j : ℝ) := h₁
  have h₂r : (martingaleDyadicTime T (n + d) j : ℝ) ≤
      (martingaleDyadicTime T n (j / 2^d + 1) : ℝ) := h₂
  rw [← martingaleDyadicTime_increment T n (j / 2^d)]
  change |(martingaleDyadicTime T n (j / 2^d) : ℝ) - (martingaleDyadicTime T (n + d) j : ℝ)| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr h₁r)]
  linarith only [h₂r]

/-- The dyadic mesh width tends to zero for a fixed horizon. -/
theorem tendsto_martingaleDyadicTime_width (T : ℝ≥0) :
    Tendsto (fun n : ℕ => (T : ℝ) / (2 : ℝ)^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

private theorem sum_range_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m n : ℕ) :
    (∑ i ∈ Finset.range (n * m), f i) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, f (j * m + k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The coarse stochastic sum is unchanged on a dyadic refinement when
one copies its left-end weight to each subinterval. -/
theorem martingaleMeshIntegralProcess_dyadic_refine {Ω : Type*}
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n d : ℕ) (ξ : ℕ → Ω → ℝ) :
    martingaleMeshIntegralProcess X (martingaleDyadicTime T n) ξ (2^n) =
      martingaleMeshIntegralProcess X (martingaleDyadicTime T (n + d))
        (fun j => ξ (j / 2^d)) (2^(n + d)) := by
  funext r w
  let M := martingaleDyadicTime T (n + d)
  let Q : ℕ := 2^d
  have hQ : 0 < Q := by positivity
  unfold martingaleMeshIntegralProcess
  rw [pow_add, sum_range_mul_blocks]
  apply Finset.sum_congr rfl
  intro j _
  have hsame (k : ℕ) (hk : k < Q) : (j * Q + k) / Q = j := by
    rw [Nat.mul_comm j Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt hk, add_zero]
  have hcell :
      (∑ k ∈ Finset.range Q, martingaleIntervalIntegral X (M (j * Q + k))
        (M ((j * Q + k) + 1)) (ξ ((j * Q + k) / Q)) r w) =
      ∑ k ∈ Finset.range Q, ξ j w *
        (X (min r (M (j * Q + (k + 1)))) w - X (min r (M (j * Q + k))) w) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hsame k (Finset.mem_range.mp hk)]
    simp only [martingaleIntervalIntegral, brownianIntervalIntegral, Nat.add_assoc]
  change martingaleIntervalIntegral X _ _ _ r w =
    ∑ k ∈ Finset.range Q, martingaleIntervalIntegral X (M (j * Q + k))
      (M ((j * Q + k) + 1)) (ξ ((j * Q + k) / Q)) r w
  rw [hcell, ← Finset.mul_sum,
    Finset.sum_range_sub (fun k => X (min r (M (j * Q + k))) w), ← Nat.succ_mul, add_zero]
  simp only [M, Q, martingaleDyadicTime_refine, martingaleIntervalIntegral, brownianIntervalIntegral]

/-- At or after the final mesh observation the clamped process is the terminal sum. -/
theorem martingaleMeshIntegralProcess_eq_terminal {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ) (N : ℕ) (r : ℝ≥0) (hr : t N ≤ r) :
    martingaleMeshIntegralProcess X t ξ N r = martingaleMeshIntegral X t ξ N := by
  funext w
  unfold martingaleMeshIntegralProcess martingaleMeshIntegral
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [martingaleIntervalIntegral, brownianIntervalIntegral,
    min_eq_right ((ht hj'.le).trans hr), min_eq_right ((ht (Nat.succ_le_of_lt hj')).trans hr)]

end ISDE
