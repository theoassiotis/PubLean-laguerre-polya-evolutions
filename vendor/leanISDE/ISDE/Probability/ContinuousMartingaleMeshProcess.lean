import ISDE.Probability.ContinuousMartingaleInterval

/-! Continuous predictable finite mesh sums and their mixed compensators. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable (ℱ : Filtration ℝ≥0 mΩ)

/-- The partial integral up to the observation time on a finite deterministic mesh. -/
noncomputable def martingaleMeshIntegralProcess
    (X : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) (r : ℝ≥0) (w : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, martingaleIntervalIntegral X (t k) (t (k + 1)) (ξ k) r w

private theorem martingale_finsetSum {ι : Type*} (s : Finset ι)
    (X : ι → ℝ≥0 → Ω → ℝ) (hX : ∀ k ∈ s, Martingale (X k) ℱ P) :
    Martingale (fun r w => ∑ k ∈ s, X k r w) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact martingale_zero ℝ ℱ P
  | @insert k s hks ih =>
    have hsum := (hX k (Finset.mem_insert_self k s)).add
      (ih fun l hl => hX l (Finset.mem_insert_of_mem hl))
    simp only [Finset.sum_insert hks]
    exact hsum

/-- Bounded predictable weights produce a square-integrable observation at each time. -/
theorem memLp_martingaleMeshIntegralProcess
    (X : ℝ≥0 → Ω → ℝ) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ) (N : ℕ)
    (hξ : ∀ k, StronglyMeasurable[ℱ (t k)] (ξ k))
    (C : ℝ≥0) (hξb : ∀ k, ∀ᵐ w ∂P, ‖ξ k w‖ ≤ (C : ℝ)) (r : ℝ≥0) :
    MemLp (martingaleMeshIntegralProcess X t ξ N r) 2 P :=
  memLp_finsetSum _ fun k _ =>
    memLp_martingaleIntervalIntegral ℱ X hX₂ _ _ (ht (Nat.le_succ k)) _ (hξ k) C (hξb k) r

/-- Finite mesh integrals of a continuous driver are pathwise continuous. -/
theorem continuous_martingaleMeshIntegralProcess
    (X : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ)
    (w : Ω) (hc : Continuous (fun r => X r w)) :
    Continuous (fun r => martingaleMeshIntegralProcess X t ξ N r w) :=
  continuous_finsetSum _ fun k _ => continuous_martingaleIntervalIntegral X _ _ (ξ k) w hc

/-- A bounded predictable mesh integral of a square-integrable martingale is a martingale. -/
theorem martingale_martingaleMeshIntegralProcess [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ) (N : ℕ)
    (hξ : ∀ k, StronglyMeasurable[ℱ (t k)] (ξ k))
    (C : ℝ≥0) (hξb : ∀ k, ∀ᵐ w ∂P, ‖ξ k w‖ ≤ (C : ℝ)) :
    Martingale (martingaleMeshIntegralProcess X t ξ N) ℱ P :=
  martingale_finsetSum ℱ _ _ fun k _ =>
    martingale_martingaleIntervalIntegral ℱ X hX _ _ (ht (Nat.le_succ k)) _ (hξ k) fun r =>
      (memLp_martingaleIntervalIntegral ℱ X hX₂ _ _ (ht (Nat.le_succ k)) _ (hξ k) C (hξb k) r).integrable
        (by norm_num)

/-- The product of two bounded predictable mesh integrals, minus the mesh sum
of their bracket weighted by the product of the two integrands, is a martingale. -/
theorem martingale_martingaleMeshIntegralProcess_product_compensated [IsProbabilityMeasure P]
    (X Y A : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    (hComp : Martingale (fun u w => X u w * Y u w - A u w) ℱ P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) (ξ ζ : ℕ → Ω → ℝ)
    (hξ : ∀ k, StronglyMeasurable[ℱ (t k)] (ξ k))
    (hζ : ∀ k, StronglyMeasurable[ℱ (t k)] (ζ k))
    (C D : ℝ≥0) (hξb : ∀ k, ∀ᵐ w ∂P, ‖ξ k w‖ ≤ (C : ℝ))
    (hζb : ∀ k, ∀ᵐ w ∂P, ‖ζ k w‖ ≤ (D : ℝ)) :
    Martingale (fun r w => martingaleMeshIntegralProcess X t ξ N r w *
      martingaleMeshIntegralProcess Y t ζ N r w -
        martingaleMeshIntegralProcess A t (fun k => ξ k * ζ k) N r w) ℱ P := by
  classical
  let U k := martingaleIntervalIntegral X (t k) (t (k + 1)) (ξ k)
  let V k := martingaleIntervalIntegral Y (t k) (t (k + 1)) (ζ k)
  let W k := martingaleIntervalIntegral A (t k) (t (k + 1)) (ξ k * ζ k)
  let Z (k l : ℕ) (r : ℝ≥0) (w : Ω) :=
    U k r w * V l r w - if k = l then W k r w else 0
  have hZ (k l : ℕ) : Martingale (Z k l) ℱ P := by
    rcases lt_trichotomy k l with hkl | he | hlk
    · simpa only [Z, hkl.ne, ite_false, sub_zero] using
        martingale_martingaleIntervalIntegral_disjoint_product ℱ X Y hX hY hX₂ hY₂
          (ht (Nat.le_succ k)) (ht (Nat.succ_le_of_lt hkl)) (ht (Nat.le_succ l))
          (ξ k) (ζ l) (hξ k) (hζ l) C D (hξb k) (hζb l)
    · subst l
      have hb : ∀ᵐ w ∂P, ‖ξ k w * ζ k w‖ ≤ ((C * D : ℝ≥0) : ℝ) := by
        filter_upwards [hξb k, hζb k] with w hw hz
        rw [norm_mul, NNReal.coe_mul]
        exact mul_le_mul hw hz (norm_nonneg _) (NNReal.coe_nonneg _)
      simpa [Z, U, V, W] using
        martingale_martingaleIntervalIntegral_product_compensated ℱ X Y A hX hY hX₂ hY₂ hComp
          _ _ (ht (Nat.le_succ k)) (ξ k) (ζ k) (hξ k) (hζ k) (C * D) hb
    · simpa only [Z, hlk.ne.symm, ite_false, sub_zero, mul_comm (U k _ _) (V l _ _)] using
        martingale_martingaleIntervalIntegral_disjoint_product ℱ Y X hY hX hY₂ hX₂
          (ht (Nat.le_succ l)) (ht (Nat.succ_le_of_lt hlk)) (ht (Nat.le_succ k))
          (ζ l) (ξ k) (hζ l) (hξ k) D C (hζb l) (hξb k)
  convert martingale_finsetSum ℱ (Finset.range N)
    (fun k r w => ∑ l ∈ Finset.range N, Z k l r w)
      (fun k _ => martingale_finsetSum ℱ _ (Z k) (fun l _ => hZ k l)) using 1
  funext r w
  change (∑ k ∈ Finset.range N, U k r w) * (∑ l ∈ Finset.range N, V l r w) -
      (∑ k ∈ Finset.range N, W k r w) = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, Z k l r w
  simp_rw [Z, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single_of_mem k hk (fun l _ hl => ite_eq_right hl.symm), ite_eq_left rfl]

end ISDE
