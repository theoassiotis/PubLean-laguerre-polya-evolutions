import ISDE.Probability.ContinuousMartingaleStep
import LaguerreEvolution.Internal.L2BoundedMultiplier

/-! Predictable finite sums for square-integrable martingales. The mixed
isometry uses the compensator of the given martingales' product. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable (ℱ : Filtration ℝ≥0 mΩ)

/-- Left-end predictable sum on the first `N` intervals of the mesh `t`. -/
def martingaleMeshIntegral (X : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (N : ℕ) (w : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, ξ k w * (X (t (k + 1)) w - X (t k) w)

/-- Bounded predictable multiplication preserves square integrability of a
single increment. -/
theorem memLp_predictableIncrement
    (X : ℝ≥0 → Ω → ℝ) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (s t : ℝ≥0) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ)
    (C : ℝ≥0) (hξb : ∀ᵐ w ∂P, ‖ξ w‖ ≤ (C : ℝ)) :
    MemLp (fun w => ξ w * (X t w - X s w)) 2 P :=
  bounded_mul_memLp_two ξ (hξ.mono (ℱ.le s)).aestronglyMeasurable C hξb
    ((hX₂ t).sub (hX₂ s))

/-- Every bounded predictable finite mesh sum is square integrable. -/
theorem memLp_martingaleMeshIntegral
    (X : ℝ≥0 → Ω → ℝ) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (hξ : ∀ k, StronglyMeasurable[ℱ (t k)] (ξ k))
    (C : ℝ≥0) (hξb : ∀ k, ∀ᵐ w ∂P, ‖ξ k w‖ ≤ (C : ℝ)) (N : ℕ) :
    MemLp (martingaleMeshIntegral X t ξ N) 2 P :=
  memLp_finsetSum _ (fun k _ =>
    memLp_predictableIncrement ℱ X hX₂ _ _ (ξ k) (hξ k) C (hξb k))

/-- Products of weighted increments on disjoint time intervals have zero
mean, even for two different martingales. -/
theorem integral_predictableIncrement_mul_eq_zero [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ξ ζ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ a] ξ) (hζ : StronglyMeasurable[ℱ c] ζ)
    (C D : ℝ≥0) (hξb : ∀ᵐ w ∂P, ‖ξ w‖ ≤ (C : ℝ))
    (hζb : ∀ᵐ w ∂P, ‖ζ w‖ ≤ (D : ℝ)) :
    (∫ w, (ξ w * (X b w - X a w)) * (ζ w * (Y d w - Y c w)) ∂P) = 0 := by
  have hζ₂ : MemLp ζ 2 P := by
    simpa only [mul_one] using bounded_mul_memLp_two ζ
      (hζ.mono (ℱ.le c)).aestronglyMeasurable D hζb (memLp_const (1 : ℝ))
  exact integral_mul_eq_zero_of_condExp_zero (ℱ.le c)
    ((hξ.mono (ℱ.mono (hab.trans hbc))).mul
      (((hX.stronglyMeasurable b).mono (ℱ.mono hbc)).sub
        ((hX.stronglyMeasurable a).mono (ℱ.mono (hab.trans hbc)))))
    (memLp_predictableIncrement ℱ X hX₂ a b ξ hξ C hξb)
    (memLp_predictableIncrement ℱ Y hY₂ c d ζ hζ D hζb)
    (martingale_predictable_increment_condExp_zero ℱ Y hY hY₂ hcd ζ hζ hζ₂)

/-- The predictable finite-mesh mixed isometry for two arbitrary L²
martingales with an integrable product compensator. -/
theorem martingaleMeshIntegral_mixed_isometry [IsProbabilityMeasure P]
    (X Y A : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    (hComp : Martingale (fun u w => X u w * Y u w - A u w) ℱ P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) (ξ ζ : ℕ → Ω → ℝ)
    (hξ : ∀ k, StronglyMeasurable[ℱ (t k)] (ξ k))
    (hζ : ∀ k, StronglyMeasurable[ℱ (t k)] (ζ k))
    (C D : ℝ≥0) (hξb : ∀ k, ∀ᵐ w ∂P, ‖ξ k w‖ ≤ (C : ℝ))
    (hζb : ∀ k, ∀ᵐ w ∂P, ‖ζ k w‖ ≤ (D : ℝ)) :
    (∫ w, martingaleMeshIntegral X t ξ N w * martingaleMeshIntegral Y t ζ N w ∂P) =
      ∫ w, ∑ k ∈ Finset.range N, (ξ k w * ζ k w) * (A (t (k + 1)) w - A (t k) w) ∂P := by
  let U (k : ℕ) (w : Ω) := ξ k w * (X (t (k + 1)) w - X (t k) w)
  let V (k : ℕ) (w : Ω) := ζ k w * (Y (t (k + 1)) w - Y (t k) w)
  let W (k : ℕ) (w : Ω) := (ξ k w * ζ k w) * (A (t (k + 1)) w - A (t k) w)
  have hU (k : ℕ) : MemLp (U k) 2 P :=
    memLp_predictableIncrement ℱ X hX₂ _ _ (ξ k) (hξ k) C (hξb k)
  have hV (k : ℕ) : MemLp (V k) 2 P :=
    memLp_predictableIncrement ℱ Y hY₂ _ _ (ζ k) (hζ k) D (hζb k)
  have hξζ (k : ℕ) : ∀ᵐ w ∂P, ‖ξ k w * ζ k w‖ ≤ (C : ℝ) * (D : ℝ) := by
    filter_upwards [hξb k, hζb k] with w hw hz
    rw [norm_mul]
    exact mul_le_mul hw hz (norm_nonneg _) (NNReal.coe_nonneg _)
  have hW (k : ℕ) : Integrable (W k) P := by
    have hain := integrable_martingale_compensator ℱ X Y A hX₂ hY₂ hComp
    exact ((hain _).sub (hain _)).bdd_mul
      ((((hξ k).mul (hζ k)).mono (ℱ.le (t k))).aestronglyMeasurable) (hξζ k)
  have hdiag (k : ℕ) : (∫ w, U k w * V k w ∂P) = ∫ w, W k w ∂P := by
    have h := martingale_weighted_mixedIncrement_integral_eq ℱ X Y A hX hY hX₂ hY₂ hComp
      (ht (Nat.le_succ k)) (ξ k * ζ k) ((hξ k).mul (hζ k)) ((C : ℝ) * (D : ℝ)) (hξζ k)
    convert h using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by simp only [U, V, Pi.mul_apply]; ring
  have hstrict {k l : ℕ} (hkl : k < l) : (∫ w, U k w * V l w ∂P) = 0 :=
    integral_predictableIncrement_mul_eq_zero ℱ X Y hX hY hX₂ hY₂
      (ht (Nat.le_succ k)) (ht (Nat.succ_le_of_lt hkl)) (ht (Nat.le_succ l))
      (ξ k) (ζ l) (hξ k) (hζ l) C D (hξb k) (hζb l)
  have hoff {k l : ℕ} (hkl : k ≠ l) : (∫ w, U k w * V l w ∂P) = 0 := by
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · exact hstrict hlt
    simp_rw [mul_comm (U k _) (V l _)]
    exact integral_predictableIncrement_mul_eq_zero ℱ Y X hY hX hY₂ hX₂
      (ht (Nat.le_succ l)) (ht (Nat.succ_le_of_lt hlt)) (ht (Nat.le_succ k))
      (ζ l) (ξ k) (hζ l) (hξ k) D C (hζb l) (hξb k)
  change (∫ w, (∑ k ∈ Finset.range N, U k w) * (∑ l ∈ Finset.range N, V l w) ∂P) =
    ∫ w, ∑ k ∈ Finset.range N, W k w ∂P
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hin (k l : ℕ) : Integrable (fun w => U k w * V l w) P := (hU k).integrable_mul (hV l)
  have hsum (k : ℕ) : Integrable (fun w => ∑ l ∈ Finset.range N, U k w * V l w) P :=
    integrable_finsetSum _ (fun l _ => hin k l)
  rw [integral_finsetSum _ (fun k _ => hsum k),
    integral_finsetSum _ (fun k _ => hW k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_finsetSum _ (fun l _ => hin k l),
    Finset.sum_eq_single_of_mem k hk (fun l _ hl => hoff (Ne.symm hl)), hdiag k]

end ISDE
