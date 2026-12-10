module

public import LaguerrePolyaEvolutions.QuadraticMeshBound

/-! Second-order martingale errors on a finite grid. The only quadratic input is
the compensated product in the martingale problem. No independent Brownian
representation or stochastic integral is assumed. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- The bracket-compensated increments form an orthogonal difference array.
The bound also applies with any bounded adapted weight at the left point. -/
theorem integral_weighted_compensated_mesh_sq_le
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration Time m} {M B : Process Ω ℝ} (hM : Martingale M F P)
    (hB : Martingale (fun t => M t * M t - B t) F P)
    (τ : ℕ → Time) (hτ : Monotone τ) (n : ℕ) (W : ℕ → Ω → ℝ)
    (hW : ∀ j, StronglyMeasurable[F (τ j)] (W j)) {C D K : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hMbd : ∀ j, ∀ᵐ ω ∂P, |M (τ j) ω| ≤ C)
    (hBbd : ∀ j, ∀ᵐ ω ∂P, |B (τ j) ω| ≤ D)
    (hWbd : ∀ j, ∀ᵐ ω ∂P, |W j ω| ≤ K) :
    (∫ ω, (∑ j ∈ Finset.range n, W j ω *
      ((M (τ (j + 1)) ω - M (τ j) ω) ^ 2 - (B (τ (j + 1)) ω - B (τ j) ω))) ^ 2 ∂P) ≤
      2 * K ^ 2 * (∑ j ∈ Finset.range n, ∫ ω,
        (M (τ (j + 1)) ω - M (τ j) ω) ^ 4 + (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 ∂P) := by
  let ΔM (j : ℕ) := M (τ (j + 1)) - M (τ j)
  let ΔB (j : ℕ) := B (τ (j + 1)) - B (τ j)
  let U (j : ℕ) (ω : Ω) := (ΔM j ω) ^ 2 - ΔB j ω
  let V (j : ℕ) := W j * U j
  have hMa (t : Time) : StronglyMeasurable[F t] (M t) := hM.stronglyAdapted t
  have hBa (t : Time) : StronglyMeasurable[F t] (B t) := by
    have he : B t = M t * M t - (M t * M t - B t) := by abel
    rw [he]
    exact ((hMa t).mul (hMa t)).sub (hB.stronglyAdapted t)
  have hΔMa (j : ℕ) : StronglyMeasurable[F (τ (j + 1))] (ΔM j) :=
    (hMa _).sub ((hMa _).mono (F.mono (hτ (Nat.le_succ j))))
  have hΔBa (j : ℕ) : StronglyMeasurable[F (τ (j + 1))] (ΔB j) :=
    (hBa _).sub ((hBa _).mono (F.mono (hτ (Nat.le_succ j))))
  have hUa (j : ℕ) : StronglyMeasurable[F (τ (j + 1))] (U j) :=
    ((hΔMa j).pow 2).sub (hΔBa j)
  have hVa (j : ℕ) : StronglyMeasurable[F (τ (j + 1))] (V j) :=
    ((hW j).mono (F.mono (hτ (Nat.le_succ j)))).mul (hUa j)
  have hΔMb (j : ℕ) : ∀ᵐ ω ∂P, |ΔM j ω| ≤ C + C := by
    filter_upwards [hMbd j, hMbd (j + 1)] with ω hs ht
    exact (abs_sub _ _).trans (add_le_add ht hs)
  have hΔBb (j : ℕ) : ∀ᵐ ω ∂P, |ΔB j ω| ≤ D + D := by
    filter_upwards [hBbd j, hBbd (j + 1)] with ω hs ht
    exact (abs_sub _ _).trans (add_le_add ht hs)
  let d := (C + C) ^ 2 + (D + D)
  have hd : 0 ≤ d := add_nonneg (sq_nonneg _) (add_nonneg hD hD)
  have hUb (j : ℕ) : ∀ᵐ ω ∂P, |U j ω| ≤ d := by
    filter_upwards [hΔMb j, hΔBb j] with ω h₁ h₂
    refine (abs_sub _ _).trans (add_le_add ?_ h₂)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (ΔM j ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hVb (j : ℕ) : ∀ᵐ ω ∂P, |V j ω| ≤ K * d := by
    filter_upwards [hWbd j, hUb j] with ω h₁ h₂
    change |W j ω * U j ω| ≤ K * d
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) hK
  have hUi (j : ℕ) : Integrable (U j) P :=
    Integrable.of_bound ((hUa j).mono (F.le _)).aestronglyMeasurable d (hUb j)
  have hVi (j : ℕ) : Integrable (V j) P :=
    Integrable.of_bound ((hVa j).mono (F.le _)).aestronglyMeasurable (K * d) (hVb j)
  have hVV (i j : ℕ) : Integrable (fun ω => V i ω * V j ω) P := by
    apply Integrable.of_bound (((hVa i).mono (F.le _)).mul ((hVa j).mono (F.le _))).aestronglyMeasurable
      ((K * d) ^ 2)
    filter_upwards [hVb i, hVb j] with ω hi hj
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, pow_two]
    exact mul_le_mul hi hj (abs_nonneg _) (mul_nonneg hK hd)
  have hmprod (i j : ℕ) : Integrable (M (τ i) * M (τ j)) P := by
    apply Integrable.of_bound (((hMa (τ i)).mono (F.le _)).mul
      ((hMa (τ j)).mono (F.le _))).aestronglyMeasurable (C ^ 2)
    filter_upwards [hMbd i, hMbd j] with ω hi hj
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, pow_two]
    exact mul_le_mul hi hj (abs_nonneg _) hC
  have hUzero (j : ℕ) : condExp (F (τ j)) P (U j) =ᵐ[P] 0 := by
    have hp : ∀ u ∈ ({τ j, τ (j + 1)} : Set Time),
        ∀ v ∈ ({τ j, τ (j + 1)} : Set Time), Integrable (M u * M v) P := by
      intro u hu v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact hmprod _ _
    have he := condExp_mul_increments_eq_compensator hM hM hB (hτ (Nat.le_succ j)) hp
    have hm : Integrable (fun ω => ΔM j ω ^ 2) P :=
      Integrable.of_bound ((hΔMa j).pow 2 |>.mono (F.le _)).aestronglyMeasurable
        ((C + C) ^ 2) ((hΔMb j).mono fun ω hω => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (ΔM j ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
    have hb : Integrable (ΔB j) P :=
      Integrable.of_bound ((hΔBa j).mono (F.le _)).aestronglyMeasurable _ (hΔBb j)
    have hs := condExp_sub hm hb (F (τ j))
    have hpow : (fun ω => ΔM j ω ^ 2) = ΔM j * ΔM j := by
      funext ω
      simp only [pow_two, Pi.mul_apply]
    rw [show (M (τ (j + 1)) - M (τ j)) * (M (τ (j + 1)) - M (τ j)) =
      (fun ω => ΔM j ω ^ 2) from hpow.symm] at he
    filter_upwards [he, hs] with ω he hs
    change condExp (F (τ j)) P (U j) ω = 0
    change condExp (F (τ j)) P (U j) ω = _ at hs
    rw [hs, Pi.sub_apply, he, sub_self]
  have hVzero (j : ℕ) : condExp (F (τ j)) P (V j) =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hW j) (hVi j) (hUi j), hUzero j]
      with ω he hz
    simp only [Pi.mul_apply, Pi.zero_apply] at he hz ⊢
    rw [he, hz, mul_zero]
  have hOrth {i j : ℕ} (hij : i < j) : (∫ ω, V i ω * V j ω ∂P) = 0 :=
    integral_mul_eq_zero_of_condExp (F.le (τ j)) ((hVa i).mono (F.mono (hτ hij)))
      (hVV i j) (hVi j) (hVzero j)
  have hO (i j : ℕ) (hne : i ≠ j) : (∫ ω, V i ω * V j ω ∂P) = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hOrth h
    · simp_rw [mul_comm (V i _)]
      exact hOrth h
  change (∫ ω, (∑ j ∈ Finset.range n, V j ω) ^ 2 ∂P) ≤
    2 * K ^ 2 * ∑ j ∈ Finset.range n, ∫ ω, ΔM j ω ^ 4 + ΔB j ω ^ 2 ∂P
  rw [integral_finset_sum_sq_of_pairwise_zero _ V (fun i _ j _ => hVV i j)
    (fun i _ j _ => hO i j), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← integral_const_mul]
  have hdom : Integrable (fun ω => ΔM j ω ^ 4 + ΔB j ω ^ 2) P := by
    apply Integrable.of_bound ((((hΔMa j).pow 4).add ((hΔBa j).pow 2)).mono (F.le _)).aestronglyMeasurable
      ((C + C) ^ 4 + (D + D) ^ 2)
    filter_upwards [hΔMb j, hΔBb j] with ω h₁ h₂
    change ‖ΔM j ω ^ 4 + ΔB j ω ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ΔM j ω ^ 4 + ΔB j ω ^ 2)]
    exact add_le_add (by simpa only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
      using pow_le_pow_left₀ (abs_nonneg _) h₁ 4)
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₂ 2)
  refine integral_mono_ae (by simpa only [pow_two] using hVV j j) (hdom.const_mul _) ?_
  filter_upwards [hWbd j] with ω hω
  have hw : W j ω ^ 2 ≤ K ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hu : U j ω ^ 2 ≤ 2 * (ΔM j ω ^ 4 + ΔB j ω ^ 2) := by
    dsimp [U]
    nlinarith [sq_nonneg (ΔM j ω ^ 2 + ΔB j ω)]
  change (W j ω * U j ω) ^ 2 ≤ _
  rw [mul_pow]
  calc
    _ ≤ K ^ 2 * (2 * (ΔM j ω ^ 4 + ΔB j ω ^ 2)) :=
      mul_le_mul hw hu (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

end LaguerrePolyaEvolutions
