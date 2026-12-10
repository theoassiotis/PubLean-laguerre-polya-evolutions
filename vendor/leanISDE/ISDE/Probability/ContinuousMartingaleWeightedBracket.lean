import ISDE.Probability.ContinuousMartingaleIntegrator

/-! A dyadic integral against an absolutely continuous compensator converges
pathwise to the corresponding weighted Lebesgue integral. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal (brownianIntervalIntegral)

private theorem dyadic_partial_times (T t : ℝ≥0) (n : ℕ) :
    (fun j : ℕ => min t (martingaleDyadicTime T n j)) 0 = 0 ∧
    (fun j : ℕ => min t (martingaleDyadicTime T n j)) (2^n) = min t T ∧
    Monotone (fun j : ℕ => min t (martingaleDyadicTime T n j)) := by
  refine ⟨by simp, by simp, fun j k hjk => ?_⟩
  exact min_le_min_left _ (monotone_martingaleDyadicTime T n hjk)

private theorem dyadic_primitive_eq_cell_sum (A K : ℝ≥0 → ℝ) (a : ℝ → ℝ)
    (hA : ∀ s, A s = ∫ u in (0 : ℝ)..(s : ℝ), a u)
    (ha : ∀ s : ℝ≥0, IntervalIntegrable a volume 0 (s : ℝ)) (T t : ℝ≥0) (n : ℕ) :
    martingaleDyadicIntegral (fun s (_ : Unit) => A s) (fun s _ => K s) T n t () =
      ∑ j ∈ Finset.range (2^n), K (martingaleDyadicTime T n j) *
        ∫ u in ((min t (martingaleDyadicTime T n j) : ℝ≥0) : ℝ)..
          ((min t (martingaleDyadicTime T n (j + 1)) : ℝ≥0) : ℝ), a u := by
  unfold martingaleDyadicIntegral martingaleMeshIntegralProcess
  apply Finset.sum_congr rfl
  intro j _
  simp only [martingaleIntervalIntegral, brownianIntervalIntegral]
  rw [hA, hA]
  congr 1
  have he := intervalIntegral.integral_add_adjacent_intervals (ha (min t (martingaleDyadicTime T n j)))
    ((ha (min t (martingaleDyadicTime T n j))).symm.trans (ha (min t (martingaleDyadicTime T n (j + 1)))))
  linarith only [he]

/-- Bounded weights and density uniformly bound the dyadic weighted bracket. -/
theorem norm_martingaleDyadicIntegral_weighted_primitive_le (A K : ℝ≥0 → ℝ) (a : ℝ → ℝ)
    (hA : ∀ s, A s = ∫ u in (0 : ℝ)..(s : ℝ), a u)
    (ha : ∀ s : ℝ≥0, IntervalIntegrable a volume 0 (s : ℝ))
    (C D : ℝ≥0) (hK : ∀ s, ‖K s‖ ≤ (C : ℝ)) (haB : ∀ u ≥ 0, ‖a u‖ ≤ (D : ℝ))
    (T t : ℝ≥0) (n : ℕ) :
    ‖martingaleDyadicIntegral (fun s (_ : Unit) => A s) (fun s _ => K s) T n t ()‖ ≤
      (C : ℝ) * D * (min t T : ℝ≥0) := by
  rw [dyadic_primitive_eq_cell_sum A K a hA ha]
  let U (j : ℕ) := min t (martingaleDyadicTime T n j)
  obtain ⟨hU₀,hUend,hU⟩ := dyadic_partial_times T t n
  calc
    _ ≤ ∑ j ∈ Finset.range (2^n), ‖K (martingaleDyadicTime T n j) *
          ∫ u in (U j : ℝ)..(U (j + 1) : ℝ), a u‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (2^n), ((C : ℝ) * D) * ((U (j + 1) : ℝ) - (U j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      have huv : (U j : ℝ) ≤ (U (j + 1) : ℝ) := hU (Nat.le_succ _)
      have hb : ‖∫ u in (U j : ℝ)..(U (j + 1) : ℝ), a u‖ ≤ (D : ℝ) * ((U (j + 1) : ℝ) - (U j : ℝ)) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (U j : ℝ))
          (b := (U (j + 1) : ℝ)) fun u hu => haB u (by
            rw [uIoc_of_le huv] at hu
            exact (U j).coe_nonneg.trans hu.1.le)
        rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at h
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hK _) hb (norm_nonneg _) C.coe_nonneg
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => (U j : ℝ))]
      change ((C : ℝ) * D) * ((U (2^n) : ℝ) - (U 0 : ℝ)) = _
      rw [show U 0 = 0 from hU₀, show U (2^n) = min t T from hUend]
      simp

/-- The weighted bracket sums converge at every observation time to the
weighted time integral. The density may have discontinuities, including
a jump at a stopping time. -/
theorem tendsto_martingaleDyadicIntegral_weighted_primitive (A K : ℝ≥0 → ℝ) (a : ℝ → ℝ)
    (hA : ∀ s, A s = ∫ u in (0 : ℝ)..(s : ℝ), a u)
    (ha : ∀ s : ℝ≥0, IntervalIntegrable a volume 0 (s : ℝ)) (hK : Continuous K)
    (D : ℝ≥0) (haB : ∀ u ≥ 0, ‖a u‖ ≤ (D : ℝ)) (T t : ℝ≥0) :
    Tendsto (fun n => martingaleDyadicIntegral (fun s (_ : Unit) => A s) (fun s _ => K s) T n t ())
      atTop (𝓝 (∫ u in (0 : ℝ)..(min t T : ℝ≥0), K u.toNNReal * a u)) := by
  let F (u : ℝ) := K u.toNNReal * a u
  have hF (s : ℝ≥0) : IntervalIntegrable F volume 0 (s : ℝ) :=
    (ha s).continuousOn_mul (hK.comp continuous_real_toNNReal).continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  let e := ε / ((D : ℝ) * T + 1)
  have he : 0 < e := div_pos hε (by positivity)
  have hsmall : e * D * (T : ℝ) < ε := by
    dsimp [e]
    rw [mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (D : ℝ) * T + 1)]
    nlinarith only [hε]
  obtain ⟨δ,hδ,hδK⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (hK.continuousOn : ContinuousOn K (Icc (0 : ℝ≥0) T))) e he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_martingaleDyadicTime_width T).eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  let g := martingaleDyadicTime T n
  let U (j : ℕ) := min t (g j)
  obtain ⟨hU₀,hUend,hU⟩ := dyadic_partial_times T t n
  have hFtel := intervalIntegral.sum_integral_adjacent_intervals (f := F) (a := fun j => (U j : ℝ))
    (n := 2^n) fun j _ => (hF (U j)).symm.trans (hF (U (j + 1)))
  change (∑ j ∈ Finset.range (2^n), ∫ u in (U j : ℝ)..(U (j + 1) : ℝ), F u) =
    ∫ u in (U 0 : ℝ)..(U (2^n) : ℝ), F u at hFtel
  rw [show U 0 = 0 from hU₀, show U (2^n) = min t T from hUend, NNReal.coe_zero] at hFtel
  change dist _ (∫ u in (0 : ℝ)..(min t T : ℝ≥0), F u) < ε
  rw [Real.dist_eq, dyadic_primitive_eq_cell_sum A K a hA ha, ← hFtel, ← Finset.sum_sub_distrib]
  have hcell (j : ℕ) (hj : j < 2^n) :
      |K (g j) * (∫ u in (U j : ℝ)..(U (j + 1) : ℝ), a u) -
      (∫ u in (U j : ℝ)..(U (j + 1) : ℝ), F u)| ≤
      (e * D) * ((U (j + 1) : ℝ) - (U j : ℝ)) := by
    have h0 : (U j : ℝ) ≤ (U (j + 1) : ℝ) := hU (Nat.le_succ _)
    have hint := (ha (U j)).symm.trans (ha (U (j + 1)))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hint.const_mul _)
      ((hF (U j)).symm.trans (hF (U (j + 1))))]
    change ‖∫ u in (U j : ℝ)..(U (j + 1) : ℝ), K (g j) * a u - F u‖ ≤ _
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (U j : ℝ))
      (b := (U (j + 1) : ℝ)) (C := e * D) (f := fun u => K (g j) * a u - F u) fun u hu => by
        rw [uIoc_of_le h0] at hu
        have hut : 0 ≤ u := (U j).coe_nonneg.trans hu.1.le
        have hg₀ : g j ≤ t := by
          by_contra! hjt
          have hcap : (U j : ℝ) = t := by simp [U, min_eq_left hjt.le]
          have hcap' : (U (j + 1) : ℝ) ≤ (t : ℝ) := min_le_left _ _
          linarith only [hcap,hcap',hu.1,hu.2]
        have hl : (g j : ℝ) ≤ u := by simpa [U, min_eq_right hg₀] using hu.1.le
        have hr : u ≤ (g (j + 1) : ℝ) := hu.2.trans (show U (j + 1) ≤ g (j + 1) from min_le_right _ _)
        have hend : g (j + 1) ≤ T := (monotone_martingaleDyadicTime T n hj).trans_eq (martingaleDyadicTime_end T n)
        have hgin : g j ∈ Icc 0 T := ⟨bot_le, (monotone_martingaleDyadicTime T n (Nat.le_succ _)).trans hend⟩
        have huin : u.toNNReal ∈ Icc 0 T := ⟨bot_le, by
          have hr' : u ≤ (T : ℝ) := hr.trans hend
          exact_mod_cast (show (u.toNNReal : ℝ) ≤ (T : ℝ) by rwa [Real.coe_toNNReal _ hut])⟩
        have hdist : dist (g j) u.toNNReal ≤ (T : ℝ) / (2 : ℝ)^n := by
          change |(g j : ℝ) - (u.toNNReal : ℝ)| ≤ _
          rw [Real.coe_toNNReal _ hut, abs_of_nonpos (sub_nonpos.mpr hl),
            ← martingaleDyadicTime_increment T n j]
          change -(↑(g j) - u) ≤ ↑(g (j + 1)) - ↑(g j)
          linarith only [hr]
        have hcoeff := (hδK _ hgin _ huin (hdist.trans_lt (hN n hn))).le
        rw [show K (g j) * a u - F u = (K (g j) - K u.toNNReal) * a u from by simp only [F, sub_mul], norm_mul]
        exact mul_le_mul hcoeff (haB u hut) (norm_nonneg _) he.le
    rwa [abs_of_nonneg (sub_nonneg.mpr h0)] at hbound
  have hh : |∑ j ∈ Finset.range (2^n), (K (g j) * (∫ u in (U j : ℝ)..(U (j + 1) : ℝ), a u) -
      (∫ u in (U j : ℝ)..(U (j + 1) : ℝ), F u))| ≤ e * D * (min t T : ℝ≥0) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (2^n), |K (g j) * (∫ u in (U j : ℝ)..(U (j + 1) : ℝ), a u) -
            (∫ u in (U j : ℝ)..(U (j + 1) : ℝ), F u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (2^n), (e * D) * ((U (j + 1) : ℝ) - (U j : ℝ)) :=
        Finset.sum_le_sum fun j hj => hcell j (Finset.mem_range.mp hj)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => (U j : ℝ))]
        rw [show U 0 = 0 from hU₀, show U (2^n) = min t T from hUend]
        simp
  exact (hh.trans (mul_le_mul_of_nonneg_left (show min t T ≤ T from min_le_right _ _) (by positivity))).trans_lt hsmall

end ISDE
