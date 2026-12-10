import ISDE.Probability.ContinuousMartingaleMesh
import ISDE.Probability.L2BoundedMartingaleLimit

/-! Taylor sums for continuous real martingales with deterministic linear
bracket. The square-sum estimate uses only second moments. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

section SquareEnergy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (q : ℝ≥0)
variable (hSquare : Martingale (fun t w => M t w ^ 2 - (q : ℝ) * (t : ℝ)) ℱ P)

include hSquare in
/-- The linear compensator and martingale integrability supply all fixed-time
second moments. -/
theorem memLp_of_deterministicBracket (hM : Martingale M ℱ P) (t : ℝ≥0) :
    MemLp (M t) 2 P := by
  apply (memLp_two_iff_integrable_sq (hM.integrable t).aestronglyMeasurable).mpr
  exact ((hSquare.integrable t).add (integrable_const ((q : ℝ) * (t : ℝ)))).congr
    (Eventually.of_forall fun w => by simp only [Pi.add_apply, sub_add_cancel])

include hSquare in
private theorem integral_sq_le_of_deterministicBracket (hM : Martingale M ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ w, M s w ^ 2 ∂P) ≤ ∫ w, M t w ^ 2 ∂P := by
  have h := hSquare.setIntegral_eq hst (@MeasurableSet.univ Ω (ℱ s))
  simp only [Measure.restrict_univ] at h
  rw [integral_sub (memLp_of_deterministicBracket ℱ M q hSquare hM s).integrable_sq
    (integrable_const _),
    integral_sub (memLp_of_deterministicBracket ℱ M q hSquare hM t).integrable_sq
      (integrable_const _)] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  have hq := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) q.coe_nonneg
  linarith only [h, hq]

private def clip (B x : ℝ) : ℝ := max (-B) (min B x)

private theorem abs_clip_le {B x : ℝ} (hB : 0 ≤ B) :
    |clip B x| ≤ B ∧ |clip B x| ≤ |x| := by
  constructor
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [abs_le]
    have h₁ : -|x| ≤ x := neg_abs_le x
    have h₂ : x ≤ |x| := le_abs_self x
    exact ⟨(le_min (by linarith [abs_nonneg x]) h₁).trans (le_max_right _ _),
      max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans h₂)⟩

include hSquare in
/-- The left-end stochastic sum with the martingale itself as multiplier
has finite second moment, bounded by the deterministic mesh length times
the terminal second moment and bracket rate. -/
theorem selfWeightedMesh_secondMoment_bound (hM : Martingale M ℱ P)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (N : ℕ) :
    let S := martingaleMeshIntegral M u (fun j => M (u j)) N
    Integrable (fun w => S w ^ 2) P ∧
      (∫ w, S w ^ 2 ∂P) ≤
        (q : ℝ) * ((u N : ℝ) - (u 0 : ℝ)) * ∫ w, M (u N) w ^ 2 ∂P := by
  let V (t : ℝ≥0) (_ : Ω) := (q : ℝ) * (t : ℝ)
  let ξ (B j : ℕ) (w : Ω) := clip (B : ℝ) (M (u j) w)
  let S (B : ℕ) := martingaleMeshIntegral M u (ξ B) N
  let U := martingaleMeshIntegral M u (fun j => M (u j)) N
  let D := (q : ℝ) * ((u N : ℝ) - (u 0 : ℝ)) * ∫ w, M (u N) w ^ 2 ∂P
  have h₂ := memLp_of_deterministicBracket ℱ M q hSquare hM
  have hξ (B j : ℕ) : StronglyMeasurable[ℱ (u j)] (ξ B j) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
      (hM.stronglyMeasurable (u j))
  have hξB (B j : ℕ) : ∀ᵐ w ∂P, ‖ξ B j w‖ ≤ ((B : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs, NNReal.coe_natCast] using
        (abs_clip_le (x := M (u j) w) (Nat.cast_nonneg B)).1
  have hξ2 (B j : ℕ) : MemLp (ξ B j) 2 P :=
    (h₂ (u j)).mono ((hξ B j).mono (ℱ.le (u j))).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        simpa only [Real.norm_eq_abs] using (abs_clip_le (x := M (u j) w) (Nat.cast_nonneg B)).2)
  have hξSq (B j : ℕ) (w : Ω) : ξ B j w ^ 2 ≤ M (u j) w ^ 2 := by
    have hh := (abs_clip_le (x := M (u j) w) (Nat.cast_nonneg B)).2
    calc
      ξ B j w ^ 2 = |ξ B j w| ^ 2 := (sq_abs _).symm
      _ ≤ |M (u j) w| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
      _ = _ := sq_abs _
  have hS₂ (B : ℕ) : MemLp (S B) 2 P :=
    memLp_martingaleMeshIntegral ℱ M h₂ u (ξ B) (hξ B) (B : ℝ≥0) (hξB B) N
  have hSBound (B : ℕ) : (∫ w, S B w ^ 2 ∂P) ≤ D := by
    have h := martingaleMeshIntegral_mixed_isometry ℱ M M V hM hM h₂ h₂
      (by simpa only [pow_two, V] using hSquare) u hu N (ξ B) (ξ B) (hξ B) (hξ B)
      (B : ℝ≥0) (B : ℝ≥0) (hξB B) (hξB B)
    simp only [← pow_two] at h
    rw [show (fun w => S B w ^ 2) = (fun w => martingaleMeshIntegral M u (ξ B) N w ^ 2)
      from rfl, h]
    let d (j : ℕ) := (q : ℝ) * (u (j+1) : ℝ) - (q : ℝ) * (u j : ℝ)
    have hd (j : ℕ) : 0 ≤ d j :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hu j.le_succ)) q.coe_nonneg)
    change (∫ w, ∑ j ∈ Finset.range N, ξ B j w ^ 2 * d j ∂P) ≤ D
    rw [integral_finsetSum _ (fun j _ => ((hξ2 B j).integrable_sq).mul_const (d j))]
    calc
      _ = ∑ j ∈ Finset.range N, d j * ∫ w, ξ B j w ^ 2 ∂P := by
        simp only [integral_mul_const]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ j ∈ Finset.range N, d j * ∫ w, M (u N) w ^ 2 ∂P := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (hd j)
        exact (integral_mono (hξ2 B j).integrable_sq (h₂ (u j)).integrable_sq
          (hξSq B j)).trans (integral_sq_le_of_deterministicBracket ℱ M q hSquare hM
            (hu (Finset.mem_range.mp hj).le))
      _ = D := by
        rw [← Finset.sum_mul]
        have hsum : (∑ j ∈ Finset.range N, d j) =
            (q : ℝ) * (u N : ℝ) - (q : ℝ) * (u 0 : ℝ) :=
          Finset.sum_range_sub (fun j => (q : ℝ) * (u j : ℝ)) N
        rw [hsum]
        dsimp only [D]
        ring
  have hmU : AEStronglyMeasurable U P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
    intro j _
    exact ((hM.stronglyMeasurable (u j)).mono (ℱ.le _)).mul
      (((hM.stronglyMeasurable (u (j+1))).mono (ℱ.le _)).sub
        ((hM.stronglyMeasurable (u j)).mono (ℱ.le _)))
  have hConv : ∀ᵐ w ∂P, Tendsto (fun B => S B w) atTop (𝓝 (U w)) := by
    filter_upwards with w
    apply tendsto_const_nhds.congr'
    have hh : ∀ᶠ B : ℕ in atTop, ∀ j ∈ Finset.range N, |M (u j) w| ≤ (B : ℝ) :=
      (eventually_all_finset _).2 fun j _ =>
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|M (u j) w|))
    filter_upwards [hh] with B hB
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hl,hr⟩ := abs_le.mp (hB j hj)
    simp only [ξ, clip, min_eq_right hr, max_eq_right hl]
  exact (l1_tendsto_of_ae_tendsto_of_uniform_secondMoment S U
    (fun B => (hS₂ B).aestronglyMeasurable) hmU hConv D
    (fun B => ⟨(hS₂ B).integrable_sq, hSBound B⟩)).1

end SquareEnergy

end ISDE
