import ISDE.Characteristic.LocalResidualMartingales

/-! Trace localization and the square-tail estimate used in (131)–(133).
The energy of any finite tail sum is controlled by the same trace cap,
independently of the largest label in that sum. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal

/-- The trace coordinate of a canonical trajectory as a continuous real
path. -/
def enhancedTracePath (p : Path OmegaPlus) : Path ℝ :=
  (⟨fun a => (gamma a : ℝ), continuous_subtype_val.comp continuous_gamma⟩ : C(OmegaPlus, ℝ)).comp p

noncomputable def traceExitSensor (R : ℝ) (t : Time) (p : Path OmegaPlus) : ℝ :=
  R - enhancedTracePath p t

theorem stronglyAdapted_traceExitSensor (R : ℝ) : StronglyAdapted pathFiltration (traceExitSensor R) := by
  intro t
  have he : StronglyAdapted pathFiltration (fun s (p : Path OmegaPlus) => p s) :=
    Filtration.stronglyAdapted_natural (fun s => (ContinuousMap.measurable_eval s).stronglyMeasurable)
  exact stronglyMeasurable_const.sub
    ((continuous_subtype_val.comp continuous_gamma).comp_stronglyMeasurable (he t))

theorem continuous_traceExitSensor (R : ℝ) (p : Path OmegaPlus) :
    Continuous (fun t => traceExitSensor R t p) :=
  continuous_const.sub (enhancedTracePath p).continuous

theorem trace_le_before_raw_traceExit (R : ℝ) (T : Time) (p : Path OmegaPlus)
    (h₀ : (gamma (p 0) : ℝ) ≤ R) (u : Time)
    (hu : u ≤ boundedClosedExitTime (traceExitSensor R) T p) : (gamma (p u) : ℝ) ≤ R :=
  sub_nonneg.mp (boundedClosedExitTime_nonneg_through (traceExitSensor R) T p
    (continuous_traceExitSensor R p) (sub_nonneg.mpr h₀) u hu)

theorem raw_traceExit_eq_cappedUpwardHitTime (R : ℝ) (T : Time) (p : Path OmegaPlus) :
    boundedClosedExitTime (traceExitSensor R) T p = cappedUpwardHitTime T R (enhancedTracePath p) :=
  boundedClosedExitTime_eq_cappedUpwardHitTime enhancedTracePath T R p

/-- The square summability bound for an arbitrary finite set of labels
starting at rank at least k. -/
theorem sum_particle_sq_le_of_tail (a : OmegaPlus) (J : Finset ℕ) (k : ℕ)
    (hJ : ∀ i ∈ J, k ≤ i) {R : ℝ} (hR : (gamma a : ℝ) ≤ R) :
    (∑ i ∈ J, (particles a).val i ^ 2) ≤ R^2 / ((k:ℝ)+1) := by
  have hs : Summable (fun i : ℕ => (particles a).val (i+k) ^ 2) :=
    (summable_nat_add_iff k).mpr (summable_particle_sq a)
  calc
    _ = ∑ i ∈ J.image (fun i => i-k), (particles a).val (i+k) ^ 2 := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun i hi => by rw [Nat.sub_add_cancel (hJ i hi)]
      · intro i hi j hj he
        have hki := hJ i hi
        have hkj := hJ j hj
        dsimp only at he
        omega
    _ ≤ ∑' i : ℕ, (particles a).val (i+k) ^ 2 :=
      hs.sum_le_tsum _ (fun i _ => sq_nonneg _)
    _ ≤ _ := tsum_particle_sq_tail_le a k hR

/-- Sum of the diagonal covariance primitives over the chosen finite
set of labels. -/
noncomputable def residualEnergy (J : Finset ℕ) (t : Time) (p : Path OmegaPlus) : ℝ :=
  ∑ i ∈ J, enhancedParticleBracket i i t p

@[simp] theorem enhancedParticleBracket_zero (i j : ℕ) (p : Path OmegaPlus) :
    enhancedParticleBracket i j 0 p = 0 := by simp [enhancedParticleBracket]

theorem residualEnergy_le_of_trace_bound (J : Finset ℕ) (k : ℕ)
    (hJ : ∀ i ∈ J, k ≤ i) (p : Path OmegaPlus) (t : Time) {R : ℝ}
    (hTrace : ∀ u ≤ t, (gamma (p u) : ℝ) ≤ R) :
    residualEnergy J t p ≤ (t:ℝ) * (R^2/((k:ℝ)+1)) := by
  have hInt (i : ℕ) : Continuous (fun r : ℝ => (particles (p r.toNNReal)).val i ^ 2) :=
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)).comp
      (p.continuous.comp continuous_real_toNNReal)).pow 2
  have he (i : ℕ) : enhancedParticleBracket i i t p =
      ∫ r in (0:ℝ)..(t:ℝ), (particles (p r.toNNReal)).val i ^ 2 := by
    simp only [enhancedParticleBracket, ite_true, pow_two]
  simp only [residualEnergy,he]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (hInt i).intervalIntegrable _ _)]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (t:ℝ)) (C := R^2/((k:ℝ)+1))
    (f := fun r => ∑ i ∈ J, (particles (p r.toNNReal)).val i ^ 2) (by
      intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      exact sum_particle_sq_le_of_tail (p r.toNNReal) J k hJ
        (hTrace _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)))
  rw [sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm] at hi
  exact (le_abs_self _).trans hi

theorem sum_compensatedResidualProduct (J : Finset ℕ)
    (Y : ℕ → Time → Path OmegaPlus → ℝ) (t : Time) (p : Path OmegaPlus) :
    (∑ i ∈ J, ∑ j ∈ J, compensatedResidualProduct Y i j t p) =
      (∑ i ∈ J, Y i t p)^2 - residualEnergy J t p := by
  simp only [compensatedResidualProduct, Finset.sum_sub_distrib]
  rw [pow_two, Finset.sum_mul]
  congr 1
  · simp only [Finset.mul_sum]
  · unfold residualEnergy
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      simp [enhancedParticleBracket, Ne.symm hj]
    · exact fun hi' => (hi' hi).elim

end ISDE
