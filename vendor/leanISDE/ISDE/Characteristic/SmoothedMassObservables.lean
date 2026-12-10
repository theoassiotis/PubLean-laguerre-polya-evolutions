import ISDE.PathConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Continuous regularizations of the excess mass on the enhanced positive
state space. Their quadratic behavior at zero makes the particle sums
continuous in the product topology at every positive regularization scale. -/

open Filter Finset Set
open scoped BigOperators NNReal Topology

namespace ISDE

/-- The logarithmic regularization of one particle's contribution to mass. -/
noncomputable def smoothedMassTerm (ε x : ℝ) : ℝ :=
  x - ε * Real.log (1 + x / ε)

/-- The rational regularization of one particle's contribution to mass. -/
noncomputable def smoothedTraceTerm (ε x : ℝ) : ℝ := x ^ 2 / (ε + x)

/-- The continuous logarithmic observation of the enhanced excess mass. -/
noncomputable def smoothedMassDefect (ε : ℝ) (a : OmegaPlus) : ℝ :=
  (gamma a : ℝ) - ∑' i, smoothedMassTerm ε ((particles a).val i)

/-- The continuous rational observation of the enhanced excess mass. -/
noncomputable def smoothedTraceTail (ε : ℝ) (a : OmegaPlus) : ℝ :=
  (gamma a : ℝ) - ∑' i, smoothedTraceTerm ε ((particles a).val i)

theorem smoothedMassTerm_nonneg {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    0 ≤ smoothedMassTerm ε x := by
  have hpos : 0 < 1 + x / ε := by positivity
  have hlog := Real.log_le_sub_one_of_pos hpos
  have heq : ε * (1 + x / ε - 1) = x := by field_simp; ring
  have h := mul_le_mul_of_nonneg_left hlog hε.le
  rw [heq] at h
  exact sub_nonneg.mpr h

theorem smoothedMassTerm_le_self {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    smoothedMassTerm ε x ≤ x := by
  have hlog : 0 ≤ Real.log (1 + x / ε) := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hx hε.le))
  exact sub_le_self _ (mul_nonneg hε.le hlog)

theorem smoothedTraceTerm_nonneg {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    0 ≤ smoothedTraceTerm ε x := div_nonneg (sq_nonneg x) (by linarith)

theorem smoothedTraceTerm_le_self {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    smoothedTraceTerm ε x ≤ x := by
  apply (div_le_iff₀ (by linarith : 0 < ε + x)).mpr
  nlinarith [mul_nonneg hε.le hx]

theorem smoothedMassTerm_le_smoothedTraceTerm {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    smoothedMassTerm ε x ≤ smoothedTraceTerm ε x := by
  have hpos : 0 < 1 + x / ε := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have heq : ε * (1 - (1 + x / ε)⁻¹) = x - x ^ 2 / (ε + x) := by
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_left hlog hε.le
  rw [heq] at h
  unfold smoothedMassTerm smoothedTraceTerm
  linarith

theorem smoothedTraceTerm_le_quadratic {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    smoothedTraceTerm ε x ≤ x ^ 2 / ε :=
  div_le_div_of_nonneg_left (sq_nonneg x) hε (by linarith)

theorem smoothedMassTerm_le_quadratic {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    smoothedMassTerm ε x ≤ x ^ 2 / ε :=
  (smoothedMassTerm_le_smoothedTraceTerm hε hx).trans (smoothedTraceTerm_le_quadratic hε hx)

theorem summable_smoothedMassTerm {ε : ℝ} (hε : 0 < ε) (a : OmegaPlus) :
    Summable (fun i => smoothedMassTerm ε ((particles a).val i)) :=
  (summable_particles a).of_nonneg_of_le
    (fun i => smoothedMassTerm_nonneg hε ((particles a).property.2 i))
    (fun i => smoothedMassTerm_le_self hε ((particles a).property.2 i))

theorem summable_smoothedTraceTerm {ε : ℝ} (hε : 0 < ε) (a : OmegaPlus) :
    Summable (fun i => smoothedTraceTerm ε ((particles a).val i)) :=
  (summable_particles a).of_nonneg_of_le
    (fun i => smoothedTraceTerm_nonneg hε ((particles a).property.2 i))
    (fun i => smoothedTraceTerm_le_self hε ((particles a).property.2 i))

theorem smoothedMassDefect_nonneg {ε : ℝ} (hε : 0 < ε) (a : OmegaPlus) :
    0 ≤ smoothedMassDefect ε a := by
  apply sub_nonneg.mpr
  exact ((summable_smoothedMassTerm hε a).tsum_le_tsum
    (fun i => smoothedMassTerm_le_self hε ((particles a).property.2 i))
    (summable_particles a)).trans (mass_le_gamma a)

theorem smoothedMassDefect_le_gamma {ε : ℝ} (hε : 0 < ε) (a : OmegaPlus) :
    smoothedMassDefect ε a ≤ (gamma a : ℝ) :=
  sub_le_self _ (tsum_nonneg fun i => smoothedMassTerm_nonneg hε ((particles a).property.2 i))

theorem smoothedTraceTail_nonneg {ε : ℝ} (hε : 0 < ε) (a : OmegaPlus) :
    0 ≤ smoothedTraceTail ε a := by
  apply sub_nonneg.mpr
  exact ((summable_smoothedTraceTerm hε a).tsum_le_tsum
    (fun i => smoothedTraceTerm_le_self hε ((particles a).property.2 i))
    (summable_particles a)).trans (mass_le_gamma a)

theorem smoothedTraceTail_le_gamma {ε : ℝ} (hε : 0 < ε) (a : OmegaPlus) :
    smoothedTraceTail ε a ≤ (gamma a : ℝ) :=
  sub_le_self _ (tsum_nonneg fun i => smoothedTraceTerm_nonneg hε ((particles a).property.2 i))

theorem excessMass_le_smoothedTraceTail {ε : ℝ} (hε : 0 < ε) (a : OmegaPlus) :
    (gamma a : ℝ) - mass (particles a) ≤ smoothedTraceTail ε a := by
  apply sub_le_sub_left
  exact (summable_smoothedTraceTerm hε a).tsum_le_tsum
    (fun i => smoothedTraceTerm_le_self hε ((particles a).property.2 i)) (summable_particles a)

theorem smoothedTraceTail_le_smoothedMassDefect {ε : ℝ} (hε : 0 < ε) (a : OmegaPlus) :
    smoothedTraceTail ε a ≤ smoothedMassDefect ε a := by
  apply sub_le_sub_left
  exact (summable_smoothedMassTerm hε a).tsum_le_tsum
    (fun i => smoothedMassTerm_le_smoothedTraceTerm hε ((particles a).property.2 i))
    (summable_smoothedTraceTerm hε a)

theorem excessMass_le_smoothedMassDefect {ε : ℝ} (hε : 0 < ε) (a : OmegaPlus) :
    (gamma a : ℝ) - mass (particles a) ≤ smoothedMassDefect ε a :=
  (excessMass_le_smoothedTraceTail hε a).trans (smoothedTraceTail_le_smoothedMassDefect hε a)

private theorem particle_quadratic_rank_bound (a : OmegaPlus) {M : ℝ}
    (ha : (gamma a : ℝ) ≤ M) (i : ℕ) :
    (particles a).val i ^ 2 ≤ M ^ 2 / (((i : ℝ) + 1) ^ 2) := by
  have hM : 0 ≤ M := (gamma a).coe_nonneg.trans ha
  have hi : 0 < (i : ℝ) + 1 := by positivity
  have hx : (particles a).val i ≤ M / ((i : ℝ) + 1) := by
    apply (le_div_iff₀ hi).mpr
    rw [mul_comm]
    exact (rank_mul_particle_le_gamma a i).trans ha
  have hs := mul_self_le_mul_self ((particles a).property.2 i) hx
  simpa [pow_two, div_mul_div_comm] using hs

private theorem summable_rankQuadratic (C : ℝ) :
    Summable (fun i : ℕ => C / (((i : ℝ) + 1) ^ 2)) := by
  have hs : Summable (fun i : ℕ => 1 / (i : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left C
  simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using ht

/-- A continuous scalar observation bounded quadratically at zero has a
continuous particle sum on the enhanced state space. -/
theorem continuous_tsum_particle_of_quadratic_bound {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, 0 ≤ x → ‖f x‖ ≤ C * x ^ 2) :
    Continuous (fun a : OmegaPlus => ∑' i, f ((particles a).val i)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let M : ℝ := (gamma a : ℝ) + 1
  let S : Set OmegaPlus := {b | (gamma b : ℝ) ≤ M}
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcoord (i : ℕ) : Continuous (fun a : OmegaPlus => (particles a).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)
  have hs : ContinuousOn (fun b : OmegaPlus => ∑' i, f ((particles b).val i)) S := by
    apply continuousOn_tsum (u := fun i : ℕ => C * M ^ 2 / (((i : ℝ)+1)^2))
    · intro i
      exact hf.comp (hcoord i).continuousOn (fun b _ => (particles b).property.2 i)
    · exact summable_rankQuadratic _
    · intro i b hb
      have hb' : (gamma b : ℝ) ≤ M := hb
      calc
        _ ≤ C * (particles b).val i ^ 2 := hbound _ ((particles b).property.2 i)
        _ ≤ C * (M ^ 2 / (((i : ℝ)+1)^2)) :=
          mul_le_mul_of_nonneg_left (particle_quadratic_rank_bound b hb' i) hC
        _ = _ := by ring
  apply hs.continuousAt
  have hlt : (gamma a : ℝ) < M := by dsimp [M]; linarith
  exact mem_of_superset
    (((continuous_subtype_val.comp continuous_gamma).continuousAt).preimage_mem_nhds
      (Iio_mem_nhds hlt)) (fun b (h : (gamma b : ℝ) < M) => h.le)

theorem continuous_smoothedMassDefect {ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothedMassDefect ε) := by
  have hf : ContinuousOn (smoothedMassTerm ε) (Ici 0) := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hc : ContinuousWithinAt (fun y : ℝ => 1 + y / ε) (Ici 0) x :=
      continuousWithinAt_const.add (continuousWithinAt_id.div_const ε)
    have harg : 1 + x / ε ≠ 0 := ne_of_gt (by positivity)
    exact continuousWithinAt_id.sub (continuousWithinAt_const.mul (hc.log harg))
  have hs := continuous_tsum_particle_of_quadratic_bound hf
    (C := ε⁻¹) (inv_nonneg.mpr hε.le) (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothedMassTerm_nonneg hε hx)]
      simpa [div_eq_mul_inv, mul_comm] using smoothedMassTerm_le_quadratic hε hx)
  exact (continuous_subtype_val.comp continuous_gamma).sub hs

theorem continuous_smoothedTraceTail {ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothedTraceTail ε) := by
  have hf : ContinuousOn (smoothedTraceTerm ε) (Ici 0) := by
    intro x hx
    exact (continuousWithinAt_id.pow 2).div
      (continuousWithinAt_const.add continuousWithinAt_id) (by linarith [mem_Ici.mp hx])
  have hs := continuous_tsum_particle_of_quadratic_bound hf
    (C := ε⁻¹) (inv_nonneg.mpr hε.le) (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothedTraceTerm_nonneg hε hx)]
      simpa [div_eq_mul_inv, mul_comm] using smoothedTraceTerm_le_quadratic hε hx)
  exact (continuous_subtype_val.comp continuous_gamma).sub hs

theorem tendsto_smoothedMassTerm_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun ε => smoothedMassTerm ε x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  by_cases hx0 : x = 0
  · simp [hx0, smoothedMassTerm]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun ε : ℝ => ε * Real.log (ε+x)) (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto (fun ε : ℝ => ε+x) (𝓝[>] 0) (𝓝 x) := by simpa using he.add_const x
    simpa using he.mul ((Real.continuousAt_log hxpos.ne').tendsto.comp ha)
  have hs : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hprod : Tendsto (fun ε : ℝ => ε * Real.log (1+x/ε)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun ε : ℝ => ε * Real.log (ε+x) - ε * Real.log ε)
        (𝓝[>] 0) (𝓝 0) := by simpa using hl.sub hs
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hr : 1 + x/ε = (ε+x)/ε := by field_simp
    rw [hr, Real.log_div (by linarith : ε+x ≠ 0) hε.ne']
    ring
  simpa [smoothedMassTerm] using tendsto_const_nhds.sub hprod

theorem tendsto_smoothedTraceTerm_zero {x : ℝ} (_hx : 0 ≤ x) :
    Tendsto (fun ε => smoothedTraceTerm ε x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  by_cases hx0 : x = 0
  · simp [hx0, smoothedTraceTerm]
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := x ^ 2)).div (he.add_const x) (by simpa using hx0)
  convert h using 1
  · rfl
  · simp [hx0, pow_two]

/-- Both continuous observations approach the actual enhanced excess mass
as the regularization decreases to zero through positive values. -/
theorem tendsto_smoothedMassDefect_zero (a : OmegaPlus) :
    Tendsto (fun ε => smoothedMassDefect ε a) (𝓝[>] (0 : ℝ))
      (𝓝 ((gamma a : ℝ) - mass (particles a))) := by
  have hs := tendsto_tsum_of_dominated_convergence (summable_particles a)
    (fun i => tendsto_smoothedMassTerm_zero ((particles a).property.2 i))
    (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ‖smoothedMassTerm ε ((particles a).val i)‖ ≤
      (particles a).val i from by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) i
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothedMassTerm_nonneg hε ((particles a).property.2 i))]
      exact smoothedMassTerm_le_self hε ((particles a).property.2 i))
  exact tendsto_const_nhds.sub hs

theorem tendsto_smoothedTraceTail_zero (a : OmegaPlus) :
    Tendsto (fun ε => smoothedTraceTail ε a) (𝓝[>] (0 : ℝ))
      (𝓝 ((gamma a : ℝ) - mass (particles a))) := by
  have hs := tendsto_tsum_of_dominated_convergence (summable_particles a)
    (fun i => tendsto_smoothedTraceTerm_zero ((particles a).property.2 i))
    (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ‖smoothedTraceTerm ε ((particles a).val i)‖ ≤
      (particles a).val i from by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) i
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothedTraceTerm_nonneg hε ((particles a).property.2 i))]
      exact smoothedTraceTerm_le_self hε ((particles a).property.2 i))
  exact tendsto_const_nhds.sub hs

private theorem tsum_particle_embedScaled {N : ℕ} (x : WFin N) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑' i, f ((particles (embedScaled x)).val i)) = ∑ i : Fin N, f (x.val i) := by
  calc
    _ = ∑ i ∈ Finset.range N, f (pad x i) := tsum_eq_sum fun i hi => by
      rw [pad, dite_eq_right (fun h => hi (Finset.mem_range.mpr h)), hf]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [pad, dite_eq_left i.isLt]

/-- The finite logarithmic observable is the sum of its literal particle
regularizations, since the finite embedding has exact trace. -/
theorem smoothedMassDefect_embedScaled {N : ℕ} (ε : ℝ) (x : WFin N) :
    smoothedMassDefect ε (embedScaled x) =
      ∑ i : Fin N, ε * Real.log (1 + x.val i / ε) := by
  unfold smoothedMassDefect
  rw [gamma_embedScaled, tsum_particle_embedScaled x _ (by simp [smoothedMassTerm])]
  simp only [smoothedMassTerm, Finset.sum_sub_distrib]
  ring

theorem smoothedTraceTail_embedScaled {N : ℕ} {ε : ℝ} (hε : 0 < ε) (x : WFin N) :
    smoothedTraceTail ε (embedScaled x) = ∑ i : Fin N, ε * x.val i / (ε + x.val i) := by
  unfold smoothedTraceTail
  rw [gamma_embedScaled, tsum_particle_embedScaled x _ (by simp [smoothedTraceTerm]),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold smoothedTraceTerm
  field_simp [show ε + x.val i ≠ 0 by linarith [x.property.2 i]]
  ring

end ISDE
