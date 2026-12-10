import ISDE.Characteristic.ReverseCharacteristic
import Mathlib.Topology.MetricSpace.Algebra

/-! Removing one scaled particle preserves the enhanced topology after
subtracting that particle from the total mass. The squared products in
(129) then converge by Proposition 4.2. -/

open Filter Finset Set Topology
open scoped Topology

namespace ISDE

private def skipIndex (i j : ℕ) : ℕ := if j < i then j else j + 1

private theorem strictMono_skipIndex (i : ℕ) : StrictMono (skipIndex i) := by
  intro j k hjk
  unfold skipIndex
  split_ifs <;> omega

private theorem skipIndex_ne (i j : ℕ) : skipIndex i j ≠ i := by
  unfold skipIndex
  split_ifs <;> omega

private theorem particle_le_gamma (a : OmegaPlus) (i : ℕ) :
    (particles a).val i ≤ (gamma a : ℝ) := by
  simpa using ((summable_particles a).sum_le_tsum {i}
    (fun j _ => (particles a).property.2 j)).trans (mass_le_gamma a)

/-- Remove index `i`, subtracting its value from the enhanced mass. -/
noncomputable def omitParticle (i : ℕ) (a : OmegaPlus) : OmegaPlus :=
  ⟨(⟨fun j => (particles a).val (skipIndex i j),
      fun _ _ h => (particles a).property.1 ((strictMono_skipIndex i).monotone h),
      fun j => (particles a).property.2 (skipIndex i j)⟩,
    ⟨(gamma a : ℝ) - (particles a).val i, sub_nonneg.mpr (particle_le_gamma a i)⟩), by
    intro n
    let s := (range n).image (skipIndex i)
    have hi : i ∉ s := by
      rintro h
      obtain ⟨j, _, hji⟩ := mem_image.mp h
      exact skipIndex_ne i j hji
    have h := ((summable_particles a).sum_le_tsum (insert i s)
      (fun j _ => (particles a).property.2 j)).trans (mass_le_gamma a)
    rw [sum_insert hi, sum_image ((strictMono_skipIndex i).injective.injOn)] at h
    change (∑ j ∈ range n, (particles a).val (skipIndex i j)) ≤
      (gamma a : ℝ) - (particles a).val i
    linarith⟩

@[simp] theorem gamma_omitParticle (i : ℕ) (a : OmegaPlus) :
    (gamma (omitParticle i a) : ℝ) = (gamma a : ℝ) - (particles a).val i := rfl

theorem particles_omitParticle_of_lt {i j : ℕ} (h : j < i) (a : OmegaPlus) :
    (particles (omitParticle i a)).val j = (particles a).val j :=
  congrArg (particles a).val (ite_eq_left h)

theorem particles_omitParticle_of_le {i j : ℕ} (h : i ≤ j) (a : OmegaPlus) :
    (particles (omitParticle i a)).val j = (particles a).val (j+1) :=
  congrArg (particles a).val (ite_eq_right (not_lt.mpr h))

/-- Summing a function that vanishes at the omitted particle is the same
before and after reindexing. -/
theorem tsum_omitParticle_coordinates {E : Type*} [NormedAddCommGroup E]
    (i : ℕ) (a : OmegaPlus) (f : ℝ → E) (hi : f ((particles a).val i) = 0) :
    (∑' j, f ((particles (omitParticle i a)).val j)) = ∑' j, f ((particles a).val j) := by
  change (∑' j, f ((particles a).val (skipIndex i j))) = _
  apply (strictMono_skipIndex i).injective.tsum_eq (f := fun j => f ((particles a).val j))
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    exact hj hi
  by_cases hj' : j < i
  · exact ⟨j, ite_eq_left hj'⟩
  · refine ⟨j-1, ?_⟩
    unfold skipIndex
    rw [ite_eq_right (by omega)]
    omega

theorem continuous_omitParticle (i : ℕ) : Continuous (omitParticle i) := by
  let h (j : ℕ) : Continuous (fun a : OmegaPlus => (particles a).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_particles)
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (continuous_pi fun j => h (skipIndex i j)).subtype_mk _
  · exact ((continuous_subtype_val.comp continuous_gamma).sub (h i)).subtype_mk _

/-- Remove index `i` from a row in the scaled coordinates. -/
def omitFiniteParticle {N : ℕ} (i : Fin (N+1)) (x : WFin (N+1)) : WFin N :=
  ⟨fun j => x.val (i.succAbove j), fun _ _ h => x.property.1 ((Fin.strictMono_succAbove i).monotone h),
    fun j => x.property.2 (i.succAbove j)⟩

private theorem val_succAbove_skipIndex {N : ℕ} (i : Fin (N+1)) (j : Fin N) :
    (i.succAbove j).val = skipIndex i.val j.val := by
  by_cases hj : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt i j hj]
    exact (ite_eq_left hj).symm
  · rw [Fin.succAbove_of_le_castSucc i j (Nat.le_of_not_gt hj)]
    exact (ite_eq_right hj).symm

@[simp] theorem embedScaled_omitFiniteParticle {N : ℕ} (i : Fin (N+1)) (x : WFin (N+1)) :
    embedScaled (omitFiniteParticle i x) = omitParticle i.val (embedScaled x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext j
    change pad (omitFiniteParticle i x) j = pad x (skipIndex i.val j)
    by_cases hj : j < N
    · have hk : skipIndex i.val j < N+1 :=
        val_succAbove_skipIndex i ⟨j,hj⟩ ▸ (i.succAbove ⟨j,hj⟩).isLt
      simp only [pad, dite_eq_left hj, dite_eq_left hk, omitFiniteParticle]
      exact congrArg x.val (Fin.ext (val_succAbove_skipIndex i ⟨j,hj⟩))
    · have hk : ¬skipIndex i.val j < N+1 := by
        have hi := i.isLt
        unfold skipIndex
        split_ifs <;> omega
      simp [pad, hj, hk]
  · apply Subtype.ext
    change (gamma (embedScaled (omitFiniteParticle i x)) : ℝ) =
      (gamma (omitParticle i.val (embedScaled x)) : ℝ)
    rw [gamma_omitParticle, gamma_embedScaled, gamma_embedScaled]
    change (∑ j : Fin N, x.val (i.succAbove j)) = (∑ j : Fin (N+1), x.val j) - pad x i.val
    rw [Fin.sum_univ_succAbove x.val i, pad, dite_eq_left i.isLt, add_sub_cancel_left]

/-- The actual squared polynomial with index `i` omitted in (129). -/
noncomputable def omittedCharacteristicSquare {N : ℕ} (i : Fin (N+1)) (x : WFin (N+1))
    (z : ℂ) : ℂ := ∏ j : Fin (N+1), if j = i then 1 else (1 - (x.val j : ℂ) * z)^2

theorem omittedCharacteristicSquare_eq {N : ℕ} (i : Fin (N+1)) (x : WFin (N+1)) (z : ℂ) :
    omittedCharacteristicSquare i x z = reverseCharacteristic (omitFiniteParticle i x) z ^ 2 := by
  unfold omittedCharacteristicSquare
  rw [Fin.prod_univ_succAbove _ i, ite_eq_left rfl, one_mul]
  simp only [Fin.succAbove_ne, ite_false, reverseCharacteristic, omitFiniteParticle, Finset.prod_pow]

/-- The positive characteristic-polynomial convergence with one omitted
particle and squared factors, exactly in the normalization of (129). -/
theorem tendstoLocallyUniformlyOn_omittedCharacteristicSquare {N : ℕ → ℕ} {i : ℕ}
    (x : (n : ℕ) → WFin (N n+1)) (indexExists : ∀ n, i < N n+1) (a : OmegaPlus)
    (hx : Tendsto (fun n => embedScaled (x n)) atTop (𝓝 a)) :
    TendstoLocallyUniformlyOn (fun n => omittedCharacteristicSquare ⟨i,indexExists n⟩ (x n))
      (fun z => positiveEntire (omitParticle i a) z ^ 2) atTop univ := by
  have h := tendstoLocallyUniformlyOn_reverseCharacteristic
    (fun n => omitFiniteParticle ⟨i,indexExists n⟩ (x n)) (omitParticle i a) (by
    simp only [embedScaled_omitFiniteParticle]
    exact ((continuous_omitParticle i).tendsto a).comp hx)
  have hc := (differentiable_positiveEntire (omitParticle i a)).continuous.continuousOn (s := (univ : Set ℂ))
  have hm := h.mul₀ h hc hc
  change TendstoLocallyUniformlyOn
    (fun n z => reverseCharacteristic (omitFiniteParticle ⟨i,indexExists n⟩ (x n)) z *
      reverseCharacteristic (omitFiniteParticle ⟨i,indexExists n⟩ (x n)) z)
    (fun z => positiveEntire (omitParticle i a) z * positiveEntire (omitParticle i a) z) atTop univ at hm
  have he : (fun n => omittedCharacteristicSquare ⟨i,indexExists n⟩ (x n)) =
      (fun n z => reverseCharacteristic (omitFiniteParticle ⟨i,indexExists n⟩ (x n)) z ^ 2) := by
    funext n z
    exact omittedCharacteristicSquare_eq ⟨i,indexExists n⟩ (x n) z
  rw [he]
  simpa only [pow_two] using hm

end ISDE
