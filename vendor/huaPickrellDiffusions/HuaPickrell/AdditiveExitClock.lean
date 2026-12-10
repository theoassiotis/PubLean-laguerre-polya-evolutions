module

public import HuaPickrell.CoerciveBarrier
public import LaguerreEvolution.Internal.JacobiClosedGapExit
import Mathlib.Tactic

/-! Joint radial and signed-gap closed exits of additive paths. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology

namespace HuaPickrell

open LaguerreGeneral.Internal

variable {n : ℕ}

/-- A signed gap is used so that the first exit is detected before the row can change order. -/
noncomputable def additiveExitSensor (ε R : ℝ) (z : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Option (Fin n × Fin n) =>
    match p with
    | none => R - additiveRadiusSq z
    | some (i, j) => if i < j then z j - z i - ε else 1)

theorem continuous_additiveExitSensor (ε R : ℝ) :
    Continuous (additiveExitSensor ε R : (Fin n → ℝ) → ℝ) := by
  unfold additiveExitSensor
  apply Continuous.finset_inf'_apply
  rintro (_ | ⟨i, j⟩) _
  · exact continuous_const.sub additiveRadiusSq_contDiff.continuous
  · by_cases h : i < j
    · simp only [ite_eq_left h]
      exact ((continuous_apply j).sub (continuous_apply i)).sub continuous_const
    · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : Fin n → ℝ => (1 : ℝ)))

theorem additiveExitSensor_nonneg_iff (ε R : ℝ) (z : Fin n → ℝ) :
    0 ≤ additiveExitSensor ε R z ↔ additiveRadiusSq z ≤ R ∧
      ∀ i j : Fin n, i < j → ε ≤ z j - z i := by
  rw [additiveExitSensor, Finset.le_inf'_iff]
  constructor
  · intro h
    refine ⟨sub_nonneg.mp (h none (Finset.mem_univ _)), fun i j hij => ?_⟩
    have hi := h (some (i, j)) (Finset.mem_univ _)
    simpa only [ite_eq_left hij, sub_nonneg] using hi
  · rintro ⟨hR, hgap⟩ (_ | ⟨i, j⟩) _
    · exact sub_nonneg.mpr hR
    · by_cases hij : i < j
      · simpa only [ite_eq_left hij, sub_nonneg] using hgap i j hij
      · simp [ite_eq_right hij]

theorem additiveExitSensor_pos_iff (ε R : ℝ) (z : Fin n → ℝ) :
    0 < additiveExitSensor ε R z ↔ additiveRadiusSq z < R ∧
      ∀ i j : Fin n, i < j → ε < z j - z i := by
  rw [additiveExitSensor, Finset.lt_inf'_iff]
  constructor
  · intro h
    refine ⟨sub_pos.mp (h none (Finset.mem_univ _)), fun i j hij => ?_⟩
    have hi := h (some (i, j)) (Finset.mem_univ _)
    simpa only [ite_eq_left hij, sub_pos] using hi
  · rintro ⟨hR, hgap⟩ (_ | ⟨i, j⟩) _
    · exact sub_pos.mpr hR
    · by_cases hij : i < j
      · simpa only [ite_eq_left hij, sub_pos] using hgap i j hij
      · simp [ite_eq_right hij]

theorem additiveExitSensor_le_gap (ε R : ℝ) (z : Fin n → ℝ) {i j : Fin n}
    (hij : i < j) : additiveExitSensor ε R z ≤ z j - z i - ε := by
  by_contra! h
  rw [additiveExitSensor, Finset.lt_inf'_iff] at h
  have hh := h (some (i, j)) (Finset.mem_univ _)
  simp only [ite_eq_left hij] at hh
  linarith only [hh]

theorem exists_positive_uniform_gap (z : Fin n → ℝ) (hz : StrictMono z) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j : Fin n, i < j → η ≤ z j - z i := by
  let R := additiveRadiusSq z + 1
  let η := additiveExitSensor 0 R z
  have hη : 0 < η := (additiveExitSensor_pos_iff 0 R z).mpr
    ⟨lt_add_one _, fun i j hij => sub_pos.mpr (hz hij)⟩
  refine ⟨η, hη, fun i j hij => ?_⟩
  simpa only [sub_zero] using additiveExitSensor_le_gap 0 R z hij

theorem additiveExitSensor_contact (ε R : ℝ) (z : Fin n → ℝ)
    (h : additiveExitSensor ε R z = 0) : additiveRadiusSq z = R ∨
      ∃ i j : Fin n, i < j ∧ z j - z i = ε := by
  obtain ⟨hR, hG⟩ := (additiveExitSensor_nonneg_iff ε R z).mp h.ge
  by_contra! hn
  have hp := (additiveExitSensor_pos_iff ε R z).mpr
    ⟨lt_of_le_of_ne hR hn.1, fun i j hij => lt_of_le_of_ne (hG i j hij) (hn.2 i j hij).symm⟩
  rw [h] at hp
  exact (lt_irrefl (0 : ℝ)) hp

theorem additiveExitSensor_safe_prefix {Ω : Type*} {X : Time → Ω → Fin n → ℝ}
    (ε R : ℝ) (T : Time) (ω : Ω) (hc : Continuous (fun t => X t ω))
    (h0 : 0 ≤ additiveExitSensor ε R (X 0 ω))
    {t : Time} (ht : t ≤ boundedClosedExitTime (fun u w => additiveExitSensor ε R (X u w)) T ω) :
    additiveRadiusSq (X t ω) ≤ R ∧ ∀ i j : Fin n, i < j → ε ≤ X t ω j - X t ω i :=
  (additiveExitSensor_nonneg_iff ε R _).mp
    (boundedClosedExitTime_nonneg_through _ T ω ((continuous_additiveExitSensor ε R).comp hc) h0 t ht)

theorem additiveExitBarrier_ge_at_contact {Ω : Type*} {X : Time → Ω → Fin n → ℝ}
    (ε R : ℝ) (hε : 0 < ε) (T : Time) (ω : Ω) (hc : Continuous (fun t => X t ω))
    (h0 : 0 ≤ additiveExitSensor ε R (X 0 ω))
    (hHit : ω ∈ closedPrefixEvent (fun u w => additiveExitSensor ε R (X u w)) T) :
    let τ := boundedClosedExitTime (fun u w => additiveExitSensor ε R (X u w)) T ω
    min (Real.log (1 + R)) (-Real.log ε) ≤ additiveExitBarrier (X τ ω) := by
  let S := fun u w => additiveExitSensor ε R (X u w)
  let τ := boundedClosedExitTime S T ω
  obtain ⟨hRad, hgap⟩ := additiveExitSensor_safe_prefix ε R T ω hc h0 (t := τ) le_rfl
  have hStrict : StrictMono (X τ ω) := fun i j hij => sub_pos.mp (hε.trans_le (hgap i j hij))
  have hn := (additiveExitSensor_nonneg_iff ε R (X τ ω)).mpr ⟨hRad, hgap⟩
  have ht := boundedClosedExitTime_contact_of_closedPrefixEvent S T ω
    ((continuous_additiveExitSensor ε R).comp hc) hHit
  change additiveExitSensor ε R (X τ ω) ≤ 0 at ht
  change _ ≤ additiveExitBarrier (X τ ω)
  rcases additiveExitSensor_contact ε R (X τ ω) (le_antisymm ht hn) with hR | ⟨i, j, hij, hEq⟩
  · rw [← hR]
    exact (min_le_left _ _).trans (log_one_add_radius_le_additiveExitBarrier _ hStrict)
  · rw [← hEq]
    exact (min_le_right _ _).trans (neg_log_gap_le_additiveExitBarrier _ hStrict hij)

end HuaPickrell
