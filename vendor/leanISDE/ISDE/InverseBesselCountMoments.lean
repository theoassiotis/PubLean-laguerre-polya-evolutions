import ISDE.InverseBesselDilation
import ISDE.ParticleCounts
import Mathlib.Data.Fintype.CardEmbedding

/-! The factorial-moment specification gives the falling factorial
moments of point counts in bounded positive intervals. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

/-- The count of ordered distinct labels in a finite set is its falling factorial. -/
theorem tsum_distinctLabels_in_finite_set {S : Set ℕ} (hS : S.Finite) (n : ℕ) :
    (∑' e : Fin n ↪ ℕ, {b : Fin n ↪ ℕ | ∀ i, b i ∈ S}.indicator
      (fun _ => (1 : ℝ≥0∞)) e) =
      (S.ncard.descFactorial n : ℝ≥0∞) := by
  classical
  let E := {e : Fin n ↪ ℕ | ∀ i, e i ∈ S}
  let K : E ≃ (Fin n ↪ S) :=
    { toFun := fun e =>
        ⟨fun i => ⟨e.val i, e.property i⟩,
          fun _ _ h => e.val.injective (congrArg Subtype.val h)⟩
      invFun := fun e =>
        ⟨⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩,
          fun i => (e i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype S := hS.fintype
  let _ : Fintype E := Fintype.ofEquiv _ K.symm
  calc
    _ = ∑' _ : E, (1 : ℝ≥0∞) := (tsum_subtype E (fun _ => 1)).symm
    _ = (Fintype.card E : ℝ≥0∞) := by rw [tsum_fintype]; simp
    _ = _ := by rw [Fintype.card_congr K, Fintype.card_embedding_eq, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- For positive lower endpoints, the inverse-Bessel factorial test gives
the falling factorial moment of the literal interval count. -/
theorem lintegral_countParticlesIoc_descFactorial_of_isInverseBesselAt
    {a η : ℝ} {ν : ProbabilityMeasure WPlus} (h : IsInverseBesselAt a η ν)
    {r : ℝ} (hr : 0 < r) (R : ℝ) (n : ℕ) :
    (∫⁻ x, (((countParticlesIoc r R x).toNat.descFactorial (n+1) : ℕ) : ℝ≥0∞) ∂ν.toMeasure) =
      ∫⁻ y in {y : Fin (n+1) → ℝ | ∀ i, y i ∈ Ioc r R},
        ENNReal.ofReal (inverseBesselCorrelationAt a η y) := by
  classical
  let A : Set (Fin (n+1) → ℝ) := {y | ∀ i, y i ∈ Ioc r R}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {y | y i ∈ Ioc r R} from by ext y; simp [A]]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc
  let B : Set (Fin (n+1) → ℝ) := {y | ∀ i, 0 < y i}
  have hAB : A ⊆ B := fun y hy i => hr.trans (mem_Ioc.mp (hy i)).1
  let f : (Fin (n+1) → ℝ) → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hA
  have he : ∀ᵐ x ∂ν.toMeasure, (∑' e : Fin (n+1) ↪ ℕ, f (fun i => x.val (e i))) =
      ((countParticlesIoc r R x).toNat.descFactorial (n+1) : ℝ≥0∞) := by
    filter_upwards [h.1] with x hx
    let S : Set ℕ := {i | x.val i ∈ Ioc r R}
    have hS : S.Finite := (encard_lt_top_iff.mp (countParticlesAbove_lt_top_of_tendsto_zero hr hx.2)).subset
      (fun _ hi => (mem_Ioc.mp hi).1)
    have hs : (countParticlesIoc r R x).toNat = S.ncard := rfl
    rw [hs, ← tsum_distinctLabels_in_finite_set hS]
    congr 1
  have ht := (h.2 n).2 f hf
  change (∫⁻ x, ∑' e : Fin (n+1) ↪ ℕ, f (fun i => x.val (e i)) ∂ν.toMeasure) =
    ∫⁻ y, f y * ENNReal.ofReal (inverseBesselCorrelationAt a η y) ∂volume.restrict B at ht
  rw [lintegral_congr_ae he] at ht
  rw [show (fun y => f y * ENNReal.ofReal (inverseBesselCorrelationAt a η y)) =
      A.indicator (fun y => ENNReal.ofReal (inverseBesselCorrelationAt a η y)) from by
        funext y
        by_cases hy : y ∈ A <;> simp [f, hy],
    lintegral_indicator hA, Measure.restrict_restrict hA, inter_eq_left.mpr hAB] at ht
  exact ht

/-- The corrected inverse-Bessel law supplies the same count moments at
its public scale four. -/
theorem lintegral_countParticlesIoc_descFactorial_of_isInverseBessel
    {η : ℝ} {ν : ProbabilityMeasure WPlus} (h : IsInverseBessel η ν)
    {r : ℝ} (hr : 0 < r) (R : ℝ) (n : ℕ) :
    (∫⁻ x, (((countParticlesIoc r R x).toNat.descFactorial (n+1) : ℕ) : ℝ≥0∞) ∂ν.toMeasure) =
      ∫⁻ y in {y : Fin (n+1) → ℝ | ∀ i, y i ∈ Ioc r R},
        ENNReal.ofReal (inverseBesselCorrelation η y) :=
  lintegral_countParticlesIoc_descFactorial_of_isInverseBesselAt
    ((isInverseBesselAt_four_iff _ _).mpr h) hr R n

end ISDE
