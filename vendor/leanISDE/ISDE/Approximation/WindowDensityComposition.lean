import ISDE.Approximation.SymmetrizedRows
import ISDE.Intertwiners.AdjacentDensity
import Mathlib.MeasureTheory.Measure.Prod

/-! The density composition in Olshanski, arXiv:1302.7116v1, Theorem 3.3.
The intermediate law is represented in ambient decreasing coordinates. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace ISDE.Approximation

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The upper rows interlacing a fixed lower row. -/
def upperInterlacingRegion {k : ℕ} (y : Fin (k+1) → ℝ) : Set (Fin (k+2) → ℝ) :=
  {x | ∀ i : Fin (k+1), x i.succ ≤ y i ∧ y i ≤ x i.castSucc}

/-- The density after one adjacent link, when the previous real density is
`g` multiplied by the upper Vandermonde. -/
noncomputable def adjacentIntegratedWeight {k : ℕ} (g : (Fin (k+2) → ℝ) → ℝ)
    (y : Fin (k+1) → ℝ) : ℝ :=
  ((k+1).factorial : ℝ) * (∫ x in upperInterlacingRegion y, g x) * descendingVandermonde y

private theorem measurableSet_descending (n : ℕ) : MeasurableSet (descendingChamber n) := by
  unfold descendingChamber Antitone
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

private theorem measurableSet_upperInterlacingRegion {k : ℕ} (y : Fin (k+1) → ℝ) :
    MeasurableSet (upperInterlacingRegion y) := by
  simp only [upperInterlacingRegion, ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter fun i => (measurableSet_le (measurable_pi_apply i.succ)
    measurable_const).inter (measurableSet_le measurable_const (measurable_pi_apply i.castSucc))

private theorem upperInterlacingRegion_subset_descending {k : ℕ} (y : Fin (k+1) → ℝ) :
    upperInterlacingRegion y ⊆ descendingChamber (k+2) := by
  intro x hx
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (hx i).1.trans (hx i).2

private theorem decreasingInterlacingRegion_subset_descending {k : ℕ} (b : Row (k+2)) :
    decreasingInterlacingRegion b ⊆ descendingChamber (k+1) := by
  intro y hy
  change Antitone y
  intro i j hij
  obtain rfl | hij := hij.eq_or_lt
  · exact le_rfl
  have h : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  exact (hy j).2.trans ((b.property h).trans (hy i).1)

private theorem descendingVandermonde_nonneg {m : ℕ} {x : Fin m → ℝ} (hx : Antitone x) :
    0 ≤ descendingVandermonde x := by
  rw [descendingVandermonde_eq_product]
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
    sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hj).le)

private theorem descendingVandermonde_pos_of_strict {m : ℕ} {x : Fin m → ℝ} (hx : StrictAnti x) :
    0 < descendingVandermonde x := by
  rw [descendingVandermonde_eq_product]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

private theorem ae_strictAnti_descending (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (descendingChamber n), StrictAnti x := by
  have hinj : ∀ᵐ (x : Fin n → ℝ) ∂volume, Function.Injective x := by
    rw [volume_pi]
    exact InterlacingDiffusions.ae_injective_tuple volume n
  filter_upwards [ae_restrict_of_ae hinj, ae_restrict_mem (measurableSet_descending n)] with x hx hx'
  exact hx'.strictAnti_of_injective hx

private def interlacingPairs (k : ℕ) : Set ((Fin (k+2) → ℝ) × (Fin (k+1) → ℝ)) :=
  {p | p.1 ∈ upperInterlacingRegion p.2}

private theorem measurableSet_interlacingPairs (k : ℕ) : MeasurableSet (interlacingPairs k) := by
  change MeasurableSet {p : (Fin (k+2) → ℝ) × (Fin (k+1) → ℝ) |
    ∀ i : Fin (k+1), p.1 i.succ ≤ p.2 i ∧ p.2 i ≤ p.1 i.castSucc}
  simp only [ofPred_forall, ofPred_and]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_le ((measurable_pi_apply i.succ).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)).inter
    (measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i.castSucc).comp measurable_fst))

/-- A strict upper row has the adjacent density on every ambient measurable test set.
The density vanishes off the interlacing region, which lies in the lower chamber. -/
private theorem dixonAnderson_apply_preimage (k : ℕ) (x : Row (k+2))
    (hx : StrictAnti x.val) (B : Set (Fin (k+1) → ℝ)) (hB : MeasurableSet B) :
    dixonAnderson (.finite thetaOne) k x (Subtype.val ⁻¹' B) =
      ∫⁻ y in B, (interlacingPairs k).indicator
        (fun p => ENNReal.ofReal (((k+1).factorial : ℝ) *
          descendingVandermonde p.2 / descendingVandermonde p.1)) (x.val, y)
        ∂volume.restrict (descendingChamber (k+1)) := by
  let v : Row (k+1) → (Fin (k+1) → ℝ) := Subtype.val
  have hv : Measurable v := measurable_subtype_coe
  change dixonAnderson (.finite thetaOne) k x (v ⁻¹' B) = _
  have hDensity := dixonAnderson_thetaOne_adjacent_density k x hx
  change (dixonAnderson (.finite thetaOne) k x).map v = _ at hDensity
  rw [← Measure.map_apply hv hB, hDensity, withDensity_apply _ hB]
  let J := decreasingInterlacingRegion x
  have hJ : MeasurableSet J := measurableSet_decreasingInterlacingRegion x
  have hf : (fun y => (interlacingPairs k).indicator
      (fun p => ENNReal.ofReal (((k+1).factorial : ℝ) *
        descendingVandermonde p.2 / descendingVandermonde p.1)) (x.val, y)) =
      J.indicator (fun y => ENNReal.ofReal (((k+1).factorial : ℝ) *
        descendingVandermonde y / descendingVandermonde x.val)) := rfl
  rw [hf, lintegral_indicator hJ]
  change (∫⁻ y, _ ∂(volume.restrict J).restrict B) =
    ∫⁻ y, _ ∂((volume.restrict (descendingChamber (k+1))).restrict B).restrict J
  rw [Measure.restrict_restrict hB, Measure.restrict_restrict hJ,
    Measure.restrict_restrict (hJ.inter hB), inter_comm J B]
  rw [inter_eq_left.mpr (inter_subset_right.trans (decreasingInterlacingRegion_subset_descending x))]

/-- The ordered density after composing with the next adjacent Dixon–Anderson link.
The previous Vandermonde cancels almost everywhere on the upper chamber, then
Tonelli gives the integral of the remaining factor over the interlacing box. -/
theorem dixonAnderson_bind_ordered_density (k : ℕ) (μ : Measure (Row (k+2)))
    (g : (Fin (k+2) → ℝ) → ℝ) (hg : Measurable g) (hg_int : Integrable g)
    (hg_nonneg : 0 ≤ᵐ[volume.restrict (descendingChamber (k+2))] g)
    (hμ : μ.map Subtype.val =
      (volume.restrict (descendingChamber (k+2))).withDensity
        (fun x => ENNReal.ofReal (g x * descendingVandermonde x))) :
    ((μ.bind (dixonAnderson (.finite thetaOne) k)).map Subtype.val =
      (volume.restrict (descendingChamber (k+1))).withDensity
        (fun y => ENNReal.ofReal (adjacentIntegratedWeight g y))) ∧
      0 ≤ᵐ[volume.restrict (descendingChamber (k+1))] adjacentIntegratedWeight g := by
  let C := ((k+1).factorial : ℝ)
  let νx : Measure (Fin (k+2) → ℝ) := volume.restrict (descendingChamber (k+2))
  let νy : Measure (Fin (k+1) → ℝ) := volume.restrict (descendingChamber (k+1))
  let D (x : Fin (k+2) → ℝ) := ENNReal.ofReal (g x * descendingVandermonde x)
  let R := interlacingPairs k
  let Q (p : (Fin (k+2) → ℝ) × (Fin (k+1) → ℝ)) :=
    R.indicator (fun p => ENNReal.ofReal (C * descendingVandermonde p.2 / descendingVandermonde p.1)) p
  let F (p : (Fin (k+2) → ℝ) × (Fin (k+1) → ℝ)) :=
    R.indicator (fun p => ENNReal.ofReal (C * descendingVandermonde p.2) * ENNReal.ofReal (g p.1)) p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmD : Measurable D := (hg.mul contDiff_descendingVandermonde.continuous.measurable).ennreal_ofReal
  have hΔx : Measurable (descendingVandermonde : (Fin (k+2) → ℝ) → ℝ) :=
    contDiff_descendingVandermonde.continuous.measurable
  have hΔy : Measurable (descendingVandermonde : (Fin (k+1) → ℝ) → ℝ) :=
    contDiff_descendingVandermonde.continuous.measurable
  have hmQ : Measurable Q :=
    (((hΔy.comp measurable_snd).const_mul C).div (hΔx.comp measurable_fst)).ennreal_ofReal.indicator
      (measurableSet_interlacingPairs k)
  have hmF : Measurable F :=
    (((hΔy.comp measurable_snd).const_mul C).ennreal_ofReal.mul (hg.comp measurable_fst).ennreal_ofReal).indicator
      (measurableSet_interlacingPairs k)
  have hpos (y : Fin (k+1) → ℝ) : 0 ≤ᵐ[volume.restrict (upperInterlacingRegion y)] g :=
    hg_nonneg.filter_mono
      (ae_mono (Measure.restrict_mono (upperInterlacingRegion_subset_descending y) le_rfl))
  have hμstrict : ∀ᵐ x : Row (k+2) ∂μ, StrictAnti x.val := by
    let e : Row (k+2) → (Fin (k+2) → ℝ) := Subtype.val
    have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe (measurableSet_descending (k+2))
    rw [← he.ae_map_iff, show μ.map e = νx.withDensity D from hμ]
    exact (ae_strictAnti_descending (k+2)).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  constructor
  · ext B hB
    let νB := νy.restrict B
    have hQ : Measurable (fun x : Fin (k+2) → ℝ => ∫⁻ y, Q (x, y) ∂νB) :=
      hmQ.lintegral_prod_right'
    have hK : (∫⁻ x : Row (k+2), dixonAnderson (.finite thetaOne) k x (Subtype.val ⁻¹' B) ∂μ) =
        ∫⁻ x : Row (k+2), (∫⁻ y, Q (x.val, y) ∂νB) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hμstrict] with x hx
      exact dixonAnderson_apply_preimage k x hx B hB
    let v : Row (k+1) → (Fin (k+1) → ℝ) := Subtype.val
    have hv : Measurable v := measurable_subtype_coe
    let e : Row (k+2) → (Fin (k+2) → ℝ) := Subtype.val
    have he : Measurable e := measurable_subtype_coe
    change ((μ.bind (dixonAnderson (.finite thetaOne) k)).map v) B = _
    rw [Measure.map_apply hv hB, Measure.bind_apply (hB.preimage hv) (Kernel.aemeasurable _), hK]
    change (∫⁻ x, (∫⁻ y, Q (e x, y) ∂νB) ∂μ) = _
    rw [← lintegral_map hQ he, show μ.map e = νx.withDensity D from hμ,
      lintegral_withDensity_eq_lintegral_mul _ hmD hQ,
      withDensity_apply _ hB]
    calc
      _ = ∫⁻ x, ∫⁻ y, F (x, y) ∂νB ∂νx := by
        apply lintegral_congr_ae
        filter_upwards [ae_strictAnti_descending (k+2), hg_nonneg] with x hx hgpos
        have hQx : Measurable (fun y => Q (x, y)) := hmQ.comp measurable_prodMk_left
        rw [Pi.mul_apply, ← lintegral_const_mul _ hQx]
        apply lintegral_congr
        intro y
        by_cases hxy : (x, y) ∈ R
        · simp only [D, Q, F, indicator_of_mem hxy]
          rw [← ENNReal.ofReal_mul (mul_nonneg hgpos (descendingVandermonde_pos_of_strict hx).le),
            ← ENNReal.ofReal_mul' hgpos]
          congr 1
          field_simp [ne_of_gt (descendingVandermonde_pos_of_strict hx)]
        · simp [Q, F, indicator_of_notMem hxy]
      _ = ∫⁻ y, ∫⁻ x, F (x, y) ∂νx ∂νB := lintegral_lintegral_swap hmF.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (adjacentIntegratedWeight g y) ∂νB := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae (ae_restrict_mem (measurableSet_descending (k+1)))] with y hy
        have hFy : (fun x => F (x, y)) = (upperInterlacingRegion y).indicator
            (fun x => ENNReal.ofReal (C * descendingVandermonde y) * ENNReal.ofReal (g x)) := rfl
        rw [hFy, lintegral_indicator (measurableSet_upperInterlacingRegion y)]
        change (∫⁻ x in upperInterlacingRegion y, _ ∂volume.restrict (descendingChamber (k+2))) = _
        rw [Measure.restrict_restrict (measurableSet_upperInterlacingRegion y),
          inter_eq_left.mpr (upperInterlacingRegion_subset_descending y),
          lintegral_const_mul _ hg.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal
            hg_int.integrableOn (hpos y), ← ENNReal.ofReal_mul
            (mul_nonneg hC (descendingVandermonde_nonneg hy))]
        congr 1
        unfold adjacentIntegratedWeight
        change _ * _ * _ = C * (∫ x in upperInterlacingRegion y, g x) * descendingVandermonde y
        ring
  · filter_upwards [ae_restrict_mem (measurableSet_descending (k+1))] with y hy
    exact mul_nonneg (mul_nonneg hC (integral_nonneg_of_ae (hpos y))) (descendingVandermonde_nonneg hy)

/-- Lower the target rank of a finite Dixon–Anderson corner by one. -/
theorem finiteDACorner_ordered_density_step (k N : ℕ) (hk : k+1 ≤ N)
    (b : Row (N+1)) (g : (Fin (k+2) → ℝ) → ℝ) (hg : Measurable g) (hg_int : Integrable g)
    (hg_nonneg : 0 ≤ᵐ[volume.restrict (descendingChamber (k+2))] g)
    (hμ : (finiteDACorner (k+1) N hk b).map Subtype.val =
      (volume.restrict (descendingChamber (k+2))).withDensity
        (fun x => ENNReal.ofReal (g x * descendingVandermonde x))) :
    ((finiteDACorner k N ((Nat.le_succ k).trans hk) b).map Subtype.val =
      (volume.restrict (descendingChamber (k+1))).withDensity
        (fun y => ENNReal.ofReal (adjacentIntegratedWeight g y))) ∧
      0 ≤ᵐ[volume.restrict (descendingChamber (k+1))] adjacentIntegratedWeight g := by
  have h := dixonAnderson_bind_ordered_density k _ g hg hg_int hg_nonneg hμ
  change (((dixonAnderson (.finite thetaOne) k ∘ₖ finiteDACorner (k+1) N hk) b).map Subtype.val =
    _) ∧ _ at h
  rw [finiteDACorner, finiteOrbitalRowKernel_adjacent] at h
  exact h

end ISDE.Approximation
