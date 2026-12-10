import OrbitalBeta.Foundations.OVApproximation
import OrbitalBeta.Foundations.SymmetrizedRowMeasure
import InterlacingDiffusions.Analysis.OrderedChamberIntegral
import CauchyMoments.SymmetricChamberIntegration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The ordered and symmetric interpretations of the determinant pairings
in §2.6 of arXiv:2408.00717v2. The symmetric law is the normalized average
of all coordinate permutations of the ordered law. -/

open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal Topology

namespace ISDE.Approximation

open OrbitalBeta.Draft OrbitalBeta.Foundations

private theorem sortedRow_val_eq_of_antitone_comp {N : ℕ} (x : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (hσ : Antitone (x ∘ σ)) :
    (sortedRow x).val = x ∘ σ := by
  exact Tuple.unique_antitone (σ := (Fin.revPerm : Equiv.Perm (Fin N)).trans (Tuple.sort x))
    (τ := σ) (sortedRow x).property hσ

theorem sortedRow_comp_perm {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    sortedRow (x ∘ σ) = sortedRow x := by
  apply Subtype.ext
  let τ := (Fin.revPerm : Equiv.Perm (Fin N)).trans (Tuple.sort x)
  have hx : Antitone (x ∘ τ) := (sortedRow x).property
  have he : (x ∘ σ) ∘ (τ.trans σ.symm) = x ∘ τ := by ext i; simp [τ]
  exact (sortedRow_val_eq_of_antitone_comp (x ∘ σ) (τ.trans σ.symm) (he.symm ▸ hx)).trans he

theorem sortedRow_of_row {N : ℕ} (x : Row N) : sortedRow x.val = x :=
  Subtype.ext (sortedRow_eq_of_antitone x.val x.property)

/-- Sorting is continuous in the finite product topology, including at ties. -/
theorem continuous_sortedRow {N : ℕ} : Continuous (sortedRow : (Fin N → ℝ) → Row N) := by
  have hcont : Continuous (fun x : Fin N → ℝ => (sortedRow x).val) := by
    let P (σ : Equiv.Perm (Fin N)) : Set (Fin N → ℝ) := {x | Antitone (x ∘ σ)}
    have hclosed (σ : Equiv.Perm (Fin N)) : IsClosed (P σ) := by
      have he : P σ = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i ≤ j, {x | x (σ j) ≤ x (σ i)} := by
        ext x
        simp [P, Antitone]
      rw [he]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply _) (continuous_apply _)
    rw [continuous_iff_isClosed]
    intro U hU
    have he :
        (fun x : Fin N → ℝ => (sortedRow x).val) ⁻¹' U =
          ⋃ σ : Equiv.Perm (Fin N), P σ ∩ (fun x => x ∘ σ) ⁻¹' U := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr
          ⟨(Fin.revPerm : Equiv.Perm (Fin N)).trans (Tuple.sort x), (sortedRow x).property, hx⟩
      · intro hx
        obtain ⟨σ, hσ, hx'⟩ := mem_iUnion.mp hx
        change (sortedRow x).val ∈ U
        rw [sortedRow_val_eq_of_antitone_comp x σ hσ]
        exact hx'
    rw [he]
    exact isClosed_iUnion_of_finite fun σ =>
      (hclosed σ).inter (hU.preimage (continuous_pi fun i => continuous_apply (σ i)))
  exact hcont.subtype_mk _

theorem measurable_sortedRow {N : ℕ} : Measurable (sortedRow : (Fin N → ℝ) → Row N) :=
  (continuous_subtype_val.comp continuous_sortedRow).measurable.subtype_mk

/-- Average the ordered law over all labels, with multiplicities even when
some coordinates of the row coincide. -/
noncomputable def symmetrizeRowMeasure {N : ℕ} (μ : Measure (Row N)) : Measure (Fin N → ℝ) :=
  (N.factorial : ℝ≥0∞)⁻¹ • rowPermutationSum μ

private theorem rowPermutationSum_eq_sum {N : ℕ} (μ : Measure (Row N)) :
    rowPermutationSum μ = Measure.sum
      (fun σ : Equiv.Perm (Fin N) => μ.map (fun x : Row N => x.val ∘ σ)) :=
  (Measure.sum_fintype _).symm

instance symmetrizeRowMeasure_isProbabilityMeasure {N : ℕ} (μ : Measure (Row N))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (symmetrizeRowMeasure μ) := by
  refine ⟨?_⟩
  have h (σ : Equiv.Perm (Fin N)) :
      (μ.map (fun x : Row N => x.val ∘ σ)) univ = 1 := by
    rw [Measure.map_apply (measurable_permutedRow σ) MeasurableSet.univ, preimage_univ, measure_univ]
  simp only [symmetrizeRowMeasure, rowPermutationSum_eq_sum, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ MeasurableSet.univ, h, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N) (by simp)

theorem integral_symmetrizeRowMeasure {N : ℕ} (μ : ProbabilityMeasure (Row N))
    (g : (Fin N → ℝ) →ᵇ ℝ) :
    (∫ x, g x ∂symmetrizeRowMeasure (μ : Measure (Row N))) =
      (N.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin N), ∫ x, g (x.val ∘ σ) ∂(μ : Measure (Row N)) := by
  let ν (σ : Equiv.Perm (Fin N)) := (μ : Measure (Row N)).map (fun x : Row N => x.val ∘ σ)
  haveI (σ : Equiv.Perm (Fin N)) : IsProbabilityMeasure (ν σ) := inferInstanceAs
    (IsProbabilityMeasure ((μ : Measure (Row N)).map (fun x : Row N => x.val ∘ σ)))
  haveI : IsFiniteMeasure (Measure.sum ν) := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ENNReal.natCast_lt_top]
  rw [symmetrizeRowMeasure, rowPermutationSum_eq_sum, integral_smul_measure]
  change (((N.factorial : ℝ≥0∞)⁻¹).toReal) • (∫ x, g x ∂Measure.sum ν) = _
  rw [integral_sum_measure (g.integrable (μ := Measure.sum ν))]
  simp only [tsum_fintype, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact integral_map (measurable_permutedRow σ).aemeasurable g.continuous.measurable.aestronglyMeasurable

/-- The permutation average preserves weak convergence of the row laws. -/
theorem continuous_symmetrizeRowMeasure (N : ℕ) :
    Continuous (fun μ : ProbabilityMeasure (Row N) =>
      (symmetrizeRowMeasure (μ : Measure (Row N))).toProbabilityMeasure) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  simp_rw [Measure.coe_toProbabilityMeasure, integral_symmetrizeRowMeasure]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  let p : C(Row N, (Fin N → ℝ)) := ⟨fun x => x.val ∘ σ,
    continuous_pi fun i => (continuous_apply (σ i)).comp continuous_subtype_val⟩
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g.compContinuous p)

/-- Sorting the full-space permutation average recovers the ordered law,
including laws concentrated on collision strata. -/
theorem map_sortedRow_symmetrizeRowMeasure {N : ℕ} (μ : Measure (Row N)) :
    (symmetrizeRowMeasure μ).map sortedRow = μ := by
  rw [symmetrizeRowMeasure, rowPermutationSum_eq_sum, Measure.map_smul _ measurable_sortedRow.aemeasurable,
    Measure.map_sum measurable_sortedRow.aemeasurable]
  have h (σ : Equiv.Perm (Fin N)) :
      (μ.map (fun x : Row N => x.val ∘ σ)).map sortedRow = μ := by
    rw [Measure.map_map measurable_sortedRow (measurable_permutedRow σ)]
    have he : sortedRow ∘ (fun x : Row N => x.val ∘ σ) = id := by
      funext x
      exact (sortedRow_comp_perm x.val σ).trans (sortedRow_of_row x)
    rw [he, Measure.map_id]
  simp_rw [h]
  ext U hU
  simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hU,
    tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N) (by simp),
    one_mul]

/-- The weak descending chamber in coordinate space. -/
def descendingChamber (N : ℕ) : Set (Fin N → ℝ) := {x | Antitone x}

/-- The weak descending chamber is Borel. -/
theorem measurableSet_descendingChamber (N : ℕ) :
    MeasurableSet (descendingChamber N) := by
  unfold descendingChamber Antitone
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

private theorem strictAnti_comp_rev_iff {N : ℕ} (x : Fin N → ℝ) :
    StrictAnti x ↔ StrictMono (x ∘ (Fin.revPerm : Equiv.Perm (Fin N))) := by
  constructor
  · intro hx i j hij
    exact hx (Fin.rev_lt_rev.mpr hij)
  · intro hx i j hij
    have h := hx (Fin.rev_lt_rev.mpr hij)
    simpa only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] using h

private theorem map_restrict_descending {N : ℕ} (ρ : Measure (Fin N → ℝ))
    (hρ : ∀ σ : Equiv.Perm (Fin N), ρ.map (CauchyMoments.tuplePermutation σ) = ρ)
    (hinj : ∀ᵐ x ∂ρ, Function.Injective x) :
    Measure.sum (fun σ : Equiv.Perm (Fin N) =>
      (ρ.restrict (descendingChamber N)).map (CauchyMoments.tuplePermutation σ)) = ρ := by
  let strict : Set (Fin N → ℝ) := {x | StrictAnti x}
  let e (σ : Equiv.Perm (Fin N)) := CauchyMoments.tuplePermutation σ
  let r : Equiv.Perm (Fin N) := Fin.revPerm
  let p (σ : Equiv.Perm (Fin N)) := r.trans σ.symm
  have hp : Function.Bijective p := by
    exact (Equiv.mulRight r).bijective.comp (Equiv.inv (Equiv.Perm (Fin N))).bijective
  let S (σ : Equiv.Perm (Fin N)) := CauchyMoments.permutedAscendingChamber (p σ)
  have hS (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : x ∈ S σ ↔ e σ.symm x ∈ strict := by
    show StrictMono (CauchyMoments.tuplePermutation (p σ) x) ↔ StrictAnti (e σ.symm x)
    simp only [e, CauchyMoments.tuplePermutation_apply]
    exact (strictAnti_comp_rev_iff (x ∘ σ.symm)).symm
  have hweak : ρ.restrict (descendingChamber N) = ρ.restrict strict := by
    apply Measure.restrict_congr_set
    filter_upwards [hinj] with x hx
    exact propext (show Antitone x ↔ StrictAnti x from ⟨fun h => h.strictAnti_of_injective hx,
      StrictAnti.antitone⟩)
  have hs (σ : Equiv.Perm (Fin N)) :
      (ρ.restrict strict).map (e σ) = ρ.restrict (S σ) := by
    ext U hU
    have hSm : MeasurableSet (S σ) := CauchyMoments.measurableSet_permutedAscendingChamber _
    have hEq := congrArg (fun μ : Measure (Fin N → ℝ) => μ (U ∩ S σ)) (hρ σ)
    rw [Measure.map_apply (e σ).measurable (hU.inter hSm)] at hEq
    rw [Measure.map_apply (e σ).measurable hU, Measure.restrict_apply ((e σ).measurable hU),
      Measure.restrict_apply hU, ← hEq]
    congr 1
    ext x
    have hcomp : e σ.symm (e σ x) = x := by
      simp [e, CauchyMoments.tuplePermutation_apply, Function.comp_def]
    change (e σ x ∈ U ∧ x ∈ strict) ↔ (e σ x ∈ U ∧ e σ x ∈ S σ)
    rw [hS, hcomp]
  have hcover : ∀ᵐ x ∂ρ, x ∈ ⋃ σ, S σ := by
    filter_upwards [hinj] with x hx
    obtain ⟨σ, hσ⟩ := mem_iUnion.mp
      ((CauchyMoments.mem_iUnion_permutedAscendingChamber_iff x).mpr hx)
    obtain ⟨τ, rfl⟩ := hp.surjective σ
    exact mem_iUnion.mpr ⟨τ, hσ⟩
  rw [hweak]
  change Measure.sum (fun σ => (ρ.restrict strict).map (e σ)) = ρ
  simp only [hs]
  rw [← Measure.restrict_iUnion
    (fun i j hij => CauchyMoments.pairwiseDisjoint_permutedAscendingChamber N _ _
      (fun h => hij (hp.injective h)))
    (fun _ => CauchyMoments.measurableSet_permutedAscendingChamber _),
    Measure.restrict_eq_self_of_ae_mem hcover]

/-- A permutation-invariant property that holds almost everywhere on
the descending chamber holds almost everywhere on the whole space. -/
theorem ae_of_ae_restrict_descending {N : ℕ} {p : (Fin N → ℝ) → Prop}
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, p (x ∘ σ) ↔ p x)
    (h : ∀ᵐ x ∂volume.restrict (descendingChamber N), p x) :
    ∀ᵐ x ∂volume, p x := by
  have hinj : ∀ᵐ (x : Fin N → ℝ) ∂volume, Function.Injective x := by
    rw [volume_pi]
    exact InterlacingDiffusions.ae_injective_tuple volume N
  rw [← map_restrict_descending volume
    (fun σ => (CauchyMoments.measurePreserving_tuplePermutation σ).map_eq) hinj, Measure.ae_sum_iff]
  intro σ
  apply (CauchyMoments.tuplePermutation σ).measurableEmbedding.ae_map_iff.mpr
  exact h.mono fun x hx => by
    rw [CauchyMoments.tuplePermutation_apply]
    exact (hperm σ x).mpr hx

/-- The density of the symmetrized law is the whole-space symmetric density
divided by (N!). The input supplies the density of the ordered law on its
chamber, and its permutation symmetry on the whole coordinate space. -/
theorem symmetrizeRowMeasure_eq_smul_withDensity {N : ℕ}
    (μ : Measure (Row N)) (F : (Fin N → ℝ) → ℝ≥0∞)
    (hF : ∀ (σ : Equiv.Perm (Fin N)) x, F (x ∘ σ) = F x)
    (hμ : μ.map Subtype.val =
      (volume.restrict (descendingChamber N)).withDensity F) :
    symmetrizeRowMeasure μ = (N.factorial : ℝ≥0∞)⁻¹ • volume.withDensity F := by
  let ρ : Measure (Fin N → ℝ) := volume.withDensity F
  have hperm (σ : Equiv.Perm (Fin N)) : ρ.map (CauchyMoments.tuplePermutation σ) = ρ := by
    ext U hU
    let e := CauchyMoments.tuplePermutation σ
    change (volume.withDensity F).map e U = (volume.withDensity F) U
    rw [Measure.map_apply e.measurable hU, withDensity_apply F (e.measurable hU), withDensity_apply F hU]
    calc
      _ = ∫⁻ x in e ⁻¹' U, F (e x) := by simp [e, CauchyMoments.tuplePermutation_apply, hF]
      _ = _ := (CauchyMoments.measurePreserving_tuplePermutation σ).setLIntegral_comp_preimage_emb
        e.measurableEmbedding F U
  have hinj : ∀ᵐ x ∂ρ, Function.Injective x := by
    have hvol : ∀ᵐ (x : Fin N → ℝ) ∂volume, Function.Injective x := by
      rw [volume_pi]
      exact InterlacingDiffusions.ae_injective_tuple volume N
    exact hvol.filter_mono (withDensity_absolutelyContinuous volume F).ae_le
  have hmap (σ : Equiv.Perm (Fin N)) :
      μ.map (fun x : Row N => x.val ∘ σ) =
        (ρ.restrict (descendingChamber N)).map (CauchyMoments.tuplePermutation σ) := by
    rw [show ρ.restrict (descendingChamber N) = μ.map Subtype.val by
      unfold ρ
      rw [restrict_withDensity (measurableSet_descendingChamber N), hμ]]
    have hval : Measurable (fun x : Row N => x.val) := measurable_subtype_coe
    have he := Measure.map_map (μ := μ) (CauchyMoments.tuplePermutation σ).measurable hval
    calc
      _ = μ.map ((CauchyMoments.tuplePermutation σ) ∘ (fun x : Row N => x.val)) := by
        congr 1
        funext x
        exact (CauchyMoments.tuplePermutation_apply σ x.val).symm
      _ = _ := he.symm
  rw [symmetrizeRowMeasure, rowPermutationSum_eq_sum]
  simp_rw [hmap]
  rw [map_restrict_descending ρ hperm hinj]

end ISDE.Approximation
