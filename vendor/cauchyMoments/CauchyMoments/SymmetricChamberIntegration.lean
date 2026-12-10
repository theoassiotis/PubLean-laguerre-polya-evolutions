module
public import CauchyMoments.CauchyEigenvalueEnsemble
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Exact chamber multiplicity for symmetric Vandermonde integrals

The permuted increasing chambers partition the injective real tuples. They
are measurable and pairwise disjoint. Coordinate permutations preserve
product Lebesgue measure. Thus any permutation-invariant nonnegative test
vanishing on collisions has full-space integral N! times its increasing
chamber integral. The Vandermonde-square specialization supplies collision
vanishing internally; no exceptional-set or spectral theorem is assumed.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CauchyMoments

@[expose] def ascendingChamber (N : ℕ) : Set (Fin N → ℝ) := {x | StrictMono x}

theorem measurableSet_ascendingChamber (N : ℕ) : MeasurableSet (ascendingChamber N) := by
  change MeasurableSet {x : Fin N → ℝ | ∀ i j, i<j → x i<x j}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _hij
  exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

@[expose] def tuplePermutation {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm

theorem tuplePermutation_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    tuplePermutation σ x=x ∘ σ := by
  funext i
  have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => ℝ) σ.symm x (σ i)
  simpa only [Equiv.symm_apply_apply,tuplePermutation,Function.comp_apply] using he

theorem measurePreserving_tuplePermutation {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (tuplePermutation σ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) σ.symm

@[expose] def permutedAscendingChamber {N : ℕ} (σ : Equiv.Perm (Fin N)) : Set (Fin N → ℝ) :=
  (tuplePermutation σ) ⁻¹' ascendingChamber N

theorem measurableSet_permutedAscendingChamber {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurableSet (permutedAscendingChamber σ) :=
  (tuplePermutation σ).measurable (measurableSet_ascendingChamber N)

theorem mem_iUnion_permutedAscendingChamber_iff {N : ℕ} (x : Fin N → ℝ) :
    x ∈ ⋃ σ : Equiv.Perm (Fin N),permutedAscendingChamber σ ↔ Function.Injective x := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨σ,hσ⟩
    have hm : StrictMono (x ∘ σ) := by
      change StrictMono (tuplePermutation σ x) at hσ
      simpa only [tuplePermutation_apply] using hσ
    intro i j hij
    have he : (x ∘ σ) (σ.symm i)=(x ∘ σ) (σ.symm j) := by simpa using hij
    exact σ.symm.injective (hm.injective he)
  · intro hx
    refine ⟨Tuple.sort x,?_⟩
    change StrictMono (tuplePermutation (Tuple.sort x) x)
    rw [tuplePermutation_apply]
    exact (Tuple.monotone_sort x).strictMono_iff_injective.mpr
      (hx.comp (Tuple.sort x).injective)

theorem pairwiseDisjoint_permutedAscendingChamber (N : ℕ) :
    ∀ (σ τ : Equiv.Perm (Fin N)),σ≠τ →
      Disjoint (permutedAscendingChamber σ) (permutedAscendingChamber τ) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro x hxσ hxτ
  have hmσ : StrictMono (x ∘ σ) := by
    change StrictMono (tuplePermutation σ x) at hxσ
    simpa only [tuplePermutation_apply] using hxσ
  have hmτ : StrictMono (x ∘ τ) := by
    change StrictMono (tuplePermutation τ x) at hxτ
    simpa only [tuplePermutation_apply] using hxτ
  have hx : Function.Injective x := (mem_iUnion_permutedAscendingChamber_iff x).mp
    (Set.mem_iUnion.mpr ⟨σ,hxσ⟩)
  apply hστ
  have he := Tuple.unique_monotone hmσ.monotone hmτ.monotone
  apply Equiv.ext
  intro i
  exact hx (congrFun he i)

theorem eigenvalueVandermonde_eq_zero_of_not_injective {N : ℕ} (x : Fin N → ℝ)
    (hx : ¬Function.Injective x) : eigenvalueVandermonde x=0 := by
  have he : eigenvalueVandermonde x=(Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    rfl
  rw [he]
  exact not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hx)

theorem eigenvalueVandermonde_sq_comp_perm {N : ℕ} (x : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    (eigenvalueVandermonde (x ∘ σ))^2=(eigenvalueVandermonde x)^2 := by
  have he := Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _) (Matrix.vandermonde x)
  have hmat : (Matrix.vandermonde x).submatrix σ (Equiv.refl _)=
      Matrix.vandermonde (x ∘ σ) := by ext i j; rfl
  rw [hmat,Matrix.det_vandermonde,Matrix.det_vandermonde] at he
  change |eigenvalueVandermonde (x ∘ σ)|=|eigenvalueVandermonde x| at he
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mpr he

theorem lintegral_symmetric_eq_factorial_mul_ascendingChamber {N : ℕ}
    (F : (Fin N → ℝ) → ℝ≥0∞)
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) x,F (x ∘ σ)=F x)
    (hzero : ∀ x,¬Function.Injective x → F x=0) :
    (∫⁻ x,F x)=(N.factorial:ℝ≥0∞)*∫⁻ x in ascendingChamber N,F x := by
  have hU : MeasurableSet (⋃ σ : Equiv.Perm (Fin N),permutedAscendingChamber σ) :=
    MeasurableSet.iUnion measurableSet_permutedAscendingChamber
  have hsupport : (∫⁻ x,F x)=
      ∫⁻ x in ⋃ σ : Equiv.Perm (Fin N),permutedAscendingChamber σ,F x := by
    rw [←lintegral_indicator hU]
    apply lintegral_congr
    intro x
    by_cases hx : Function.Injective x
    · have hm := (mem_iUnion_permutedAscendingChamber_iff x).mpr hx
      simp only [Set.indicator_of_mem hm]
    · have hm := mt (mem_iUnion_permutedAscendingChamber_iff x).mp hx
      simp only [Set.indicator_of_notMem hm,hzero x hx]
  rw [hsupport,lintegral_iUnion measurableSet_permutedAscendingChamber
    (pairwiseDisjoint_permutedAscendingChamber N)]
  have he (σ : Equiv.Perm (Fin N)) :
      (∫⁻ x in permutedAscendingChamber σ,F x)=∫⁻ x in ascendingChamber N,F x := by
    calc
      _ = ∫⁻ x in (tuplePermutation σ) ⁻¹' ascendingChamber N,F (tuplePermutation σ x) := by
        simp only [permutedAscendingChamber,tuplePermutation_apply,hperm]
      _ = _ := (measurePreserving_tuplePermutation σ).setLIntegral_comp_preimage_emb
        (tuplePermutation σ).measurableEmbedding F _
  simp_rw [he]
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul]

theorem lintegral_vandermonde_sq_symmetric_eq_factorial_mul_ascendingChamber {N : ℕ}
    (G : (Fin N → ℝ) → ℝ≥0∞)
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) x,G (x ∘ σ)=G x) :
    (∫⁻ x,ENNReal.ofReal ((eigenvalueVandermonde x)^2)*G x)=
      (N.factorial:ℝ≥0∞)*∫⁻ x in ascendingChamber N,
        ENNReal.ofReal ((eigenvalueVandermonde x)^2)*G x := by
  apply lintegral_symmetric_eq_factorial_mul_ascendingChamber
  · intro σ x
    rw [eigenvalueVandermonde_sq_comp_perm,hperm]
  · intro x hx
    rw [eigenvalueVandermonde_eq_zero_of_not_injective x hx]
    simp only [zero_pow (by decide : 2≠0),ENNReal.ofReal_zero,zero_mul]

end CauchyMoments
end
