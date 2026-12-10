import ISDE.Finite.VandermondeTransform
import ISDE.StateTopology
import LaguerreEvolution.Internal.SymmetricC2DividedDifference
import LaguerreEvolution.Internal.EndpointSymmetricOccupationTest
import LaguerreGeneral.Internal.FinitePairSums

/-! The continuous extension of (79) on symmetric tests, before identifying
this expression with the closed-chamber Markov generator in Proposition 3.7. -/

open Filter Finset Set
open scoped BigOperators ZeroAtInfty

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

/-- The interaction in (79) is homogeneous of degree one. -/
theorem interaction_div_rank (x : Fin N → ℝ) (i j : Fin N) :
    interaction (fun k => x k / (N : ℝ)) i j = interaction x i j / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  by_cases h : j = i
  · simp [interaction, h]
  · simp only [interaction, ite_eq_right h, ← sub_div]
    by_cases he : x i - x j = 0
    · simp [he]
    · field_simp [hN, he]

/-- Division by rank converts the unscaled drift into the drift of (10). -/
theorem finiteDrift_scaleFiniteRow (η : ℝ) (x : WFin N) (i : Fin N) :
    finiteDrift η i (scaleFiniteRow x) = unscaledInteractingDrift η x.val i / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  simp only [finiteDrift, scaleFiniteRow, unscaledInteractingDrift, interaction_div_rank,
    ← Finset.sum_div, add_div]
  field_simp

private noncomputable def partialDifference (f : (Fin N → ℝ) → ℝ) (i j : Fin N)
    (x : Fin N → ℝ) : ℝ :=
  vectorPartial f i x - vectorPartial f j x

private noncomputable def dividedPartialDifference (f : (Fin N → ℝ) → ℝ)
    (i j : Fin N) : (Fin N → ℝ) → ℝ :=
  coordinateHadamardQuotient (partialDifference f i j) i j

private theorem partialDifference_contDiff (f : (Fin N → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (i j : Fin N) : ContDiff ℝ 1 (partialDifference f i j) :=
  ((hf.fderiv_right (by norm_num)).clm_apply (contDiff_const (c := Pi.single i 1))).sub
    ((hf.fderiv_right (by norm_num)).clm_apply (contDiff_const (c := Pi.single j 1)))

private theorem dividedPartialDifference_eq_div (f : (Fin N → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    {i j : Fin N} (hij : i ≠ j) (x : Fin N → ℝ) (hx : x i ≠ x j) :
    dividedPartialDifference f i j x = (vectorPartial f i x - vectorPartial f j x) / (x i - x j) :=
  coordinateHadamardQuotient_eq_div _ (partialDifference_contDiff f hf i j) i j hij
    (fun y hy => sub_eq_zero.mpr (vectorPartial_eq_of_permutation_symmetry f
      (hf.of_le (by norm_num)) hsym i j hij y hy)) x hx

/-- The regular part and the unordered pairs of the operator in (79).
The pair derivative is defined at coincidences by its Hadamard extension. -/
noncomputable def symmetricGeneratorExtension (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  (∑ i, (((x i)^2/2) * vectorSecondPartial f i i x + (-(η/2)*x i+1/2) * vectorPartial f i x)) +
    ∑ i, ∑ j ∈ univ.filter (i < ·), x i * x j * dividedPartialDifference f i j x

theorem continuous_symmetricGeneratorExtension (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) : Continuous (symmetricGeneratorExtension η f) := by
  unfold symmetricGeneratorExtension
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).pow 2 |>.div_const 2).mul
      (vectorSecondPartial_continuous f hf i i)).add
        ((continuous_const.mul (continuous_apply i) |>.add continuous_const).mul
          (vectorPartial_continuous f hf i))
  · apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply i).mul (continuous_apply j)).mul
      (coordinateHadamardQuotient_continuous _ (partialDifference_contDiff f hf i j) i j)

private theorem interaction_pair_sum (f : (Fin N → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (x : Fin N → ℝ) (hx : Function.Injective x) :
    (∑ i, (∑ j, interaction x i j) * vectorPartial f i x) =
      ∑ i, ∑ j ∈ univ.filter (i < ·), x i * x j * dividedPartialDifference f i j x := by
  have hrow (i : Fin N) :
      (∑ j, interaction x i j) * vectorPartial f i x =
        ∑ j ∈ univ.erase i, x i * x j * vectorPartial f i x / (x i - x j) := by
    rw [Finset.sum_mul, ← Finset.sum_erase_add univ (fun j => interaction x i j * vectorPartial f i x)
      (mem_univ i)]
    simp only [interaction, ite_true, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    ring
  simp_rw [hrow]
  rw [sum_erase_eq_sum_lt_pair_generic]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  have hij := ne_of_lt (Finset.mem_filter.mp hj).2
  rw [dividedPartialDifference_eq_div f hf hsym hij x (hx.ne hij),
    show x j - x i = -(x i - x j) by ring, div_neg]
  ring

/-- Agreement with the operator in (79) at every distinct-coordinate row. -/
theorem symmetricGeneratorExtension_eq_unscaledInteractingGenerator (η : ℝ)
    (f : (Fin N → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (x : Fin N → ℝ) (hx : Function.Injective x) :
    symmetricGeneratorExtension η f x = unscaledInteractingGenerator η f x := by
  unfold symmetricGeneratorExtension unscaledInteractingGenerator unscaledInteractingDrift
  simp_rw [← endpoint_vectorPartial_line N f x _
    ((hf.differentiable (by norm_num)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N f hf x]
  rw [← interaction_pair_sum f hf hsym x hx, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem support_partialDifference_subset (f : (Fin N → ℝ) → ℝ) (i j : Fin N) :
    tsupport (partialDifference f i j) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra h
  exact hx (by simp [partialDifference, vectorPartial, fderiv_of_notMem_tsupport ℝ h])

private theorem dividedPartialDifference_zero_of_notMem_tsupport
    (f : (Fin N → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    {i j : Fin N} (hij : i ≠ j) {x : Fin N → ℝ} (hx : x ∉ tsupport f) :
    dividedPartialDifference f i j x = 0 := by
  by_cases he : x i = x j
  · simp [dividedPartialDifference, coordinateHadamardQuotient_on_diagonal _ i j x he,
      fderiv_of_notMem_tsupport ℝ (fun h => hx (support_partialDifference_subset f i j h))]
  · simp [dividedPartialDifference_eq_div f hf hsym hij x he, vectorPartial, fderiv_of_notMem_tsupport ℝ hx]

/-- The extension preserves compact support for globally C² symmetric tests. -/
theorem hasCompactSupport_symmetricGeneratorExtension (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (hc : HasCompactSupport f) : HasCompactSupport (symmetricGeneratorExtension η f) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  apply hx
  have hn' : x ∉ tsupport (fderiv ℝ f) := fun h => hn (tsupport_fderiv_subset ℝ h)
  unfold symmetricGeneratorExtension
  simp only [vectorPartial, vectorSecondPartial, fderiv_of_notMem_tsupport ℝ hn,
    fderiv_of_notMem_tsupport ℝ hn', zero_apply, mul_zero,
    add_zero, sum_const_zero, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  rw [dividedPartialDifference_zero_of_notMem_tsupport f hf hsym
    (ne_of_lt (Finset.mem_filter.mp hj).2) hn, mul_zero]

/-- The extended differential operator acts into the paper's `C₀` space
on the closed positive chamber, including on collision strata. -/
noncomputable def symmetricGeneratorC0 (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (hc : HasCompactSupport f) : C₀(WFin N, ℝ) where
  toFun x := symmetricGeneratorExtension η f x.val
  continuous_toFun := (continuous_symmetricGeneratorExtension η f hf).comp continuous_subtype_val
  zero_at_infty' := by
    have h := hasCompactSupport_symmetricGeneratorExtension η f hf hsym hc
    apply h.is_zero_at_infty.comp
    exact (isProperMap_iff_tendsto_cocompact.mp
      isClosed_orderedNonnegative.isClosedEmbedding_subtypeVal.isProperMap).2

end ISDE.Finite
