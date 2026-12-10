import ISDE.Finite.PhysicalSymmetricGenerator
import ISDE.Approximation.C0Tests
import ISDE.Approximation.PositiveUniformApprox

/-! The exact symmetric smooth compactly supported tests of Proposition 3.7.
They are dense in C₀ and lie in the physical generator domain. -/

open Filter Set Topology
open scoped ContDiff Topology ZeroAtInfty

namespace ISDE.Finite

open Approximation
open OrbitalBeta.Draft OrbitalBeta.Foundations

variable {N : ℕ}

/-- Restrictions of symmetric ambient smooth compactly supported functions. -/
noncomputable def finiteSymmetricCoreTests (N : ℕ) : Submodule ℝ C₀(WFin N, ℝ) where
  carrier := {v | ∃ f : (Fin N → ℝ) → ℝ, ∃ hf : ContDiff ℝ ∞ f,
    (∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ), f (z ∘ σ) = f z) ∧
    ∃ hK : HasCompactSupport f, finiteSymmetricTestC0 f hf.continuous hK = v}
  zero_mem' := by
    refine ⟨0, contDiff_const, fun _ _ => rfl, HasCompactSupport.zero, ?_⟩
    ext x
    rfl
  add_mem' := by
    rintro _ _ ⟨f,hf,hσ,hK,rfl⟩ ⟨g,hg,hτ,hL,rfl⟩
    refine ⟨f+g, hf.add hg, ?_, hK.add hL, ?_⟩
    · intro σ z
      simp only [Pi.add_apply, hσ σ z, hτ σ z]
    · ext x
      rfl
  smul_mem' := by
    rintro r _ ⟨f,hf,hσ,hK,rfl⟩
    refine ⟨r • f, hf.const_smul r, ?_, hK.smul_left, ?_⟩
    · intro σ z
      simp only [Pi.smul_apply, hσ σ z]
    · ext x
      rfl

theorem finiteSymmetricCoreTests_le_generatorDomain (η : ℝ) :
    finiteSymmetricCoreTests N ≤ generatorDomain (isFeller_finiteMatrixEigenvalueSemigroup η N).operator := by
  rintro _ ⟨f,hf,hσ,hK,rfl⟩
  exact finiteMatrixEigenvalueSemigroup_mem_generatorDomain_symmetric η hf hσ hK

private noncomputable def positiveSortedCocompact (N : ℕ) : CocompactMap (Fin N → ℝ) (WFin N) :=
  ⟨⟨absoluteSortedRow ∘ sortedRow, continuous_absoluteSortedRow.comp continuous_sortedRow⟩,
    (isProperMap_iff_tendsto_cocompact.mp
      ((isProperMap_absoluteSortedRow N).comp (isProperMap_sortedRow N))).2⟩

private theorem positiveSortedCocompact_of_positive (x : WFin N) :
    positiveSortedCocompact N x.val = x := by
  change absoluteSortedRow (sortedRow x.val) = x
  rw [show sortedRow x.val = orbitalRow x from sortedRow_of_row (orbitalRow x),
    absoluteSortedRow_orbitalRow]

private theorem positiveSortedCocompact_permute (z : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    positiveSortedCocompact N (z ∘ σ) = positiveSortedCocompact N z := by
  change absoluteSortedRow (sortedRow (z ∘ σ)) = absoluteSortedRow (sortedRow z)
  rw [sortedRow_comp_perm]

private noncomputable def averagePermutations (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), f (z ∘ σ)

private theorem averagePermutations_symmetric (f : (Fin N → ℝ) → ℝ)
    (τ : Equiv.Perm (Fin N)) (z : Fin N → ℝ) :
    averagePermutations f (z ∘ τ) = averagePermutations f z := by
  unfold averagePermutations
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

private theorem contDiff_averagePermutations {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (averagePermutations f) := by
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  simp_rw [← permuteRow_apply]
  exact hf.comp (permuteRow σ).contDiff

private theorem hasCompactSupport_averagePermutations {f : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) (hK : HasCompactSupport f) : HasCompactSupport (averagePermutations f) := by
  let F (σ : Equiv.Perm (Fin N)) : CompactlySupportedContinuousMap (Fin N → ℝ) ℝ :=
    ⟨⟨fun z => f (permuteRow σ z), hf.comp (permuteRow σ).continuous⟩,
      hK.comp_homeomorph (permuteRow σ).toHomeomorph⟩
  let G := ∑ σ, F σ
  have hG : (G : (Fin N → ℝ) → ℝ) = fun z => ∑ σ : Equiv.Perm (Fin N), f (z ∘ σ) := by
    funext z
    simp [G, F, CompactlySupportedContinuousMap.sum_apply, permuteRow_apply]
  exact (hG ▸ G.hasCompactSupport).mul_left

/-- The test space in Proposition 3.7 is norm dense in C₀ of the closed
chamber, including ties and zero entries. -/
theorem dense_finiteSymmetricCoreTests (N : ℕ) : Dense (finiteSymmetricCoreTests N : Set C₀(WFin N, ℝ)) := by
  intro v
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let V := v.comp (positiveSortedCocompact N)
  obtain ⟨f,hf,hK,hclose⟩ := exists_compactSmooth_approx_c0 V (half_pos hε)
  let fS := averagePermutations f
  let hS := contDiff_averagePermutations hf
  let hSK := hasCompactSupport_averagePermutations hf.continuous hK
  let vS := finiteSymmetricTestC0 fS hS.continuous hSK
  refine ⟨vS, ⟨fS,hS,averagePermutations_symmetric f,hSK,rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  change ‖(vS-v).toBCF‖ ≤ ε/2
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  change ‖fS x.val - v x‖ ≤ ε/2
  let d : ℝ := N.factorial
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d⁻¹ * d = 1 := inv_mul_cancel₀ hd.ne'
  have hterm (σ : Equiv.Perm (Fin N)) : ‖f (x.val ∘ σ) - v x‖ ≤ ε/2 := by
    have h := hclose (x.val ∘ σ)
    change ‖v (positiveSortedCocompact N (x.val ∘ σ)) - f (x.val ∘ σ)‖ ≤ ε/2 at h
    rwa [positiveSortedCocompact_permute, positiveSortedCocompact_of_positive, norm_sub_rev] at h
  have hcount : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = d := by
    simp [d, Fintype.card_perm]
  have he : fS x.val - v x = d⁻¹ * ∑ σ : Equiv.Perm (Fin N), (f (x.val ∘ σ) - v x) := by
    change d⁻¹ * (∑ σ : Equiv.Perm (Fin N), f (x.val ∘ σ)) - v x = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcount, mul_sub,
      ← mul_assoc, hd', one_mul]
  rw [he, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  calc
    _ ≤ d⁻¹ * ∑ σ : Equiv.Perm (Fin N), ‖f (x.val ∘ σ) - v x‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ d⁻¹ * ∑ _σ : Equiv.Perm (Fin N), (ε/2) := by
      gcongr with σ
      exact hterm σ
    _ = ε/2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcount, ← mul_assoc, hd', one_mul]

end ISDE.Finite
