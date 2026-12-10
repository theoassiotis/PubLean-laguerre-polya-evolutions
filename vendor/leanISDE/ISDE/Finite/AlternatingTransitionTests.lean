import ISDE.Approximation.DeterminantDensities
import ISDE.Finite.IndependentAffineDiffusions
import ISDE.Finite.PositiveAndreief

/-! The alternating test in the Karlin–McGregor determinant formula.
These identities concern the independent product transition at one time. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ISDE.Finite

open ISDE.Approximation (pi_withDensity_of_nonneg)
open InterlacingDiffusions (determinantKernel)

/-- The simple positive chamber in rank `N`, in descending order. -/
def strictPositiveFiniteChamber (N : ℕ) : Set (Fin N → ℝ) :=
  {y | StrictAnti y ∧ ∀ i, 0 < y i}

theorem isOpen_strictPositiveFiniteChamber (N : ℕ) : IsOpen (strictPositiveFiniteChamber N) := by
  unfold strictPositiveFiniteChamber StrictAnti
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i))
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply i)

/-- Extend a test on one chamber by alternating it over all coordinate permutations. -/
noncomputable def alternatingChamberTest {N : ℕ} (g : (Fin N → ℝ) → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * g (y ∘ σ)

private theorem sign_mul_real {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
  rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]

private theorem sign_sq_real {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  norm_cast
  simp

/-- The finite alternating extension transforms by the sign of every permutation. -/
theorem alternatingChamberTest_comp_perm {N : ℕ} (g : (Fin N → ℝ) → ℝ)
    (y : Fin N → ℝ) (τ : Equiv.Perm (Fin N)) :
    alternatingChamberTest g (y ∘ τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * alternatingChamberTest g y := by
  unfold alternatingChamberTest
  rw [Finset.mul_sum]
  have hp := Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ : Equiv.Perm (Fin N) => ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * g (y ∘ σ)))
  rw [← hp]
  apply Finset.sum_congr rfl
  intro σ _
  rw [show Equiv.mulLeft τ σ = τ*σ from rfl,
    show (y ∘ τ) ∘ σ = y ∘ (⇑(τ*σ)) from rfl, sign_mul_real,
    ← mul_assoc _ (_ * _) _, ← mul_assoc, sign_sq_real, one_mul]

/-- An alternating function vanishes when two different coordinates coincide. -/
theorem alternating_test_eq_zero_of_tie {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    (h : ∀ y (σ : Equiv.Perm (Fin N)), g (y ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * g y)
    {y : Fin N → ℝ} {i j : Fin N} (hij : i ≠ j) (hy : y i = y j) : g y = 0 := by
  classical
  have he : y ∘ Equiv.swap i j = y := by
    funext k
    by_cases hki : k = i
    · simp [hki, hy]
    by_cases hkj : k = j
    · simp [hkj, hy]
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hn := h y (Equiv.swap i j)
  rw [he, Equiv.Perm.sign_swap hij] at hn
  norm_num at hn
  linarith

/-- On the original simple chamber, only the identity permutation contributes. -/
theorem alternatingChamberTest_eq_on_chamber {N : ℕ} (g : (Fin N → ℝ) → ℝ)
    (hg : ∀ y ∉ strictPositiveFiniteChamber N, g y = 0)
    {y : Fin N → ℝ} (hy : y ∈ strictPositiveFiniteChamber N) :
    alternatingChamberTest g y = g y := by
  classical
  unfold alternatingChamberTest
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
  · simp
  · intro σ _ hσ
    apply mul_eq_zero_of_right
    apply hg
    intro hperm
    apply hσ
    have he := Tuple.unique_antitone hperm.1.antitone
      (show Antitone (y ∘ (1 : Equiv.Perm (Fin N))) from hy.1.antitone)
    apply Equiv.ext
    intro i
    exact hy.1.injective (congrFun he i)
  · simp

/-- The alternating test is continuous when the original test is continuous. -/
theorem continuous_alternatingChamberTest {N : ℕ} {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (alternatingChamberTest g) := by
  unfold alternatingChamberTest
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul <|
    hg.comp (continuous_pi fun i => continuous_apply (σ i))

private theorem norm_sign_real {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
  have h := sign_sq_real σ
  have hn := congrArg (norm : ℝ → ℝ) h
  rw [norm_mul, norm_one] at hn
  nlinarith [norm_nonneg (((Equiv.Perm.sign σ : ℤ) : ℝ))]

/-- The alternating test inherits a uniform bound from the original test. -/
theorem norm_alternatingChamberTest_le {N : ℕ} {g : (Fin N → ℝ) → ℝ} {C : ℝ}
    (hg : ∀ y, ‖g y‖ ≤ C) (y : Fin N → ℝ) :
    ‖alternatingChamberTest g y‖ ≤ (N.factorial : ℝ) * C := by
  unfold alternatingChamberTest
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), C := by
      apply Finset.sum_le_sum
      intro σ _
      simpa only [norm_mul, norm_sign_real, one_mul] using hg (y ∘ σ)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- Coordinate permutations transport independent, not necessarily identical,
factors to the correspondingly permuted product. -/
theorem map_comp_perm_pi {N : ℕ} (ν : Fin N → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (σ : Equiv.Perm (Fin N)) :
    (Measure.pi ν).map (fun y : Fin N → ℝ => y ∘ σ) = Measure.pi (ν ∘ σ) := by
  have h := (measurePreserving_piCongrLeft (fun i => ν (σ i)) σ.symm).map_eq
  simp only [Equiv.apply_symm_apply] at h
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm :
      (Fin N → ℝ) → (Fin N → ℝ)) = fun y => y ∘ σ := by
    funext y i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [he] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- Testing the independent product transition with the alternating test
produces the exact signed determinant against the original test. -/
theorem integral_alternatingChamberTest_eq_determinant {N : ℕ}
    (p : Fin N → ℝ → ℝ) (hp : ∀ i, Measurable (p i))
    (hi : ∀ i, Integrable (p i)) (hpos : ∀ i y, 0 ≤ p i y)
    (ν : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, ν i = volume.withDensity (fun y => ENNReal.ofReal (p i y)))
    (g : (Fin N → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) :
    (∫ y, alternatingChamberTest g y ∂Measure.pi ν) =
      ∫ y, (Matrix.of fun i j => p i (y j)).det * g y := by
  classical
  let q (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) := ∏ i, p (σ i) (y i)
  have hm (σ : Equiv.Perm (Fin N)) : Measurable (fun y : Fin N → ℝ => y ∘ σ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hmul (σ : Equiv.Perm (Fin N)) : Integrable (fun y => q σ y * g y) := by
    have hI : Integrable (q σ) := by
      rw [volume_pi]
      exact Integrable.fintype_prod (fun i => hi (σ i))
    simpa only [mul_comm] using hI.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hC)
  have he (σ : Equiv.Perm (Fin N)) :
      (∫ y, g (y ∘ σ) ∂Measure.pi ν) = ∫ y, q σ y * g y := by
    rw [← integral_map (hm σ).aemeasurable hg.aestronglyMeasurable, map_comp_perm_pi]
    simp_rw [Function.comp_def, hν]
    rw [pi_withDensity_of_nonneg (fun i => p (σ i)) (fun i => hi (σ i)) (fun i => hpos (σ i))]
    have hq : Measurable (q σ) := Finset.measurable_prod _ fun i _ => (hp (σ i)).comp (measurable_pi_apply i)
    rw [integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hpos (σ i) (y i))]
  have hTest (σ : Equiv.Perm (Fin N)) :
      Integrable (fun y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * g (y ∘ σ)) (Measure.pi ν) := by
    have h : Integrable (fun y => g (y ∘ σ)) (Measure.pi ν) :=
      (integrable_const C).mono' (hg.comp (hm σ)).aestronglyMeasurable
        (Eventually.of_forall fun y => hC (y ∘ σ))
    exact h.const_mul _
  unfold alternatingChamberTest
  rw [integral_finsetSum univ (fun σ _ => hTest σ)]
  have hdet (y : Fin N → ℝ) : (Matrix.of fun i j => p i (y j)).det =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * q σ y := by
    rw [Matrix.det_apply']
    rfl
  simp_rw [integral_const_mul, he, hdet, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum univ (fun σ _ => (hmul σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))]
  simp_rw [integral_const_mul]

/-- The product expectation of an alternating test vanishes at a tied
starting row, since the identical factors at the tied coordinates can be swapped. -/
theorem integral_pi_transition_eq_zero_of_tie {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : LaguerreGeneral.Internal.SourceBrownianBasis 1 Ω P) (b : ℝ) (t : ℝ≥0)
    {N : ℕ} {x : Fin N → ℝ} {g : (Fin N → ℝ) → ℝ} (hgm : Measurable g)
    (hg : ∀ y (σ : Equiv.Perm (Fin N)), g (y ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * g y)
    {i j : Fin N} (hij : i ≠ j) (hxy : x i = x j) :
    (∫ y, g y ∂Measure.pi (fun k => scalarAffineTransitionKernel D b t (x k))) = 0 := by
  classical
  let ν := fun k : Fin N => scalarAffineTransitionKernel D b t (x k)
  let τ := Equiv.swap i j
  have he : x ∘ τ = x := by
    funext k
    by_cases hki : k = i
    · simp [τ, hki, hxy]
    by_cases hkj : k = j
    · simp [τ, hkj, hxy]
    simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hv : ν ∘ τ = ν := funext fun k => congrArg _ (congrFun he k)
  have hm : Measurable (fun y : Fin N → ℝ => y ∘ τ) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply _
  have h : (∫ y, g (y ∘ τ) ∂Measure.pi ν) = ∫ y, g y ∂Measure.pi ν := by
    rw [← integral_map hm.aemeasurable hgm.aestronglyMeasurable, map_comp_perm_pi, hv]
  simp_rw [hg, integral_const_mul] at h
  norm_num [τ, Equiv.Perm.sign_swap hij] at h
  exact (add_self_eq_zero.mp (by linarith : (∫ y, g y ∂Measure.pi ν) + ∫ y, g y ∂Measure.pi ν = 0))

end ISDE.Finite
