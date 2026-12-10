import ISDE.Finite.SymmetricGenerator
import InterlacingDiffusions.Analysis.OrderedChamberIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Smooth symmetric invariance for the differential operator in (79) of
arXiv:2408.00717v2, Proposition 3.7. The Hadamard integral supplies the smooth
values at ties. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators ContDiff Interval Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

private theorem hasFDerivAt_segmentIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : ((Fin N → ℝ) × ℝ) → F}
    (hg : ContDiff ℝ 1 g) (x : Fin N → ℝ) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, g (y,t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ g (x,t)).comp (ContinuousLinearMap.inl ℝ _ _)) x := by
  let D (p : (Fin N → ℝ) × ℝ) :=
    (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ)
  have hg₀ : Continuous g := hg.continuous
  have hD : Continuous D := (hg.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hs : IsCompact (Metric.closedBall x 1 ×ˢ [[(0 : ℝ), 1]]) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := (hs.image hD.norm).bddAbove
  change HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, g (y,t)) (∫ t in (0 : ℝ)..1, D (x,t)) x
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => g (y,t)) (F' := fun y t => D (y,t)) (bound := fun _ => C)
    (Metric.ball_mem_nhds _ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      (hg₀.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hg₀.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun t ht y hy =>
      hC ⟨(y,t), ⟨Metric.ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩, rfl⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun t _ y _ =>
      ((hg.differentiable one_ne_zero (y,t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t))

private theorem contDiff_nat_segmentIntegral (n : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : ((Fin N → ℝ) × ℝ) → F}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun y => ∫ t in (0 : ℝ)..1, g (y,t)) := by
  induction n generalizing F with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry (fun y t => g (y,t))) from hg.continuous) 0 1
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    let D (p : (Fin N → ℝ) × ℝ) :=
      (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ)
    have hD : ContDiff ℝ n D := (hg.fderiv_right (by simp)).clm_comp contDiff_const
    have hd (y : Fin N → ℝ) :
        HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, g (y,t)) (∫ t in (0 : ℝ)..1, D (y,t)) y :=
      hasFDerivAt_segmentIntegral (hg.of_le (by simp)) y
    have heq : fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, g (y,t)) =
        fun y => ∫ t in (0 : ℝ)..1, D (y,t) := funext fun y => (hd y).fderiv
    refine ⟨fun y => (hd y).differentiableAt, by simp, ?_⟩
    rw [heq]
    exact ih hD

private theorem contDiff_coordinateHadamardQuotient {g : (Fin N → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (i j : Fin N) :
    ContDiff ℝ ∞ (coordinateHadamardQuotient g i j) := by
  have havg : ContDiff ℝ ∞ (coordinateAverage i j) := by
    unfold coordinateAverage
    fun_prop
  have hseg : ContDiff ℝ ∞ (fun p : (Fin N → ℝ) × ℝ =>
      coordinateAverage i j p.1 + p.2 • (p.1 - coordinateAverage i j p.1)) :=
    (havg.comp contDiff_fst).add (contDiff_snd.smul
      (contDiff_fst.sub (havg.comp contDiff_fst)))
  have hf : ContDiff ℝ ∞ (fun p : (Fin N → ℝ) × ℝ =>
      fderiv ℝ g (coordinateAverage i j p.1 + p.2 • (p.1 - coordinateAverage i j p.1))
        (coordinateDifferenceDirection i j)) :=
    (((contDiff_infty_iff_fderiv.mp hg).2).comp hseg).clm_apply contDiff_const
  unfold coordinateHadamardQuotient
  apply contDiff_const.mul
  rw [contDiff_infty]
  exact fun n => contDiff_nat_segmentIntegral n ((contDiff_infty.mp hf) n)

/-- The existing Hadamard extension acts smoothly on every smooth input. -/
theorem contDiff_symmetricGeneratorExtension (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (symmetricGeneratorExtension η f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hdd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := (contDiff_infty_iff_fderiv.mp hd).2
  have h₁ (i : Fin N) : ContDiff ℝ ∞ (vectorPartial f i) :=
    hd.clm_apply contDiff_const
  have h₂ (i j : Fin N) : ContDiff ℝ ∞ (vectorSecondPartial f i j) :=
    (hdd.clm_apply contDiff_const).clm_apply contDiff_const
  unfold symmetricGeneratorExtension
  apply ContDiff.add
  · apply ContDiff.sum
    intro i _
    have hcoord : ContDiff ℝ ∞ (fun x : Fin N → ℝ => x i) := contDiff_apply ℝ _ i
    exact ((hcoord.pow 2 |>.div_const 2).mul (h₂ i i)).add
      ((contDiff_const.mul hcoord |>.add contDiff_const).mul (h₁ i))
  · apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    apply ((contDiff_apply ℝ _ i).mul (contDiff_apply ℝ _ j)).mul
    change ContDiff ℝ ∞ (coordinateHadamardQuotient (fun x => vectorPartial f i x -
      vectorPartial f j x) i j)
    exact contDiff_coordinateHadamardQuotient ((h₁ i).sub (h₁ j)) i j

private theorem interaction_comp_perm (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (i j : Fin N) : interaction (x ∘ σ) i j = interaction x (σ i) (σ j) := by
  simp only [interaction, Function.comp_apply, σ.apply_eq_iff_eq]

private theorem unscaledInteractingGenerator_comp_perm (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    unscaledInteractingGenerator η f (x ∘ σ) = unscaledInteractingGenerator η f x := by
  have heq (i : Fin N) : (fun y => f (Function.update (x ∘ σ) i y)) =
      (fun y => f (Function.update x (σ i) y)) := by
    funext y
    rw [← Function.update_comp_eq_of_injective x σ.injective i y, hsym]
  have hdrift (i : Fin N) : unscaledInteractingDrift η (x ∘ σ) i =
      unscaledInteractingDrift η x (σ i) := by
    unfold unscaledInteractingDrift
    simp only [Function.comp_apply, interaction_comp_perm]
    rw [Equiv.sum_comp σ (interaction x (σ i))]
  unfold unscaledInteractingGenerator
  simp_rw [heq, hdrift, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i =>
    ((x i)^2/2) * iteratedDeriv 2 (fun y => f (Function.update x i y)) (x i) +
      unscaledInteractingDrift η x i * deriv (fun y => f (Function.update x i y)) (x i))

/-- Symmetry of the extension holds on all rows, including the collision
strata. Formulas on the full-measure simple rows determine it by continuity. -/
theorem symmetricGeneratorExtension_comp_perm (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    symmetricGeneratorExtension η f (x ∘ σ) = symmetricGeneratorExtension η f x := by
  have hInj : ∀ᵐ z : Fin N → ℝ ∂volume, Function.Injective z := by
    rw [volume_pi]
    exact InterlacingDiffusions.ae_injective_tuple volume N
  have heq : (fun z => symmetricGeneratorExtension η f (z ∘ σ)) =ᵐ[volume]
      symmetricGeneratorExtension η f := by
    filter_upwards [hInj] with z hz
    rw [symmetricGeneratorExtension_eq_unscaledInteractingGenerator η f hf hsym _ (hz.comp σ.injective),
      symmetricGeneratorExtension_eq_unscaledInteractingGenerator η f hf hsym _ hz]
    exact unscaledInteractingGenerator_comp_perm η f hsym σ z
  have hcont : Continuous (symmetricGeneratorExtension η f) :=
    continuous_symmetricGeneratorExtension η f hf
  have hperm : Continuous (fun z : Fin N → ℝ => z ∘ σ) :=
    continuous_pi fun i => continuous_apply (σ i)
  exact congrFun (Measure.eq_of_ae_eq heq (hcont.comp hperm) hcont) x

/-- The differential operator preserves the class of smooth symmetric
compactly supported tests in Proposition 3.7. -/
theorem symmetricGeneratorExtension_preserves_smooth_test
    (η : ℝ) (f : (Fin N → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (symmetricGeneratorExtension η f) ∧
      (∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ),
        symmetricGeneratorExtension η f (x ∘ σ) = symmetricGeneratorExtension η f x) ∧
      HasCompactSupport (symmetricGeneratorExtension η f) :=
  ⟨contDiff_symmetricGeneratorExtension η f hf,
    symmetricGeneratorExtension_comp_perm η f (hf.of_le (by simp)) hsym,
    hasCompactSupport_symmetricGeneratorExtension η f (hf.of_le (by simp)) hsym hc⟩

end ISDE.Finite
