import ISDE.Finite.StrictDoobGenerator
import ISDE.Approximation.C0Tests
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecificLimits.Basic

/-! Smooth symmetric mollification of the extension by sorting in (80).
The approximation of derivatives is on compact sets in the simple chamber. -/

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution Topology

namespace ISDE.Finite

open Approximation OrbitalBeta.Draft OrbitalBeta.Foundations ContinuousLinearMap

private abbrev RowSpace (N : ℕ) := Fin N → ℝ

variable {N : ℕ}

/-- The symmetric extension of a test on the signed ordered chamber. -/
noncomputable def extensionBySorting (g : RowSpace N → ℝ) (x : RowSpace N) : ℝ :=
  g (sortedRow x).val

theorem extensionBySorting_eq {g : RowSpace N → ℝ} {x : RowSpace N} (hx : Antitone x) :
    extensionBySorting g x = g x := by
  change g (sortedRow x).val = g x
  rw [show (sortedRow x).val = x from congrArg Subtype.val (sortedRow_of_row ⟨x,hx⟩)]

theorem extensionBySorting_perm (g : RowSpace N → ℝ) (σ : Equiv.Perm (Fin N)) (x : RowSpace N) :
    extensionBySorting g (x ∘ σ) = extensionBySorting g x := by
  simp only [extensionBySorting, sortedRow_comp_perm]

theorem continuous_extensionBySorting {g : RowSpace N → ℝ} (hg : Continuous g) :
    Continuous (extensionBySorting g) :=
  hg.comp (continuous_subtype_val.comp continuous_sortedRow)

theorem hasCompactSupport_extensionBySorting {g : RowSpace N → ℝ} (hK : HasCompactSupport g) :
    HasCompactSupport (extensionBySorting g) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isClosed_antitone.isProperMap_subtypeVal.comp (isProperMap_sortedRow N)).isCompact_preimage hK.isCompact)
  intro x hx
  exact subset_tsupport _ hx

private theorem norm_permutedRow (σ : Equiv.Perm (Fin N)) (x : RowSpace N) : ‖x ∘ σ‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm x (σ i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      simpa using norm_le_pi_norm (x ∘ σ) (σ.symm i)

private theorem measurePreserving_permutedRow (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun x : RowSpace N => x ∘ σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) σ.symm
  convert h using 1
  funext x i
  change x (σ.symm.symm i) = (Equiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm) x i
  simp [Equiv.piCongrLeft_apply]

private noncomputable def mollifierRadius (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem mollifierRadius_pos (n : ℕ) : 0 < mollifierRadius n := by
  unfold mollifierRadius
  positivity

private noncomputable def rowMollifierBump (N n : ℕ) : ContDiffBump (0 : RowSpace N) :=
  ⟨mollifierRadius n / 2, mollifierRadius n, half_pos (mollifierRadius_pos n), half_lt_self (mollifierRadius_pos n)⟩

/-- A symmetric nonnegative probability density supported in a shrinking
ball about zero. Averaging guarantees permutation-invariance of the bump. -/
noncomputable def rowMollifier (N n : ℕ) (x : RowSpace N) : ℝ :=
  (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), (rowMollifierBump N n).normed volume (x ∘ σ)

theorem rowMollifier_perm (n : ℕ) (x : RowSpace N) (τ : Equiv.Perm (Fin N)) :
    rowMollifier N n (x ∘ τ) = rowMollifier N n x := by
  unfold rowMollifier
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

theorem contDiff_rowMollifier (N n : ℕ) : ContDiff ℝ ∞ (rowMollifier N n) := by
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  simp_rw [← permuteRow_apply]
  exact (rowMollifierBump N n).contDiff_normed.comp (permuteRow σ).contDiff

theorem rowMollifier_nonneg (N n : ℕ) (x : RowSpace N) : 0 ≤ rowMollifier N n x := by
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (sum_nonneg fun σ _ => (rowMollifierBump N n).nonneg_normed _)

/-- The normalized row mollifier is supported in its shrinking ball. -/
theorem support_rowMollifier_subset (N n : ℕ) :
    support (rowMollifier N n) ⊆ ball 0 (mollifierRadius n) := by
  intro x hx
  by_contra hn
  apply hx
  unfold rowMollifier
  have hz (σ : Equiv.Perm (Fin N)) : (rowMollifierBump N n).normed volume (x ∘ σ) = 0 := by
    rw [← notMem_support, (rowMollifierBump N n).support_normed_eq]
    simpa only [mem_ball_zero_iff, norm_permutedRow, rowMollifierBump] using hn
  simp [hz]

theorem hasCompactSupport_rowMollifier (N n : ℕ) : HasCompactSupport (rowMollifier N n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (mollifierRadius n))
    ((support_rowMollifier_subset N n).trans ball_subset_closedBall)

theorem integral_rowMollifier (N n : ℕ) : ∫ x, rowMollifier N n x = 1 := by
  let k := (rowMollifierBump N n).normed (volume : Measure (RowSpace N))
  have h (σ : Equiv.Perm (Fin N)) : ∫ x : RowSpace N, k (x ∘ σ) = 1 := by
    let hσ := measurePreserving_permutedRow σ
    rw [← integral_map hσ.measurable.aemeasurable
      (rowMollifierBump N n).continuous_normed.aestronglyMeasurable, hσ.map_eq]
    exact (rowMollifierBump N n).integral_normed
  change (∫ x, (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), k (x ∘ σ)) = 1
  have hi (σ : Equiv.Perm (Fin N)) : Integrable (fun x : RowSpace N => k (x ∘ σ)) := by
    simp_rw [← permuteRow_apply]
    apply ((rowMollifierBump N n).continuous_normed.comp (permuteRow σ).continuous).integrable_of_hasCompactSupport
    exact (rowMollifierBump N n).hasCompactSupport_normed.comp_homeomorph (permuteRow σ).toHomeomorph
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ => hi σ)]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_perm, Fintype.card_fin]
  exact inv_mul_cancel₀ (by positivity)

section Convolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Convolution with the shrinking, symmetric approximate identity. -/
noncomputable def rowMollify (n : ℕ) (f : RowSpace N → V) : RowSpace N → V :=
  rowMollifier N n ⋆[lsmul ℝ ℝ, volume] f

theorem contDiff_rowMollify (n : ℕ) {f : RowSpace N → V} (hf : Continuous f) :
    ContDiff ℝ ∞ (rowMollify n f) :=
  (hasCompactSupport_rowMollifier N n).contDiff_convolution_left _
    (contDiff_rowMollifier N n) hf.locallyIntegrable

theorem hasCompactSupport_rowMollify (n : ℕ) {f : RowSpace N → V} (hf : HasCompactSupport f) :
    HasCompactSupport (rowMollify n f) :=
  HasCompactSupport.convolution (lsmul ℝ ℝ) (hasCompactSupport_rowMollifier N n) hf

theorem rowMollify_perm (n : ℕ) {f : RowSpace N → V} (hf : Continuous f)
    (h : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (σ : Equiv.Perm (Fin N)) (x : RowSpace N) :
    rowMollify n f (x ∘ σ) = rowMollify n f x := by
  simp only [rowMollify, convolution_def, lsmul_apply]
  let I := fun y : RowSpace N => rowMollifier N n y • f (x ∘ σ - y)
  have hc : Continuous I := (contDiff_rowMollifier N n).continuous.smul
    (hf.comp (continuous_const.sub continuous_id))
  let hσ := measurePreserving_permutedRow σ
  have he : (∫ y : RowSpace N, I (y ∘ σ)) = ∫ y, I y := by
    rw [← integral_map hσ.measurable.aemeasurable hc.aestronglyMeasurable, hσ.map_eq]
  change (∫ y, I y) = _
  rw [← he]
  congr 1
  funext y
  change rowMollifier N n (y ∘ σ) • f (x ∘ σ - y ∘ σ) = _
  rw [rowMollifier_perm, show x ∘ σ - y ∘ σ = (x-y) ∘ σ from rfl, h]

/-- A derivative may pass to the right convolution factor. -/
theorem fderiv_rowMollify (n : ℕ) {f : RowSpace N → V} (hf : ContDiff ℝ 1 f)
    (hK : HasCompactSupport f) : fderiv ℝ (rowMollify n f) = rowMollify n (fderiv ℝ f) := by
  funext x
  have he : (lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).precompR (RowSpace N) =
      (lsmul ℝ ℝ : ℝ →L[ℝ] ((RowSpace N) →L[ℝ] V) →L[ℝ] (RowSpace N) →L[ℝ] V) := by
    ext r A
    rfl
  exact (he ▸ hK.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    (contDiff_rowMollifier N n).continuous.locallyIntegrable hf x).fderiv

private theorem tendsto_mollifierRadius : Tendsto mollifierRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Row mollification approximates a compactly supported continuous row function uniformly. -/
theorem tendstoUniformly_rowMollify (f : RowSpace N → V) (hf : Continuous f)
    (hK : HasCompactSupport f) : TendstoUniformly (fun n => rowMollify n f) f atTop := by
  have hu := hf.uniformContinuous_of_tendsto_cocompact hK.is_zero_at_infty
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (half_pos hε)
  filter_upwards [tendsto_mollifierRadius.eventually_lt_const hδ] with n hn x
  rw [dist_comm]
  apply (dist_convolution_le (half_pos hε).le (support_rowMollifier_subset N n)
      (rowMollifier_nonneg N n) (integral_rowMollifier N n) hf.aestronglyMeasurable ?_).trans_lt (half_lt_self hε)
  intro y hy
  exact (hclose ((mem_ball.mp hy).trans hn)).le

private theorem eventually_eqOn_rowMollify_local {f g : RowSpace N → V} {U K : Set (RowSpace N)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (he : EqOn f g U) :
    ∀ᶠ n in atTop, ∀ x ∈ K, rowMollify n f =ᶠ[𝓝 x] rowMollify n g := by
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  filter_upwards [tendsto_mollifierRadius.eventually_lt_const (half_pos hδ)] with n hn x hx
  filter_upwards [ball_mem_nhds x (half_pos hδ)] with z hz
  simp only [rowMollify, convolution_def]
  congr 1
  funext y
  by_cases hy : y ∈ support (rowMollifier N n)
  · congr 1
    apply he
    apply hthick
    apply mem_cthickening_of_dist_le (z-y) x δ K hx
    have h₁ : dist (z-y) z = ‖y‖ := by
      rw [dist_eq_norm, show z-y-z = -y by abel, norm_neg]
    have h₂ := (mem_ball_zero_iff.mp (support_rowMollifier_subset N n hy)).trans hn
    have h₃ := mem_ball.mp hz
    exact (dist_triangle (z-y) z x).trans (by linarith)
  · rw [notMem_support.mp hy, (lsmul ℝ ℝ).map_zero₂, (lsmul ℝ ℝ).map_zero₂]

end Convolution

private theorem isOpen_strictAnti_rows (N : ℕ) : IsOpen {y : RowSpace N | StrictAnti y} := by
  unfold StrictAnti
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply i)

set_option maxHeartbeats 1400000 in
/-- The symmetric mollification step in the core proof of Proposition 3.7.
The value convergence is uniform on the whole ambient space after extension
by sorting. The first and second derivatives converge on each compact set
in the strict chamber. -/
theorem exists_symmetricCoreMollification (g : RowSpace N → ℝ)
    (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g) :
    ∃ G : ℕ → RowSpace N → ℝ,
      (∀ n, ContDiff ℝ ∞ (G n) ∧ HasCompactSupport (G n) ∧
        ∀ (σ : Equiv.Perm (Fin N)) x, G n (x ∘ σ) = G n x) ∧
      TendstoUniformly G (extensionBySorting g) atTop ∧
      ∀ (K : Set (RowSpace N)), IsCompact K → K ⊆ {y | StrictAnti y} →
        TendstoUniformlyOn (fun n => fderiv ℝ (G n)) (fderiv ℝ g) atTop K ∧
        TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (G n))) (fderiv ℝ (fderiv ℝ g)) atTop K := by
  let F := extensionBySorting g
  have hF := continuous_extensionBySorting hg.continuous
  have hFK := hasCompactSupport_extensionBySorting hK
  refine ⟨fun n => rowMollify n F, ?_, tendstoUniformly_rowMollify F hF hFK, ?_⟩
  · intro n
    exact ⟨contDiff_rowMollify n hF, hasCompactSupport_rowMollify n hFK,
      rowMollify_perm n hF (extensionBySorting_perm g)⟩
  intro K hK' hstrict
  have he : EqOn F g {y | StrictAnti y} := fun _ hx => extensionBySorting_eq hx.antitone
  have heq := eventually_eqOn_rowMollify_local (isOpen_strictAnti_rows N) hK' hstrict he
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hg'₁ : ContDiff ℝ 1 (fderiv ℝ g) := hg'.of_le (by simp)
  have hg'' : Continuous (fderiv ℝ (fderiv ℝ g)) := hg'₁.continuous_fderiv one_ne_zero
  have hk₁ : HasCompactSupport (fderiv ℝ g) := hK.fderiv ℝ
  have hk₂ : HasCompactSupport (fderiv ℝ (fderiv ℝ g)) := hk₁.fderiv ℝ
  refine ⟨?_, ?_⟩
  · have ht : TendstoUniformlyOn (fun n => rowMollify n (fderiv ℝ g)) (fderiv ℝ g) atTop K :=
      (tendstoUniformly_rowMollify (fderiv ℝ g) hg'.continuous hk₁).tendstoUniformlyOn
    apply ht.congr
    filter_upwards [heq] with n hn x hx
    rw [← fderiv_rowMollify n hg₁ hK, (hn x hx).fderiv_eq]
  · let g₂ : RowSpace N → (RowSpace N →L[ℝ] (RowSpace N →L[ℝ] ℝ)) := fderiv ℝ (fderiv ℝ g)
    have hu := tendstoUniformly_rowMollify (N := N) (V := (RowSpace N →L[ℝ] (RowSpace N →L[ℝ] ℝ))) g₂ hg'' hk₂
    have ht : TendstoUniformlyOn (fun n => rowMollify n g₂) g₂ atTop K := hu.tendstoUniformlyOn
    apply ht.congr
    filter_upwards [heq] with n hn x hx
    dsimp only [g₂]
    rw [← fderiv_rowMollify n hg'₁ hk₁,
      ← fderiv_rowMollify n hg₁ hK,
      (hn x hx).fderiv.fderiv_eq]

end ISDE.Finite
