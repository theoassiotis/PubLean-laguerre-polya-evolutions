import GLNSpde.Finite.GLSymmetricGeneratorSmooth
import ISDE.Finite.SymmetricOrbitCutoff
import ISDE.Finite.SymmetricGeneratorSmooth

/-! Algebra for the GL finite generator core of Proposition 2.1.
The ISDE generator at parameter `-θ` has one additional constant
immigration term. Its symmetric identities transport across that difference. -/

noncomputable section
open Filter Function Finset MeasureTheory Set
open scoped ContDiff Topology ZeroAtInfty
open LaguerreGeneral.Internal
open ISDE.Finite

namespace GLNSpde
open Draft

variable {N : ℕ}

private theorem glCore_ae_injective_row : ∀ᵐ z : Fin N → ℝ ∂volume, Function.Injective z := by
  rw [volume_pi]
  exact InterlacingDiffusions.ae_injective_tuple volume N

private theorem glCore_drift_eq_isde_subImmigration (θ : ℝ)
    (z : Fin N → ℝ) (i : Fin N) :
    glFiniteDrift θ z i = unscaledInteractingDrift (-θ) z i - 1 / 2 := by
  unfold glFiniteDrift finiteInteraction unscaledInteractingDrift
  have h : (∑ j, ISDE.interaction z i j) =
      ∑ j ∈ Finset.univ.erase i, z i * z j / (z i - z j) := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => ISDE.interaction z i j) (Finset.mem_univ i)]
    simp only [ISDE.interaction, ite_true, add_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  simp only [add_zero, h]
  ring

/-- The symmetric GL extension is the pinned ISDE symmetric extension with
the constant immigration deleted. The identity holds at coincident rows. -/
theorem glSymmetricGenerator_eq_isde_subImmigration (θ : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) x, f (x ∘ σ) = f x) (z : Fin N → ℝ) :
    glSymmetricGenerator θ f z = symmetricGeneratorExtension (-θ) f z -
      (1 / 2) * ∑ i, vectorPartial f i z := by
  have hleft := continuous_glSymmetricGenerator θ f hf
  have hright : Continuous (fun z => symmetricGeneratorExtension (-θ) f z -
      (1 / 2) * ∑ i, vectorPartial f i z) :=
    (continuous_symmetricGeneratorExtension (-θ) f hf).sub
      (continuous_const.mul (continuous_finsetSum _ fun i _ => vectorPartial_continuous f hf i))
  apply congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ hleft hright) z
  filter_upwards [glCore_ae_injective_row (N := N)] with x hx
  rw [glSymmetricGenerator_eq θ f hf (fun x σ => hfS σ x) x
      (fun i j hij he => (hij (hx he)).elim),
    symmetricGeneratorExtension_eq_unscaledInteractingGenerator (-θ) f hf hfS x hx]
  unfold unscaledInteractingGenerator
  simp_rw [← endpoint_vectorPartial_line N f x _
      ((hf.differentiable (by norm_num)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N f hf x, glCore_drift_eq_isde_subImmigration]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sum_vectorPartial_eq_fderiv_one (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    (∑ i, vectorPartial f i z) = fderiv ℝ f z (1 : Fin N → ℝ) := by
  unfold vectorPartial
  rw [← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- A permutation preserves the GL extension, including at ties. -/
theorem glSymmetricGenerator_comp_perm (θ : ℝ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ) :
    glSymmetricGenerator θ u (z ∘ σ) = glSymmetricGenerator θ u z := by
  let P := (permuteRow σ).toContinuousLinearMap
  have hp (x : Fin N → ℝ) : P x = x ∘ σ := permuteRow_apply σ x
  have h1 : P 1 = 1 := by
    rw [hp]
    rfl
  have hcomp : u ∘ P = u := funext fun x => by
    rw [Function.comp_apply, hp, huS]
  have hd := (((hu.differentiable (by norm_num) (P z)).hasFDerivAt).comp z P.hasFDerivAt).fderiv
  have hD : fderiv ℝ u (z ∘ σ) (1 : Fin N → ℝ) = fderiv ℝ u z 1 := by
    rw [hcomp] at hd
    rw [← hp, hd, ContinuousLinearMap.comp_apply, h1]
  rw [glSymmetricGenerator_eq_isde_subImmigration θ hu huS,
    glSymmetricGenerator_eq_isde_subImmigration θ hu huS,
    symmetricGeneratorExtension_comp_perm (-θ) u hu huS σ z,
    sum_vectorPartial_eq_fderiv_one, sum_vectorPartial_eq_fderiv_one, hD]

/-- Locality of the GL generator on symmetric C² tests, including ties. -/
theorem glSymmetricGenerator_congr_of_eventuallyEq (θ : ℝ)
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (hvS : ∀ (σ : Equiv.Perm (Fin N)) z, v (z ∘ σ) = v z)
    {z : Fin N → ℝ} (h : u =ᶠ[𝓝 z] v) :
    glSymmetricGenerator θ u z = glSymmetricGenerator θ v z := by
  rw [glSymmetricGenerator_eq_isde_subImmigration θ hu huS,
    glSymmetricGenerator_eq_isde_subImmigration θ hv hvS,
    symmetricGeneratorExtension_congr_of_eventuallyEq (-θ) hu hv huS hvS h,
    sum_vectorPartial_eq_fderiv_one, sum_vectorPartial_eq_fderiv_one, h.fderiv_eq]

/-- The diffusion coefficients give the carré-du-champ product term
on the whole ambient row, with continuous extension across ties. -/
theorem glSymmetricGenerator_mul (θ : ℝ)
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (hvS : ∀ (σ : Equiv.Perm (Fin N)) z, v (z ∘ σ) = v z) (z : Fin N → ℝ) :
    glSymmetricGenerator θ (fun z => u z * v z) z =
      u z * glSymmetricGenerator θ v z + v z * glSymmetricGenerator θ u z +
        ∑ i, (z i * vectorPartial u i z) * (z i * vectorPartial v i z) := by
  have huvS (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) :
      u (y ∘ σ) * v (y ∘ σ) = u y * v y := by rw [huS, hvS]
  rw [glSymmetricGenerator_eq_isde_subImmigration θ (hu.mul hv) huvS,
    glSymmetricGenerator_eq_isde_subImmigration θ hu huS,
    glSymmetricGenerator_eq_isde_subImmigration θ hv hvS,
    symmetricGeneratorExtension_mul (-θ) hu hv huS hvS]
  simp only [sum_vectorPartial_eq_fderiv_one]
  have hd : fderiv ℝ (fun y => u y * v y) z =
      u z • fderiv ℝ v z + v z • fderiv ℝ u z :=
    ((hu.differentiable (by norm_num) z).hasFDerivAt.mul
      (hv.differentiable (by norm_num) z).hasFDerivAt).fderiv
  rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private def glCoreRowDilation (r : ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  r • ContinuousLinearMap.id ℝ (Fin N → ℝ)

private theorem glCore_fderiv_comp_rowDilation {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (r : ℝ) (z e : Fin N → ℝ) :
    fderiv ℝ (fun y => u (r • y)) z e = r * fderiv ℝ u (r • z) e := by
  let D : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := glCoreRowDilation r
  change fderiv ℝ (u ∘ D) z e = _
  rw [(((hu.differentiable (by norm_num) (D z)).hasFDerivAt).comp z D.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ u (r • z) (r • e) = _
  rw [map_smul, smul_eq_mul]

/-- GL has homogeneous drift. The generator commutes with nonzero
dilations, with the immigration remainder canceling exactly. -/
theorem glSymmetricGenerator_comp_rowDilation (θ : ℝ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (r : ℝ) (hr : r ≠ 0) (z : Fin N → ℝ) :
    glSymmetricGenerator θ (fun y => u (r • y)) z = glSymmetricGenerator θ u (r • z) := by
  have hderiv : ContDiff ℝ 2 (fun y => u (r • y)) := hu.comp (glCoreRowDilation r).contDiff
  have hsym (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) :
      u (r • (y ∘ σ)) = u (r • y) := huS σ (r • y)
  rw [glSymmetricGenerator_eq_isde_subImmigration θ hderiv hsym,
    glSymmetricGenerator_eq_isde_subImmigration θ hu huS,
    symmetricGeneratorExtension_comp_rowDilation (-θ) hu huS r hr]
  simp only [sum_vectorPartial_eq_fderiv_one, glCore_fderiv_comp_rowDilation hu]
  ring

/-- One bound controls the generator and the weighted first derivatives
of every nonzero radial rescaling of the cutoff. -/
theorem exists_glSymmetricCore_radialCutoff_uniform_bounds (θ : ℝ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, r ≠ 0 → ∀ z : Fin N → ℝ,
      ‖glSymmetricGenerator θ (orbitRadialCutoff r) z‖ ≤ B ∧
        ∀ i, ‖z i * vectorPartial (orbitRadialCutoff r) i z‖ ≤ B := by
  let χ : (Fin N → ℝ) → ℝ := orbitRadialCutoff 1
  have hχ : ContDiff ℝ 2 χ := (contDiff_orbitRadialCutoff 1).of_le (by simp)
  have hχS := orbitRadialCutoff_symmetric (N := N) 1
  have hχK : HasCompactSupport χ := hasCompactSupport_orbitRadialCutoff one_ne_zero
  have hgenK : HasCompactSupport (glSymmetricGenerator θ χ) :=
    hχK.of_isClosed_subset (isClosed_tsupport (glSymmetricGenerator θ χ))
      (tsupport_glSymmetricGenerator_subset θ χ hχ (fun x σ => hχS σ x))
  obtain ⟨A, hA⟩ := hgenK.exists_bound_of_continuous (continuous_glSymmetricGenerator θ χ hχ)
  have hex (i : Fin N) : ∃ E : ℝ, ∀ z : Fin N → ℝ, ‖z i * vectorPartial χ i z‖ ≤ E := by
    have hp : HasCompactSupport (vectorPartial χ i) := by
      change HasCompactSupport
        ((fun D : (Fin N → ℝ) →L[ℝ] ℝ => D (Pi.single i 1)) ∘ fderiv ℝ χ)
      exact (hχK.fderiv ℝ).comp_left (by simp)
    exact hp.mul_left.exists_bound_of_continuous
      ((continuous_apply i).mul (vectorPartial_continuous χ hχ i))
  choose E hE using hex
  let B := max A 0 + ∑ i, max (E i) 0
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (sum_nonneg fun _ _ => le_max_right _ _)
  refine ⟨B, hB, fun r hr z => ?_⟩
  have hrescale : orbitRadialCutoff (N := N) r = fun z => χ (r • z) :=
    funext (orbitRadialCutoff_eq_dilation r)
  constructor
  · rw [hrescale, glSymmetricGenerator_comp_rowDilation θ hχ hχS r hr]
    exact (hA _).trans ((le_max_left _ _).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)))
  · intro i
    rw [hrescale, vectorPartial, glCore_fderiv_comp_rowDilation hχ, ← vectorPartial,
      show z i * (r * vectorPartial χ i (r • z)) =
        (r • z) i * vectorPartial χ i (r • z) from by
          simp only [Pi.smul_apply, smul_eq_mul]; ring]
    exact (hE i _).trans ((le_max_left _ _).trans
      ((single_le_sum (fun _ _ => le_max_right _ _) (mem_univ i)).trans
        (le_add_of_nonneg_left (le_max_right A 0))))

/-- A single rescaling of the pinned cutoff is identically one near every
point of a given compact set of ambient rows. -/
theorem exists_glSymmetricCore_radialCutoff_eq_one_on_compact
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) :
    ∃ r > 0, ∀ z ∈ K, orbitRadialCutoff r =ᶠ[𝓝 z] (fun _ => 1) := by
  let Q (z : Fin N → ℝ) : ℝ := ∑ i, (z i)^2
  have hQ : Continuous Q := continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  obtain ⟨A, hA⟩ := hK.bddAbove_image hQ.continuousOn
  let r := (max A 0 + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right A 0])
  refine ⟨r, hr, fun z hz => orbitRadialCutoff_eventuallyEq_one r z ?_⟩
  have hAz : Q z ≤ max A 0 := (hA (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hqz : 0 ≤ Q z := sum_nonneg fun _ _ => sq_nonneg _
  calc
    ∑ i, (r * z i)^2 = r^2 * Q z := by
      dsimp only [Q]
      rw [Finset.mul_sum]
      simp only [mul_pow]
    _ ≤ r * Q z := mul_le_mul_of_nonneg_right (by nlinarith) hqz
    _ ≤ r * max A 0 := mul_le_mul_of_nonneg_left hAz hr.le
    _ < 1 := by
      dsimp only [r]
      rw [inv_mul_eq_div]
      exact (div_lt_one (by positivity)).mpr (lt_add_one _)

/-- The graph-norm mollification estimate uses the pinned ISDE estimate
and uniform approximation of the removed first-order term. -/
theorem tendstoUniformly_glSymmetricGenerator_rowMollify (θ : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) z, f (z ∘ σ) = f z)
    (hfK : HasCompactSupport f) :
    TendstoUniformly (fun m => glSymmetricGenerator θ (rowMollify m f))
      (glSymmetricGenerator θ f) atTop := by
  have hD : TendstoUniformly (fun m => fderiv ℝ (rowMollify m f)) (fderiv ℝ f) atTop := by
    simp_rw [fderiv_rowMollify _ (hf.of_le (by norm_num)) hfK]
    exact tendstoUniformly_rowMollify (fderiv ℝ f)
      (hf.continuous_fderiv (by norm_num)) (hfK.fderiv ℝ)
  let E : ((Fin N → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.apply ℝ ℝ (1 : Fin N → ℝ))
  have hC := E.uniformContinuous.comp_tendstoUniformly hD
  have h := (tendstoUniformly_symmetricGeneratorExtension_rowMollify (-θ) hf hfS hfK).sub hC
  convert h using 1
  · funext m z
    rw [glSymmetricGenerator_eq_isde_subImmigration θ
        ((contDiff_rowMollify m hf.continuous).of_le (by simp))
        (rowMollify_perm m hf.continuous hfS), sum_vectorPartial_eq_fderiv_one]
    rfl
  · funext z
    rw [glSymmetricGenerator_eq_isde_subImmigration θ hf hfS, sum_vectorPartial_eq_fderiv_one]
    rfl

end GLNSpde
