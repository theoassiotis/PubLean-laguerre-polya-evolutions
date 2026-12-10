import GLNSpde.Finite.GLGapLyapunovDrift
import LaguerreEvolution.Internal.EndpointSymmetricOccupationTest
import ISDE.Characteristic.CrossGapGenerator
import ISDE.Finite.ParticleLogGenerator

/-! The GL specialization of the ISDE cross-gap generator. Removing the
constant immigration cancels the full positive term in the stopped drift. -/

noncomputable section
open Set Filter Finset
open scoped Topology BigOperators ContDiff
open LaguerreGeneral.Internal

namespace GLNSpde
open Draft

variable {N : ℕ}

/-- The literal finite generator on the strict positive chamber, expressed
using the same coordinate jets as the compact symmetric GL tests. -/
def glStrictFormalGenerator (θ : ℝ) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∑ i, ((z i)^2 / 2 * vectorSecondPartial f i i z + glFiniteDrift θ z i * vectorPartial f i z)

private theorem crossGap_upper_filter (cut : Fin N) :
    (Finset.univ.filter fun i : Fin N => i.val < cut.val) = Finset.Iio cut := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Iio]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem crossGap_lower_filter (cut : Fin N) :
    (Finset.univ.filter fun j : Fin N => cut.val ≤ j.val) = Finset.Ici cut := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ici]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The exact GL barrier is the ISDE cross-gap barrier on the strict chamber. -/
theorem glCrossGapLyapunov_eq_isde (cut : Fin N) {z : Fin N → ℝ}
    (hz : z ∈ ISDE.Finite.strictPositiveFiniteChamber N) :
    glCrossGapLyapunov cut.val z = ISDE.crossGapBarrierAmbient cut z := by
  unfold glCrossGapLyapunov ISDE.crossGapBarrierAmbient
  rw [crossGap_upper_filter, crossGap_lower_filter]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hp := (hz.2 i).ne'
  have hg := (sub_pos.mpr (hz.1 ((Finset.mem_Iio.mp hi).trans_le (Finset.mem_Ici.mp hj)))).ne'
  rw [ISDE.crossGapPair, show 1 - z j / z i = (z i - z j) / z i by rw [sub_div, div_self hp],
    Real.log_div hg hp]
  ring

private theorem glCrossGapLyapunov_eventuallyEq (cut : Fin N) {z : Fin N → ℝ}
    (hz : z ∈ ISDE.Finite.strictPositiveFiniteChamber N) :
    glCrossGapLyapunov cut.val =ᶠ[𝓝 z] ISDE.crossGapBarrierAmbient cut := by
  have h : ∀ᶠ w in 𝓝 z, w ∈ ISDE.Finite.strictPositiveFiniteChamber N :=
    (ISDE.Finite.isOpen_strictPositiveFiniteChamber N).mem_nhds hz
  exact h.mono (fun _ hw => glCrossGapLyapunov_eq_isde cut hw)

theorem contDiffAt_glCrossGapLyapunov (cut : Fin N) {z : Fin N → ℝ}
    (hz : z ∈ ISDE.Finite.strictPositiveFiniteChamber N) :
    ContDiffAt ℝ ∞ (glCrossGapLyapunov cut.val) z :=
  (ISDE.contDiffAt_crossGapBarrierAmbient cut hz).congr_of_eventuallyEq
    (glCrossGapLyapunov_eventuallyEq cut hz)

private theorem sum_vectorPartial_crossGap (cut : Fin N) {z : Fin N → ℝ}
    (hz : z ∈ ISDE.Finite.strictPositiveFiniteChamber N) :
    ∑ k, vectorPartial (ISDE.crossGapBarrierAmbient cut) k z =
      ∑ i ∈ Finset.Iio cut, ∑ _j ∈ Finset.Ici cut, (z i)⁻¹ := by
  let e : Fin N → ℝ := 1
  let f := ISDE.crossGapBarrierAmbient cut
  unfold vectorPartial
  rw [← map_sum]
  have he : (∑ i : Fin N, Pi.single i (1 : ℝ)) = e := by
    classical
    ext k
    simp [e, Finset.sum_apply, Pi.single_apply]
  rw [he]
  let p (t : ℝ) := z + t • e
  have hp₀ : p 0 = z := by simp [p]
  have hp : HasDerivAt p e 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z)
    simpa only [p, id_eq, one_smul] using h
  have hf : HasFDerivAt f (fderiv ℝ f z) (p 0) := by
    rw [hp₀]
    exact ((ISDE.contDiffAt_crossGapBarrierAmbient cut hz).differentiableAt (by simp)).hasFDerivAt
  have h₁ := hf.comp_hasDerivAt 0 hp
  have hterm (i j : Fin N) :
      HasDerivAt (fun t : ℝ => Real.log (z i + t) - Real.log (z i - z j)) (z i)⁻¹ 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_add (z i)).log (by simpa using (hz.2 i).ne')).sub_const
      (Real.log (z i - z j))
    simpa only [id_eq, add_zero, one_div] using h
  have h₂ := HasDerivAt.fun_sum (u := Finset.Iio cut) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.Ici cut) (fun j _ => hterm i j))
  have heq : f ∘ p = fun t => ∑ i ∈ Finset.Iio cut, ∑ j ∈ Finset.Ici cut,
      (Real.log (z i + t) - Real.log (z i - z j)) := by
    funext t
    unfold f ISDE.crossGapBarrierAmbient
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [ISDE.crossGapPair, p, e, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [show z i + t - (z j + t) = z i - z j by ring]
  rw [heq] at h₁
  exact h₁.unique h₂

private theorem glFiniteDrift_eq_isde_subImmigration (θ : ℝ) (z : Fin N → ℝ) (i : Fin N) :
    glFiniteDrift θ z i = ISDE.Finite.unscaledInteractingDrift (-θ) z i - 1/2 := by
  unfold glFiniteDrift finiteInteraction ISDE.Finite.unscaledInteractingDrift
  have h : (∑ j, ISDE.interaction z i j) =
      ∑ j ∈ Finset.univ.erase i, z i * z j / (z i - z j) := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => ISDE.interaction z i j) (Finset.mem_univ i)]
    simp only [ISDE.interaction, ite_true, add_zero]
    exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]
  rw [h]
  ring

private theorem strictFormalGenerator_eq_isde_subImmigration (θ : ℝ)
    (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ)
    (hz : z ∈ ISDE.Finite.strictPositiveFiniteChamber N)
    (hf : ∀ w ∈ ISDE.Finite.strictPositiveFiniteChamber N, ContDiffAt ℝ ∞ f w) :
    glStrictFormalGenerator θ f z = ISDE.Finite.unscaledInteractingGenerator (-θ) f z -
      (1/2) * (∑ k, vectorPartial f k z) := by
  obtain ⟨g, hg, _, _, hgz⟩ := ISDE.Finite.exists_contDiff_strictParticleCutoff
    (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz) f hf
  have he := hgz z (mem_singleton z)
  have hp (k : Fin N) : vectorPartial f k z = vectorPartial g k z := by
    unfold vectorPartial
    rw [he.fderiv_eq]
  have hq (k : Fin N) : vectorSecondPartial f k k z = vectorSecondPartial g k k z := by
    unfold vectorSecondPartial
    rw [he.fderiv.fderiv_eq]
  have hu := ISDE.Finite.unscaledInteractingGenerator_congr_of_eventuallyEq (-θ) he
  rw [← hu]
  unfold glStrictFormalGenerator ISDE.Finite.unscaledInteractingGenerator
  simp_rw [hp, hq, endpoint_vectorPartial_line N g z _
    ((hg.differentiable (by simp)).differentiableAt),
    endpoint_vectorSecondPartial_line N g (hg.of_le (by simp)) z]
  simp_rw [glFiniteDrift_eq_isde_subImmigration]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

/-- On the GL chamber, the full cross-cut log barrier has nonpositive
drift. The positive immigration term in the ISDE generator cancels. -/
theorem glStrictFormalGenerator_crossGap_nonpos (θ : ℝ) (cut : Fin N) (x : StrictWPlus N) :
    glStrictFormalGenerator θ (glCrossGapLyapunov cut.val) x.val.val ≤ 0 := by
  let z := x.val.val
  have hz : z ∈ ISDE.Finite.strictPositiveFiniteChamber N := x.property
  rw [strictFormalGenerator_eq_isde_subImmigration θ _ z hz
    (fun w hw => contDiffAt_glCrossGapLyapunov cut hw)]
  have he := glCrossGapLyapunov_eventuallyEq cut hz
  rw [ISDE.Finite.unscaledInteractingGenerator_congr_of_eventuallyEq (-θ) he]
  have hp (k : Fin N) : vectorPartial (glCrossGapLyapunov cut.val) k z =
      vectorPartial (ISDE.crossGapBarrierAmbient cut) k z := by
    unfold vectorPartial
    rw [he.fderiv_eq]
  simp_rw [hp]
  rw [sum_vectorPartial_crossGap cut hz, ISDE.Finite.unscaledInteractingGenerator_crossGapBarrierAmbient_eq (-θ) cut hz]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hc (i j : Fin N) :
      (1 / (2 * z i) - (z j)^2 / (z i - z j)^2 + ∑ l, ISDE.crossGapTriple z i j l) -
        (1 / 2) * (z i)⁻¹ =
      (∑ l, ISDE.crossGapTriple z i j l) - (z j)^2 / (z i - z j)^2 := by
    rw [one_div, mul_inv, ← one_div (2 : ℝ)]
    ring
  simp_rw [hc, Finset.sum_sub_distrib]
  have h := ISDE.crossGapTriple_sum_nonpos cut z hz.1 (fun j => (hz.2 j).le)
  exact (sub_le_self _ (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (sq_nonneg _))).trans h

end GLNSpde
