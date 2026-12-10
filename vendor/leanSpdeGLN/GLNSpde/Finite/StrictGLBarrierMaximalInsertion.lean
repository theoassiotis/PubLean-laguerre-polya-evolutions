import GLNSpde.Finite.ClosedGLGenerator
import ISDE.Finite.ParticleLogGenerator
import ISDE.Finite.StrictDoobGenerator
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ContDiff
namespace GLNSpde
open Draft LaguerreGeneral.Internal
variable {n : ℕ}

/-- The literal finite GL formal generator, before symmetric extension. -/
def glFormalGenerator (θ : ℝ) (F : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i, ((z i)^2 / 2 * vectorSecondPartial F i i z + glFiniteDrift θ z i * vectorPartial F i z)

/-- Sum the disjoint strict-chamber copies of a compact insertion. -/
def strictGLSymmetricInsertion (g : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ e : Equiv.Perm (Fin n), g (z ∘ e)

theorem strictGLSymmetricInsertion_symmetric (g : (Fin n → ℝ) → ℝ)
    (z : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    strictGLSymmetricInsertion g (z ∘ e) = strictGLSymmetricInsertion g z := by
  classical
  unfold strictGLSymmetricInsertion
  exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ (fun a => by rfl)

theorem strictGLSymmetricInsertion_contDiff (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (strictGLSymmetricInsertion g) := by
  classical
  apply ContDiff.sum
  intro e _
  simp_rw [← ISDE.Finite.permuteRow_apply]
  exact hg.comp (ISDE.Finite.permuteRow e).contDiff

theorem strictGLSymmetricInsertion_compact (g : (Fin n → ℝ) → ℝ)
    (hgc : Continuous g) (hg : HasCompactSupport g) : HasCompactSupport (strictGLSymmetricInsertion g) := by
  classical
  let H (e : Equiv.Perm (Fin n)) : CompactlySupportedContinuousMap (Fin n → ℝ) ℝ :=
    ⟨⟨fun z => g (z ∘ e), hgc.comp (continuous_pi fun i => continuous_apply (e i))⟩, by
      simp_rw [← ISDE.Finite.permuteRow_apply]
      exact hg.comp_homeomorph (ISDE.Finite.permuteRow e).toHomeomorph⟩
  let K := ∑ e : Equiv.Perm (Fin n), H e
  have he : (K : (Fin n → ℝ) → ℝ) = strictGLSymmetricInsertion g := by
    funext z
    exact CompactlySupportedContinuousMap.sum_apply _ H z
  exact he ▸ K.hasCompactSupport

private theorem strictAnti_perm_eq_one (z : Fin n → ℝ) (hz : StrictAnti z)
    (e : Equiv.Perm (Fin n)) (he : StrictAnti (z ∘ e)) : e = 1 := by
  apply Equiv.ext
  intro i
  apply hz.injective
  exact congrFun (Tuple.unique_antitone he.antitone (σ := e) (τ := 1) hz.antitone) i

theorem strictGLSymmetricInsertion_eq_on_strict (g : (Fin n → ℝ) → ℝ)
    (hgU : tsupport g ⊆ ISDE.Finite.strictPositiveFiniteChamber n)
    (z : Fin n → ℝ) (hz : StrictAnti z) : strictGLSymmetricInsertion g z = g z := by
  classical
  unfold strictGLSymmetricInsertion
  rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rfl
  · intro e he
    apply notMem_tsupport_iff_eventuallyEq.mp ?_ |>.eq_of_nhds
    intro hm
    exact he (strictAnti_perm_eq_one z hz e (hgU hm).1)

/-- On the strict chamber the insertion has exactly the original germ. -/
theorem strictGLSymmetricInsertion_germ (g : (Fin n → ℝ) → ℝ)
    (hgU : tsupport g ⊆ ISDE.Finite.strictPositiveFiniteChamber n)
    (z : Fin n → ℝ) (hz : z ∈ ISDE.Finite.strictPositiveFiniteChamber n) :
    strictGLSymmetricInsertion g =ᶠ[𝓝 z] g := by
  filter_upwards [(ISDE.Finite.isOpen_strictPositiveFiniteChamber n).mem_nhds hz] with y hy
  exact strictGLSymmetricInsertion_eq_on_strict g hgU y hy.1


/-- The formal generator depends only on the germ of its test. -/
theorem glFormalGenerator_germ (θ : ℝ) {f g : (Fin n → ℝ) → ℝ}
    {z : Fin n → ℝ} (h : f =ᶠ[𝓝 z] g) :
    glFormalGenerator θ f z = glFormalGenerator θ g z := by
  unfold glFormalGenerator vectorPartial vectorSecondPartial
  rw [h.fderiv_eq, h.fderiv.fderiv_eq]

/-- An arbitrary smooth strict-chamber test admits a symmetric compact
insertion with the exact value and GL generator germ on any strict compact. -/
theorem exists_strictGL_symmetricInsertion {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ ISDE.Finite.strictPositiveFiniteChamber n)
    (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ z ∈ ISDE.Finite.strictPositiveFiniteChamber n, ContDiffAt ℝ ∞ F z) :
    ∃ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ z (e : Equiv.Perm (Fin n)), f (fun k => z (e k)) = f z) ∧
      ∀ z ∈ K, f =ᶠ[𝓝 z] F := by
  obtain ⟨g,hg,hgK,hgU,hgNear⟩ := ISDE.Finite.exists_contDiff_strictParticleCutoff hK hKU F hF
  refine ⟨strictGLSymmetricInsertion g, strictGLSymmetricInsertion_contDiff g hg,
    strictGLSymmetricInsertion_compact g hg.continuous hgK,
    strictGLSymmetricInsertion_symmetric g, fun z hz => ?_⟩
  exact (strictGLSymmetricInsertion_germ g hgU z (hKU hz)).trans (hgNear z hz)

end GLNSpde
