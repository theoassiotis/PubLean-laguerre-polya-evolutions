import GLNSpde.Entire.HuaPickrellISDEEmbedding

/-! The pinned finite orbital approximations in the receiving signed enhancement. -/

noncomputable section
open Filter
open scoped Topology

namespace GLNSpde
open Draft

set_option backward.isDefEq.respectTransparency false in
/-- Every signed enhanced point is the limit of finite rows at the
physical rank scaling, keeping both the trace and square mass. -/
theorem exists_huaPickrellFiniteSignedApproximation (v : Upsilon) :
    ∃ a : ∀ n, W (n+1), Tendsto (fun n => finiteSignedState (a n)) atTop (𝓝 v) := by
  obtain ⟨b, hb⟩ := ISDE.exists_tendsto_embedOrbitalRow (signedISDEOmega v)
  let a (n : ℕ) : W (n+1) := (signedISDERowHomeomorph (n+1)).symm (b n)
  refine ⟨a, ?_⟩
  have h := signedISDEOmegaHomeomorph.symm.continuous.continuousAt.tendsto.comp hb
  change Tendsto (fun n => signedStateOfISDEOmega (ISDE.embedOrbitalRow n (b n)))
    atTop (𝓝 (signedStateOfISDEOmega (signedISDEOmega v))) at h
  have he (n : ℕ) : signedStateOfISDEOmega (ISDE.embedOrbitalRow n (b n)) = finiteSignedState (a n) := by
    simpa only [a, Homeomorph.apply_symm_apply] using signedStateOfISDEOmega_embedOrbitalRow n (a n)
  simpa only [signedStateOfISDEOmega_inverse] using h.congr' (Eventually.of_forall he)

end GLNSpde
