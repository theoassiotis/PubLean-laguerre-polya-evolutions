import GLNSpde.Entire.RiderValkoISDEFiniteUniqueness
import GLNSpde.Entire.RiderValkoISDEEquilibriumBridge

/-! Assemble the Rider–Valkó branch with its exact equilibrium-kernel input. -/

namespace GLNSpde
open Draft



theorem theorem16RiderValko_of_equilibriumKernelBridge (ν : ℝ) (KBes : ℝ → ℝ → ℝ)
    (h : ∀ hν : -1 < ν, RiderValkoISDEEquilibriumKernelBridge ν hν KBes) :
    theorem16RiderValko ν KBes := by
  obtain ⟨hLimit,L,hL,hDynamics⟩ := riderValkoISDEEntireFamily_dynamics ν
  refine ⟨fun _ => riderValkoISDEFiniteLaw ν, riderValkoISDEFiniteLaw_specifiesFiniteLaws ν,
    riderValkoISDEFiniteLaw_interior ν, riderValkoISDEEntireFamily ν, hLimit,L,hL,hDynamics,?_⟩
  intro hν
  exact ⟨riderValkoISDENativeHalfGramStateLaw ν hν, riderValkoISDEEntireEquilibrium ν hν,
    h hν, riderValkoISDEEntireEquilibrium_graph ν hν, tendsto_riderValkoISDEEntireEquilibrium ν hν⟩

end GLNSpde
