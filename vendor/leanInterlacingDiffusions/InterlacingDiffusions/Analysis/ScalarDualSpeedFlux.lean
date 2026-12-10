module

public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjection

/-! Terminal derivatives of dual speed-normalized densities. Speed symmetry
transfers an actual reversed-source derivative without differentiating the
speed. Identifying this derivative with the literal primal C entry still
requires the named mixed cumulative/FTC identity, not symmetry alone. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace InterlacingDiffusions

/-- Local dual speed symmetry transfers a genuine reversed-source derivative
to the terminal derivative of the speed-normalized dual density. No derivative
of the speed function is assumed. -/
theorem hasDerivAt_normalized_dual_speed (phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (y u d : ℝ) (hmy : mhat y ≠ 0)
    (hmu : ∀ᶠ r in 𝓝 u, mhat r ≠ 0)
    (hsym : ∀ᶠ r in 𝓝 u, phat r y * mhat r = phat y r * mhat y)
    (hrev : HasDerivAt (fun r => phat r y) d u) :
    HasDerivAt (fun r => phat y r / mhat r) (d / mhat y) u := by
  apply (hrev.div_const (mhat y)).congr_of_eventuallyEq
  filter_upwards [hmu,hsym] with r hm hs
  exact (div_eq_div_iff hm hmy).mpr hs.symm

/-- The actual cumulative dual derivative identifies the normalized dual
primitive, retaining all endpoint atoms already included in the cumulative. -/
theorem diffusionTerminalPrimitive_eq_normalized_dual
    (F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (y u : ℝ)
    (hmy : mhat y ≠ 0) (hmu : mhat u ≠ 0)
    (hCDF : HasDerivAt (fun r => F r u) (-phat u y) y)
    (hsym : phat u y * mhat u = phat y u * mhat y) :
    diffusionTerminalPrimitive F mhat y u = phat y u / mhat u := by
  apply (eq_div_iff hmu).mpr
  simpa only [mul_comm] using diffusionTerminalPrimitive_speed F phat mhat y u hmy hCDF.deriv hsym

/-- Once the genuine two-cumulative-derivative/FTC identity is supplied, the
literal normalized primal C entry is the actual terminal flux derivative of
the dual speed-normalized density. The mixed identity remains explicit. -/
theorem literal_C_eq_terminal_dual_flux
    (p phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (y u d : ℝ)
    (hmy : mhat y ≠ 0) (hmu : ∀ᶠ r in 𝓝 u, mhat r ≠ 0)
    (hsym : ∀ᶠ r in 𝓝 u, phat r y * mhat r = phat y r * mhat y)
    (hrev : HasDerivAt (fun r => phat r y) d u)
    (hMixedCDF_FTC : deriv (fun r => p r u) y = -d) :
    diffusionTerminalC p mhat y u = deriv (fun r => phat y r / mhat r) u := by
  rw [(hasDerivAt_normalized_dual_speed phat mhat y u d hmy hmu hsym hrev).deriv,
    diffusionTerminalC,hMixedCDF_FTC]
  simp only [div_eq_mul_inv]
  ring

end InterlacingDiffusions
