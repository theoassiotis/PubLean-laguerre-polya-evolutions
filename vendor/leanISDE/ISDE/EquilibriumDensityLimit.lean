import ISDE.Characteristic.MixedFiniteScaling
import ISDE.InverseBesselDilation

/-! Compatibility of the finite half-Gram limit with a change of equilibrium scale. -/

open Filter MeasureTheory
open scoped NNReal Topology

namespace ISDE

open ISDE.Finite

theorem tendsto_finiteMatrixHalfGramEquilibrium_embedUnscaled (η : ℝ) (hη : -1 < η) :
    Tendsto (fun n : ℕ => (finiteMatrixHalfGramEquilibrium η (n+1) (Nat.succ_pos n) hη).map
      embedUnscaled) atTop (𝓝 (inverseLaguerreBoundaryHalfGramEquilibrium η hη)) := by
  apply (tendsto_coherentFiniteInitialLaw_embedUnscaled _).congr
  intro n
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_coherentFiniteInitialLaw, inverseLaguerreBoundaryHalfGramEquilibrium_link]

theorem inverseLaguerreBoundaryHalfGramEquilibrium_eq_dilation_of_finite
    {η : ℝ} (hη : -1 < η) {μ : ProbabilityMeasure OmegaPlus}
    (m : ∀ n : ℕ, ProbabilityMeasure (WFin (n + 1))) (c : ℝ≥0)
    (hFinite : ∀ n, (m n).map (dilateFiniteRow c) =
      finiteMatrixHalfGramEquilibrium η (n+1) (Nat.succ_pos n) hη)
    (hLimit : Tendsto (fun n => (m n).map embedUnscaled) atTop (𝓝 μ)) :
    inverseLaguerreBoundaryHalfGramEquilibrium η hη = μ.map (dilateEnhanced c) := by
  have h := tendsto_map_embedUnscaled_dilated m hLimit c
  simp_rw [hFinite] at h
  exact tendsto_nhds_unique (tendsto_finiteMatrixHalfGramEquilibrium_embedUnscaled η hη) h

/-- An inverse-Bessel lift and its half dilation are distinct enhanced
probability laws. -/
theorem inverseBesselEquilibrium_ne_halfDilation {η : ℝ} (M : BesselEquilibrium η) :
    M.enhanced.map (dilateEnhanced (1 / 2)) ≠ M.enhanced := by
  intro h
  have hl := (isEquilibriumLift_map_dilate M.enhanced_spec (1 / 2)).2
  rw [h, M.enhanced_spec.2] at hl
  exact map_dilateParticles_ne_of_ae_top_pos (by norm_num)
    (M.inverseBessel_spec.1.mono fun _ hx => hx.1.2 0) hl.symm

end ISDE
