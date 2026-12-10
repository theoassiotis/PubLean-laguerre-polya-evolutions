import ISDE.Approximation.FiniteWindowBase
import ISDE.Approximation.WindowDensityComposition
import ISDE.Approximation.WindowDensityStep
import ISDE.Finite.VandermondeTransform

/-! Equation (56) of arXiv:2408.00717v2 for the pinned Dixon–Anderson
corner links. The proof follows the decreasing-rank induction of
Olshanski, arXiv:1302.7116v1, Theorem 3.3. -/

open Filter MeasureTheory
open scoped ENNReal

namespace ISDE.Approximation

open OrbitalBeta.Draft

private theorem ae_nonneg_of_mul_descendingVandermonde {K : ℕ} {g : (Fin K → ℝ) → ℝ}
    (h : ∀ᵐ x ∂volume.restrict (descendingChamber K), 0 ≤ g x * descendingVandermonde x) :
    0 ≤ᵐ[volume.restrict (descendingChamber K)] g := by
  have hinj : ∀ᵐ (x : Fin K → ℝ) ∂volume, Function.Injective x := by
    rw [volume_pi]
    exact InterlacingDiffusions.ae_injective_tuple volume K
  filter_upwards [h, ae_restrict_of_ae hinj, ae_restrict_mem (measurableSet_descendingChamber K)]
    with x hx hinj hxch
  have hanti : Antitone x := hxch
  exact nonneg_of_mul_nonneg_left hx (ISDE.Finite.descendingVandermonde_pos
    (hanti.strictAnti_of_injective hinj))

private theorem finiteDACorner_windowDensity_fixedTop (N : ℕ) (b : Row (N+1))
    (hb : StrictAnti b.val) (n k : ℕ) (hN : n+k = N) (hn : 0 < n) :
    let g := normalizedWindowDeterminant (finiteKnots b.val) n (k+1)
    ((finiteDACorner k N (by omega) b).map Subtype.val =
      (volume.restrict (descendingChamber (k+1))).withDensity
        (fun y => ENNReal.ofReal (g y * descendingVandermonde y))) ∧
      (∀ᵐ y ∂volume.restrict (descendingChamber (k+1)), 0 ≤ g y * descendingVandermonde y) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      subst N
      exact finiteOrderedWindowSplineIdentity_adjacent k b hb
    · have hn' : 0 < n := Nat.pos_of_ne_zero h
      have hNk : n+(k+1) = N := by omega
      obtain ⟨hμ, hpos⟩ := ih (k+1) hNk hn'
      let g := normalizedWindowDeterminant (finiteKnots b.val) n (k+2)
      have hknots : Set.InjOn (finiteKnots b.val) (Set.Iio (n+(k+2))) := by
        rw [show n+(k+2) = N+1 by omega]
        exact injOn_finiteKnots hb
      obtain ⟨hbind, hnonneg⟩ := finiteDACorner_ordered_density_step k N (by omega)
        b g (measurable_normalizedWindowDeterminant ..)
        (integrable_normalizedWindowDeterminant hn' hknots)
        (ae_nonneg_of_mul_descendingVandermonde hpos) hμ
      have hae : ∀ᵐ y ∂volume.restrict (descendingChamber (k+1)),
          adjacentIntegratedWeight g y =
            normalizedWindowDeterminant (finiteKnots b.val) (n+1) (k+1) y * descendingVandermonde y := by
        filter_upwards [ae_restrict_mem (measurableSet_descendingChamber (k+1))] with y hy
        unfold adjacentIntegratedWeight upperInterlacingRegion
        rw [normalizedWindowDeterminant_rankStep hn' hknots (show Antitone y from hy)]
      constructor
      · exact hbind.trans (withDensity_congr_ae (hae.mono fun _ h => congrArg ENNReal.ofReal h))
      · exact (hae.and hnonneg).mono fun y hy => hy.1 ▸ hy.2

/-- The finite spline determinant (56) is the actual signed-chamber
Dixon–Anderson corner density for every strictly decreasing upper row.
Its real-valued weight is nonnegative almost everywhere before taking
the positive part in the measure representation. -/
theorem finiteOrderedWindowSplineIdentity : FiniteOrderedWindowSplineIdentity := by
  intro k n hn b hb
  exact finiteDACorner_windowDensity_fixedTop (n+k) b hb n k rfl hn

end ISDE.Approximation
