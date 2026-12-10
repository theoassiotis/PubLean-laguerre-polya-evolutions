module

public import OV.GammaRootChangeVariables
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating out the total-Gamma coordinate -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace OV.Orbital

def OpenGapCoordinates {N : ℕ} (y : Tuple (N + 1)) : Set (Fin N → ℝ) :=
  {x | ∀ i, x i < y.x i.castSucc ∧ y.x i.succ < x i}

theorem isOpen_openGapCoordinates {N : ℕ} (y : Tuple (N + 1)) : IsOpen (OpenGapCoordinates y) := by
  simp only [OpenGapCoordinates, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt (continuous_apply i) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply i)))

theorem lintegral_gammaRootDomain_separated {N : ℕ} (y : Tuple (N + 1))
    (g : ℝ → ℝ≥0∞) (h : (Fin N → ℝ) → ℝ≥0∞) (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ r in GammaRootDomain y, g (r (Fin.last N)) * h (fun i => r i.castSucc) =
      (∫⁻ t in Ioi (0 : ℝ), g t) * ∫⁻ x in OpenGapCoordinates y, h x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)
  have hl (p : ℝ × (Fin N → ℝ)) : e.symm p (Fin.last N) = p.1 := by
    simp [e, MeasurableEquiv.piFinSuccAbove]
  have hi (p : ℝ × (Fin N → ℝ)) (i : Fin N) : e.symm p i.castSucc = p.2 i := by
    simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [← lintegral_indicator (isOpen_gammaRootDomain y).measurableSet]
  rw [← hp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  have he : (fun p : ℝ × (Fin N → ℝ) =>
      (GammaRootDomain y).indicator
        (fun r => g (r (Fin.last N)) * h (fun i => r i.castSucc)) (e.symm p)) =
      fun p => (Ioi (0 : ℝ)).indicator g p.1 * (OpenGapCoordinates y).indicator h p.2 := by
    funext p
    have hc : (fun i : Fin N => e.symm p i.castSucc) = p.2 := funext (hi p)
    have hm : e.symm p ∈ GammaRootDomain y ↔ 0 < p.1 ∧ p.2 ∈ OpenGapCoordinates y := by
      simp only [GammaRootDomain, OpenGapCoordinates, mem_ofPred_eq, hl, hi]
    by_cases ht : 0 < p.1 <;> by_cases hx : p.2 ∈ OpenGapCoordinates y <;>
      simp [Set.indicator, hm, ht, hx, hl, hc]
  rw [he]
  change (∫⁻ p : ℝ × (Fin N → ℝ), (Ioi (0 : ℝ)).indicator g p.1 *
    (OpenGapCoordinates y).indicator h p.2 ∂(volume : Measure ℝ).prod volume) = _
  rw [lintegral_prod_mul
    (hg.indicator (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))).aemeasurable
    (hh.indicator (isOpen_openGapCoordinates y).measurableSet).aemeasurable,
    lintegral_indicator measurableSet_Ioi,
    lintegral_indicator (isOpen_openGapCoordinates y).measurableSet]

end OV.Orbital
