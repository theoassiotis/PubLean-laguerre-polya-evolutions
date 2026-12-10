import GLNSpde.Draft.Gibbs
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! The exterior coordinates in the Gibbs law of Proposition 2.16. -/

noncomputable section

open MeasureTheory

namespace GLNSpde
open Draft

/-- The literal infinite exterior observation index of the receiving
Gibbs definition, including both endpoints of the resampling slab. -/
abbrev GLGibbsExteriorIndex (l k : ℕ) (a b : Time) :=
  {q : ℕ × Time // ¬ (l ≤ q.1 ∧ q.1 < l+k ∧ a < q.2 ∧ q.2 < b)}

def glGibbsExteriorCoordinates (l k : ℕ) (a b : Time) (p : Path UpsilonPlus)
    (q : GLGibbsExteriorIndex l k a b) : ℝ := (p q.val.2).val.1 q.val.1

theorem external_eq_comap_glGibbsExteriorCoordinates (l k : ℕ) (a b : Time) :
    external l k a b = MeasurableSpace.comap (glGibbsExteriorCoordinates l k a b) inferInstance := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]
  rfl

theorem measurable_glGibbsExteriorCoordinate {l k : ℕ} {a b : Time}
    (q : GLGibbsExteriorIndex l k a b) :
    Measurable[external l k a b] (fun p => (p q.val.2).val.1 q.val.1) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun q : GLGibbsExteriorIndex l k a b =>
    MeasurableSpace.comap (fun p : Path UpsilonPlus => (p q.val.2).val.1 q.val.1) (borel ℝ)) q

theorem continuous_glGibbsExteriorCoordinate {l k : ℕ} {a b : Time}
    (q : GLGibbsExteriorIndex l k a b) :
    Continuous (fun p : Path UpsilonPlus => (p q.val.2).val.1 q.val.1) :=
  (continuous_apply q.val.1).comp (continuous_fst.comp
    (continuous_subtype_val.comp (continuous_eval_const q.val.2)))

theorem glGibbsExterior_le (l k : ℕ) (a b : Time) :
    external l k a b ≤ (inferInstance : MeasurableSpace (Path UpsilonPlus)) := by
  apply iSup_le
  intro q
  exact measurable_iff_comap_le.mp (continuous_glGibbsExteriorCoordinate q).measurable

end GLNSpde
