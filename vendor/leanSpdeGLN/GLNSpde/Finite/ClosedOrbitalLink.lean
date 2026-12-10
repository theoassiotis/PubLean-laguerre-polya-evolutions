module

public import GLNSpde.Draft.States
public import HuaPickrell.BoundaryMatrixCorners

/-! The genuine beta-two Haar link on the GL finite closed chambers. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open OrbitalBeta.Draft OrbitalBeta.Foundations
open HuaPickrell.BoundaryMatrix

namespace GLNSpde
open Draft

/-- The beta-two value of the Orbital Beta shape parameter. -/
def glOrbitalTheta : PositiveTheta := ⟨1, zero_lt_one⟩

/-- Forget the positivity certificate, retaining order and coordinates. -/
def glOrbitalRow {n : ℕ} (x : WPlus n) : Row n := ⟨x.val, x.property.1⟩

theorem continuous_glOrbitalRow {n : ℕ} : Continuous (glOrbitalRow (n := n)) :=
  continuous_subtype_val.subtype_mk _

/-- Positive-part projection on the signed chamber. It agrees with the
original coordinates on the nonnegative support of the orbital kernel. -/
def glOrbitalPositivePart {n : ℕ} (a : Row n) : WPlus n :=
  ⟨fun i => max (a.val i) 0, fun _ _ hij => max_le_max_right _ (a.property hij), fun _ => le_max_right _ _⟩

theorem continuous_glOrbitalPositivePart {n : ℕ} :
    Continuous (glOrbitalPositivePart (n := n)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).max continuous_const

/-- Genuine finite closed-chamber link, from paper rank `k+2` to `k+1`. -/
def glClosedOrbitalLink (k : ℕ) : Kernel (WPlus (k + 2)) (WPlus (k + 1)) :=
  ((OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k).comap glOrbitalRow
      continuous_glOrbitalRow.measurable).map glOrbitalPositivePart

instance glClosedOrbitalLink_isMarkov (k : ℕ) : IsMarkovKernel (glClosedOrbitalLink k) :=
  Kernel.IsMarkovKernel.map _ continuous_glOrbitalPositivePart.measurable

theorem continuous_glClosedOrbitalLink (k : ℕ) :
    Continuous (fun x : WPlus (k + 2) => (glClosedOrbitalLink k x).toProbabilityMeasure) := by
  have hm := ProbabilityMeasure.continuous_map (f := glOrbitalPositivePart (n := k + 1))
    continuous_glOrbitalPositivePart
  have h := hm.comp ((OrbitalBeta.dixonAnderson_feller (.finite glOrbitalTheta) k).comp continuous_glOrbitalRow)
  refine h.congr ?_
  intro x
  apply ProbabilityMeasure.toMeasure_injective
  change ((OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k (glOrbitalRow x)).toProbabilityMeasure.map
    glOrbitalPositivePart : Measure (WPlus (k + 1))) = _
  rw [ProbabilityMeasure.toMeasure_map]
  change ((OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k (glOrbitalRow x)).map
    glOrbitalPositivePart) = glClosedOrbitalLink k x
  rw [glClosedOrbitalLink, Kernel.map_apply _ continuous_glOrbitalPositivePart.measurable, Kernel.comap_apply]

/-- The signed pushforward of the true nonnegative kernel is exactly the
original Dixon–Anderson kernel, including boundary rows. -/
theorem glClosedOrbitalLink_map_signed (k : ℕ) (x : WPlus (k + 2)) :
    (glClosedOrbitalLink k x).map glOrbitalRow =
      OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k (glOrbitalRow x) := by
  rw [glClosedOrbitalLink, Kernel.map_apply _ continuous_glOrbitalPositivePart.measurable,
    Kernel.comap_apply, Measure.map_map continuous_glOrbitalRow.measurable
      continuous_glOrbitalPositivePart.measurable]
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  filter_upwards [((OrbitalBeta.dixonAnderson_spec (.finite glOrbitalTheta)).2 k (glOrbitalRow x)).1]
    with a ha
  apply Subtype.ext
  funext i
  exact max_eq_left ((x.property.2 i.succ).trans (ha i).1)

/-- Haar orbital sampling followed by taking the leading principal corner
has the true ordered Dixon–Anderson spectrum, before the positivity adapter. -/
theorem glHaarCorner_spectrum (k : ℕ) (x : WPlus (k + 2)) :
    (orbitalKernel (k + 2) (glOrbitalRow x)).map
      (spectrum ∘ corner (Nat.le_succ (k + 1))) =
        OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k (glOrbitalRow x) := by
  let K := OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k
  have hc := measurable_corner (Nat.le_succ (k + 1))
  have hs := measurable_spectrum (k + 1)
  have h := orbitalKernel_map_corner (k := k)
    (haarRowDirichlet (k + 1) (Fin.last (k + 1)) glOrbitalTheta rfl)
  change (orbitalKernel (k + 2) (glOrbitalRow x)).map
    (spectrum ∘ corner (Nat.le_succ (k + 1))) = _
  rw [← Measure.map_map hs hc, ← Kernel.map_apply _ hc, h, Kernel.comp_apply,
    Measure.map_comp _ _ hs]
  have hId : (orbitalKernel (k + 1)).map spectrum = Kernel.id := by
    ext1 z
    rw [Kernel.map_apply _ hs, orbitalKernel_spectrum, Kernel.id_apply]
  rw [hId]
  exact Measure.bind_dirac

/-- The closed receiving link is the physical positive corner of a
Haar orbit. The spectrum agrees almost surely with its nonnegative part. -/
theorem glHaarCornerLaw_eq_glClosedOrbitalLink (k : ℕ) (x : WPlus (k + 2)) :
    (orbitalKernel (k + 2) (glOrbitalRow x)).map
      (fun A => glOrbitalPositivePart (spectrum (corner (Nat.le_succ (k + 1)) A))) =
        glClosedOrbitalLink k x := by
  change (orbitalKernel (k + 2) (glOrbitalRow x)).map
    (glOrbitalPositivePart ∘ (spectrum ∘ corner (Nat.le_succ (k + 1)))) = _
  rw [← Measure.map_map continuous_glOrbitalPositivePart.measurable
    ((measurable_spectrum (k + 1)).comp (measurable_corner (Nat.le_succ (k + 1)))),
    glHaarCorner_spectrum, glClosedOrbitalLink,
    Kernel.map_apply _ continuous_glOrbitalPositivePart.measurable, Kernel.comap_apply]

end GLNSpde
