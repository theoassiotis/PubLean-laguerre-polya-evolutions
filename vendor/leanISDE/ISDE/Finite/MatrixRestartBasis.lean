import ISDE.Finite.MatrixSDE
import MatrixBougerol.BrownianFutureIndependence
import MatrixBougerol.CanonicalItoTimeShiftBase
import MatrixBougerol.NaturalFiltrationItoTransfer

/-! The actual future drivers for the deterministic-time restart of the
matrix diffusion. The future-natural and shifted original filtrations
are distinguished explicitly. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.BrownianFutureIndependence
open MatrixBougerol.CanonicalItoTimeShift

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Repackage actual jointly independent Brownian paths in their natural
filtration as the source driver's exact type. -/
noncomputable def naturalFiniteSourceBrownianBasis [IsProbabilityMeasure P] (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hi : iIndepFun (fun a w t => B a t w) P) : SourceBrownianBasis d Ω P where
  B := B
  brownian := hB
  filtration := naturalFiltration mB
  adapted := stronglyAdapted_coordinate mB
  independent := fun a s t hst =>
    coordinate_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hi a hst
  cross := fun a b hab s t _ =>
    (hi.comp (fun _ (f : ℝ≥0 → ℝ) => f t - f s)
      (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))).indepFun hab
  joint := fun a b _ s t hst =>
    pair_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hi a b hst

/-- The shifted original filtration supports the source Brownian basis.
Each Brownian path is restarted by subtracting its value at the cut time. -/
noncomputable def shiftedSourceBrownianBasis [IsProbabilityMeasure P]
    (D : SourceBrownianBasis d Ω P) (s : ℝ≥0) : SourceBrownianBasis d Ω P where
  B a := shiftedBrownian (D.B a) s
  brownian a := shiftedBrownian_isBrownian (D.brownian a) s
  filtration := shiftedFiltration D.filtration s
  adapted a := shiftedBrownian_adapted D.filtration (D.B a) (D.adapted a) s
  independent a := shiftedBrownian_increment_indep D.filtration (D.B a) (D.independent a) s
  cross := by
    intro a b hab u v huv
    have he (i : Fin d) : (fun w =>
        shiftedBrownian (D.B i) s v w - shiftedBrownian (D.B i) s u w) =
        (fun w => D.B i (s+v) w - D.B i (s+u) w) := by
      funext w
      unfold shiftedBrownian
      ring
    rw [he a, he b]
    exact D.cross a b hab _ _ (by gcongr)
  joint := by
    intro a b hab u v huv
    have he : (fun w =>
        (shiftedBrownian (D.B a) s v w - shiftedBrownian (D.B a) s u w,
          shiftedBrownian (D.B b) s v w - shiftedBrownian (D.B b) s u w)) =
        (fun w => (D.B a (s+v) w - D.B a (s+u) w, D.B b (s+v) w - D.B b (s+u) w)) := by
      funext w
      apply Prod.ext <;> unfold shiftedBrownian <;> ring
    rw [he]
    exact D.joint a b hab _ _ (by gcongr)

theorem shiftedSource_independent_paths [IsProbabilityMeasure P]
    (D : SourceBrownianBasis d Ω P) (hi : iIndepFun (fun a w t => D.B a t w) P) (s : ℝ≥0) :
    iIndepFun (fun a w t => (shiftedSourceBrownianBasis D s).B a t w) P :=
  hi.comp (fun _ (f : ℝ≥0 → ℝ) t => f (s+t)-f s)
    (fun _ => Measurable.of_eval fun t => (measurable_pi_apply (s+t)).sub (measurable_pi_apply s))

/-- The future-natural filtration is contained in the shifted original
filtration and the entire future field is independent of the source past. -/
theorem naturalSource_future_information [IsProbabilityMeasure P]
    (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hi : iIndepFun (fun a w t => B a t w) P) (s : ℝ≥0) :
    let D := naturalFiniteSourceBrownianBasis B hB mB hi
    let S := shiftedSourceBrownianBasis D s
    let mS := fun a t => ((S.adapted a t).mono (S.filtration.le t)).measurable
    (naturalFiltration mS ≤ S.filtration) ∧
      Indep (MeasurableSpace.comap (fun w a t => S.B a t w) inferInstance) (D.filtration s) P := by
  dsimp only
  constructor
  · intro t
    exact MatrixBougerol.NaturalFiltrationItoTransfer.naturalFiltration_le _ _
      (shiftedSourceBrownianBasis (naturalFiniteSourceBrownianBasis B hB mB hi) s).adapted t
  · exact curried_future_indep_natural (fun a => (hB a).toIsPreBrownianReal) mB hi s

/-- The product source for the matrix SDE has genuinely independent paths. -/
theorem faithfulFilteredBrownianBasis_independent_paths (d : ℕ) :
    iIndepFun (fun a w t => (faithfulFilteredBrownianBasis d).B a t w) (faithfulBrownianMeasure d) := by
  change iIndepFun (fun a (w : FaithfulBrownianSpace d) t =>
    ScalarBrownianConstruction.process t (w a)) (Measure.pi fun _ => ScalarBrownianConstruction.measure)
  exact iIndepFun_pi (fun _ => (Measurable.of_eval ScalarBrownianConstruction.measurable_process).aemeasurable)

end ISDE.Finite
