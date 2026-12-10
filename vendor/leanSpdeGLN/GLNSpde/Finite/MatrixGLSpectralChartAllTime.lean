module

public import GLNSpde.Finite.MatrixGLSpectralChartLocalIto
public import MatrixBougerol.LocalFiniteDriverItoSums

/-! An all-time probability-one event for smooth Gram tests. This is the
checked continuity adapter needed to evaluate local spectral Itô at random
prefix times without incorrectly interchanging an uncountable intersection
with almost-sure equality. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.GeneralContinuousVectorIto MatrixBougerol.LocalFiniteDriverItoSums

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The smooth Gram test generator is continuous as a function of the
actual matrix, including at repeated and zero singular values. -/
theorem continuous_glGramGenerator {n : ℕ} (θ : ℝ) (g : (MatrixDriver n → ℝ) → ℝ)
    (hg : ContDiff ℝ 2 g) : Continuous (glGramGenerator θ g) := by
  have hcoord (c : MatrixDriver n) : Continuous (fun M : ComplexMatrix n => coordinatesOfMatrix M c) :=
    MatrixBougerol.JointSourceMatrices.continuous_entry c.2.2 c.1 c.2.1
  have hgram : Continuous (glLeftGram (n := n)) := by unfold glLeftGram; fun_prop
  have hX : Continuous (fun M : ComplexMatrix n => coordinatesOfMatrix (glLeftGram M)) := by
    apply continuous_pi
    intro c
    exact (hcoord c).comp hgram
  apply Continuous.add
  · apply continuous_finsetSum
    intro c _
    exact ((vectorPartial_continuous g hg c).comp hX).mul
      ((hcoord c).comp (hgram.const_smul (2*(θ:ℂ)+2*(n:ℂ))))
  · apply Continuous.const_mul
    apply continuous_finsetSum
    intro c _
    apply continuous_finsetSum
    intro d _
    apply ((vectorSecondPartial_continuous g hg c d).comp hX).mul
    apply continuous_finsetSum
    intro q _
    exact ((hcoord c).comp (continuous_glLeftGramDiffusion q)).mul
      ((hcoord d).comp (continuous_glLeftGramDiffusion q))

/-- The genuine canonical weighted Itô integral appearing in the Gram
formula has a continuous version already selected by its definition. -/
theorem glGramPartialIto_continuous {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (c q : MatrixDriver n) :
    ∀ᵐ ω ∂P, Continuous (fun t => glGramPartialIto B hB F hBa hind M hMa hMc g hg c q t ω) := by
  unfold glGramPartialIto partialIto weightedLocalIto
  exact (continuousLocalIto_spec (hB q) F (hBa q) (hind q) _ _ _).2.1

/-- A single probability-one event supports the exact smooth Gram Itô
formula simultaneously at every nonnegative real time. -/
theorem glMatrix_leftGram_generatorIto_allTime {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T))
    (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      g (glGramCoordinates M T ω) - g (glGramCoordinates M 0 ω) =
        (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q T ω) +
          timeIntegral (fun t => glGramGenerator θ g (M t ω)) T := by
  let q := TopologicalSpace.denseSeq Time
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq Time
  have hIc := ae_all_iff.mpr fun c => ae_all_iff.mpr fun a =>
    glGramPartialIto_continuous B hB F hBa hind M hMa hMc g hg c a
  have hEq := ae_all_iff.mpr fun k => glMatrix_leftGram_generatorIto B hB F hBa hind
    hcross hjoint M hMa hMc θ hMI g hg (q k)
  filter_upwards [hMc, glGramCoordinates_continuous M hMc, hIc, hEq] with ω hM hX hI he
  have hleft : Continuous (fun T => g (glGramCoordinates M T ω) - g (glGramCoordinates M 0 ω)) :=
    (hg.continuous.comp hX).sub continuous_const
  have hint : Continuous (fun T => timeIntegral (fun t => glGramGenerator θ g (M t ω)) T) := by
    unfold timeIntegral
    have hi (s t : ℝ) : IntervalIntegrable
        (fun r : ℝ => glGramGenerator θ g (M r.toNNReal ω)) volume s t :=
      (((continuous_glGramGenerator θ g hg).comp hM).comp continuous_real_toNNReal).intervalIntegrable s t
    exact (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
  have hright : Continuous (fun T =>
      (∑ c, ∑ a, glGramPartialIto B hB F hBa hind M hMa hMc g hg c a T ω) +
        timeIntegral (fun t => glGramGenerator θ g (M t ω)) T) :=
    (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun a _ => hI c a).add hint
  exact fun T => congrFun (hq.equalizer hleft hright (funext he)) T

end GLNSpde
