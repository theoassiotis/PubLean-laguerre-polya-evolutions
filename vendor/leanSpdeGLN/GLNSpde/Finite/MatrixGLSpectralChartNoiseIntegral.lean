module

public import GLNSpde.Finite.MatrixGLSpectralChartAllTime
public import MatrixBougerol.ContinuousLocalItoLinearity

/-! Collapse the coordinate partial-integral expression in the genuine
Gram Itô rule to the canonical integral of the genuine spectral gradient
against each original matrix driver. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.GeneralContinuousVectorIto MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousLocalItoLinearity MatrixBougerol.FiniteLinearItoAssembly

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

noncomputable def glGramNoiseCoefficient {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (g : (MatrixDriver n → ℝ) → ℝ) (q : MatrixDriver n) : Process Ω ℝ :=
  fun t ω => ∑ c, vectorPartial g c (glGramCoordinates M t ω) * glGramCoordinateDiffusion M c q t ω

theorem glGramNoiseCoefficient_adapted {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (q : MatrixDriver n) :
    StronglyAdapted F (glGramNoiseCoefficient M g q) := fun t =>
  Finset.stronglyMeasurable_fun_sum _ fun c _ =>
    ((vectorPartial_continuous g hg c).comp_stronglyMeasurable (glGramCoordinates_adapted F M hMa t)).mul
      (glGramCoordinateDiffusion_adapted F M hMa c q t)

theorem glGramNoiseCoefficient_continuous {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (M : Process Ω (ComplexMatrix n))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (q : MatrixDriver n) :
    ∀ᵐ ω ∂P, Continuous (fun t => glGramNoiseCoefficient M g q t ω) := by
  filter_upwards [glGramCoordinates_continuous M hMc,
    ae_all_iff.mpr fun c => glGramCoordinateDiffusion_continuous M hMc c q] with ω hX hK
  exact continuous_finsetSum _ fun c _ => ((vectorPartial_continuous g hg c).comp hX).mul (hK c)

/-- Exact coordinate expansion of the actual first Fréchet derivative. -/
theorem glGramNoiseCoefficient_eq_fderiv {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (g : (MatrixDriver n → ℝ) → ℝ)
    (q : MatrixDriver n) (t : Time) (ω : Ω) :
    glGramNoiseCoefficient M g q t ω =
      fderiv ℝ g (coordinatesOfMatrix (glLeftGram (M t ω)))
        (coordinatesOfMatrix (glLeftGramDiffusion q (M t ω))) := by
  exact (clm_coordinate_expansion _ _).symm

section Source

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (g : (MatrixDriver n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g)

noncomputable def glGramNoiseIntegral (q : MatrixDriver n) : Process Ω ℝ :=
  continuousLocalIto (hB q) F (hBa q) (hind q) (glGramNoiseCoefficient M g q)
    (glGramNoiseCoefficient_adapted F M hMa g hg q) (glGramNoiseCoefficient_continuous M hMc g hg q)

/-- The actual canonical gradient integral is the finite sum of the
actual canonical partial integrals in the vector Itô implementation. -/
theorem glGramNoiseIntegral_eq_partials (q : MatrixDriver n) : ∀ᵐ ω ∂P, ∀ T,
    glGramNoiseIntegral B hB F hBa hind M hMa hMc g hg q T ω =
      ∑ c, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q T ω := by
  let H (c : MatrixDriver n) (t : Time) (ω : Ω) :=
    vectorPartial g c (glGramCoordinates M t ω)*glGramCoordinateDiffusion M c q t ω
  have hHa (c) : StronglyAdapted F (H c) := fun t =>
    ((vectorPartial_continuous g hg c).comp_stronglyMeasurable (glGramCoordinates_adapted F M hMa t)).mul
      (glGramCoordinateDiffusion_adapted F M hMa c q t)
  have hHc (c) : ∀ᵐ ω ∂P, Continuous (fun t => H c t ω) := by
    filter_upwards [glGramCoordinates_continuous M hMc,glGramCoordinateDiffusion_continuous M hMc c q]
      with ω hX hK
    exact ((vectorPartial_continuous g hg c).comp hX).mul hK
  have hh := continuousLocalIto_finite_linear (hB q) F (hBa q) (hind q)
    (fun _ : MatrixDriver n => (1:ℝ)) H hHa hHc
  have he : finiteLinearProcess (fun _ : MatrixDriver n => (1:ℝ)) H = glGramNoiseCoefficient M g q := by
    funext t ω
    simp only [finiteLinearProcess,glGramNoiseCoefficient,H,one_mul]
  have hi := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_indistinguishable
    (hB q) F (hBa q) (hind q) (glGramNoiseCoefficient M g q)
    (finiteLinearProcess (fun _ : MatrixDriver n => (1:ℝ)) H)
    (glGramNoiseCoefficient_adapted F M hMa g hg q)
    (finiteLinearProcess_adapted F (fun _ : MatrixDriver n => (1:ℝ)) H hHa)
    (glGramNoiseCoefficient_continuous M hMc g hg q)
    (finiteLinearProcess_continuous (fun _ : MatrixDriver n => (1:ℝ)) H hHc)
    (Filter.Eventually.of_forall fun ω t => congrFun (congrFun he.symm t) ω)
  filter_upwards [hi,hh] with ω hω hsum T
  have hf := (hω T).trans (hsum T)
  simpa only [glGramNoiseIntegral,glGramPartialIto,partialIto,
    weightedLocalIto,one_mul,H] using hf

/-- Finite summation over the common matrix drivers gives the exact
single-gradient stochastic term, simultaneously at all times. -/
theorem glGramNoiseIntegral_sum_eq_partials : ∀ᵐ ω ∂P, ∀ T,
    (∑ c, ∑ q, glGramPartialIto B hB F hBa hind M hMa hMc g hg c q T ω) =
      ∑ q, glGramNoiseIntegral B hB F hBa hind M hMa hMc g hg q T ω := by
  filter_upwards [ae_all_iff.mpr (glGramNoiseIntegral_eq_partials B hB F hBa hind M hMa hMc g hg)] with ω hω T
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  exact (hω q T).symm

end Source

end GLNSpde
