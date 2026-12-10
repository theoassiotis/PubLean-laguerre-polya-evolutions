module

public import MatrixBougerol.CanonicalItoLeftSum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import MatrixBougerol.MultiplicativeReversalMesh
public import MatrixBougerol.MatrixInitialCoefficientItoSum
public import MatrixBougerol.JointInMeasureConvergence
public import MatrixBougerol.JointSourceMatrices

/-! Literal finite matrix Itô left sums converge to the existing actual
canonical integrals. Continuous random matrix multiplication preserves
in-measure convergence without moment assumptions. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto
open MatrixBougerol.MatrixInitialCoefficientItoSum
open MatrixBougerol.JointInMeasureConvergence
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.VariationIto MatrixBougerol.MatrixItoProduct

namespace MatrixBougerol.MultiplicativeReversalItoLimits

variable {Ω d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def matrixItoLeftSum (B : ι → ℝ≥0 → Ω → ℝ)
    (σ : ι → ℝ≥0 → Ω → Matrix d d ℂ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : Matrix d d ℂ :=
  ∑ a, ∑ k ∈ Finset.range (n+1),
    (B a (uniformItoTime T n (k+1)) ω-B a (uniformItoTime T n k) ω) •
      σ a (uniformItoTime T n k) ω

omit [Fintype d] [DecidableEq d] in
lemma entry_matrixItoLeftSum (B : ι → ℝ≥0 → Ω → ℝ)
    (σ : ι → ℝ≥0 → Ω → Matrix d d ℂ) (T : ℝ≥0) (n : ℕ) (ω : Ω)
    (r : Bool) (i j : d) :
    entry r i j (matrixItoLeftSum B σ T n ω) =
      ∑ a, InitiallyKnownItoReversal.randomLeftSum (B a) (matrixEntryCoordinate (σ a) r i j) T n ω := by
  cases r <;>
    simp only [matrixItoLeftSum, entry, Bool.false_eq_true, ↓reduceIte, Matrix.sum_apply,
      Complex.re_sum, Complex.im_sum, Matrix.smul_apply, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, zero_add, InitiallyKnownItoReversal.randomLeftSum,
      simpleItoSum, matrixEntryCoordinate, ComplexItoProduct.complexCoordinate, mul_comm]

/-- Entrywise in-measure convergence assembles into genuine matrix-valued
in-measure convergence for the ordinary finite matrix topology. -/
theorem matrix_tendstoInMeasure_of_entries
    (f : ℕ → Ω → Matrix d d ℂ) (g : Ω → Matrix d d ℂ)
    (hf : ∀ r i j n, AEStronglyMeasurable (fun ω => entry r i j (f n ω)) P)
    (hfg : ∀ r i j, TendstoInMeasure P (fun n ω => entry r i j (f n ω)) atTop
      (fun ω => entry r i j (g ω))) : TendstoInMeasure P f atTop g := by
  have hv := finite_pi_tendstoInMeasure
    (fun c : d × d × Bool => fun n ω => entry c.2.2 c.1 c.2.1 (f n ω))
    (fun c ω => entry c.2.2 c.1 c.2.1 (g ω))
    (fun c => hf c.2.2 c.1 c.2.1) (fun c => hfg c.2.2 c.1 c.2.1)
  have h := continuous_comp_tendstoInMeasure _ _
    (fun n => (aemeasurable_pi_iff.mpr fun c : d × d × Bool => (hf c.2.2 c.1 c.2.1 n).aemeasurable).aestronglyMeasurable) hv
    matrixOfCoordinates JointSourceMatrices.continuous_matrixOfCoordinates
  convert h using 1
  · funext n ω i j
    apply Complex.ext <;> rfl
  · funext ω i j
    apply Complex.ext <;> rfl

/-- Actual unbounded continuous adapted matrix integrands have their literal
uniform left-sum limit; no coefficient or state moment bound is assumed. -/
theorem matrixItoLeftSum_tendstoInMeasure
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (σ : ι → ℝ≥0 → Ω → Matrix d d ℂ)
    (hσa : ∀ a, StronglyAdapted ℱ (σ a))
    (hσc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω)) (T : ℝ≥0) :
    TendstoInMeasure P (matrixItoLeftSum B σ T) atTop (matrixItoSum hB ℱ hBa hind σ hσa hσc T) := by
  have hm (a : ι) (r : Bool) (i j : d) (n : ℕ) :=
    CanonicalItoLeftSum.randomLeftSum_measurable ℱ (hBa a) (matrixEntryCoordinate (σ a) r i j)
      (MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ (σ a) (hσa a) r i j) T n
  have hc (a : ι) (r : Bool) (i j : d) :=
    CanonicalItoLeftSum.continuousLocalIto_leftSum_tendstoInMeasure (hB a) ℱ (hBa a) (hind a)
      (matrixEntryCoordinate (σ a) r i j)
      (MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ (σ a) (hσa a) r i j)
      (MatrixProcessItoProduct.matrixEntryCoordinate_continuous (σ a) (hσc a) r i j) T
  apply matrix_tendstoInMeasure_of_entries
  · intro r i j n
    simpa only [entry_matrixItoLeftSum] using
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ => (hm a r i j n).aestronglyMeasurable)
  · intro r i j
    have h := JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
      (fun a => InitiallyKnownItoReversal.randomLeftSum (B a) (matrixEntryCoordinate (σ a) r i j) T)
      (fun a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (matrixEntryCoordinate (σ a) r i j)
        (MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ (σ a) (hσa a) r i j)
        (MatrixProcessItoProduct.matrixEntryCoordinate_continuous (σ a) (hσc a) r i j) T)
      (fun a _ n => (hm a r i j n).aestronglyMeasurable) (fun a _ => hc a r i j)
    simpa only [entry_matrixItoLeftSum, entry_matrixItoSum, coordinateItoSum] using h

/-- Arbitrary measurable left random matrices preserve in-measure limits.
No boundedness or integrability of the matrix multiplier is required. -/
theorem random_matrix_left_tendstoInMeasure
    (C : Ω → Matrix d d ℂ) (hC : AEStronglyMeasurable C P)
    (f : ℕ → Ω → Matrix d d ℂ) (g : Ω → Matrix d d ℂ)
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hfg : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω => C ω*f n ω) atTop (fun ω => C ω*g ω) := by
  have hconst : TendstoInMeasure P (fun (_ : ℕ) => C) atTop C :=
    tendstoInMeasure_of_tendsto_ae (fun _ => hC) (Eventually.of_forall fun _ => tendsto_const_nhds)
  exact continuous_comp_tendstoInMeasure _ _ (fun n => hC.prodMk (hf n))
    (prod_tendstoInMeasure _ _ _ _ (fun _ => hC) hf hconst hfg)
    (fun p : Matrix d d ℂ × Matrix d d ℂ => p.1*p.2) (continuous_fst.mul continuous_snd)

end MatrixBougerol.MultiplicativeReversalItoLimits
