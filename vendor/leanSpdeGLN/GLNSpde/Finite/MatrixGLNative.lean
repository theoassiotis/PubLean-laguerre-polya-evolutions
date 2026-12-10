module

public import GLNSpde.Stochastic.CanonicalIto
public import GLNSpde.Draft.MatrixModel
public import MatrixBougerol.NaturalMultiplicativeProcess
public import MatrixBougerol.JointSourceMatrices
public import MatrixBougerol.JointInMeasureConvergence
import Mathlib.Tactic.Ring

/-! Actual invertible matrix construction at the pinned Matrix Bougerol
normalization. Its canonical coordinate equations are checked against the
same dyadic sums as the receiving weak equation. Time doubling converts
its noise coefficient to that of (3). -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.FiniteBrownianFiltration

namespace GLNSpde

open Draft

/-- Coordinate dyadic sum for the checked native right-multiplicative
matrix diffusion, whose noise scale is 1/sqrt(2). -/
noncomputable def nativeMatrixCoordinateSum {n : ℕ} {Ω : Type}
    (Z : Process Ω (MatrixDriver n → ℝ)) (B : MatrixDriver n → Time → Ω → ℝ)
    (c : MatrixDriver n) (T : Time) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ a, itoSum (fun t ω => diffusionCoordinates a (Z t ω) c) (B a) T m ω

/-- Independent real Brownian coordinates construct the invertible
native matrix process, and its coordinate equation holds using actual
dyadic matrix sums. No solution or inverse is supplied as an input. -/
theorem exists_native_matrix_dyadic {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (ν : ℝ) :
    ∃ Z : Process Ω (MatrixDriver n → ℝ),
      StronglyAdapted (naturalFiltration mB) Z ∧
      (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) ∧
      (∀ᵐ ω ∂P, matrixOfCoordinates (Z 0 ω) = 1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (matrixOfCoordinates (Z t ω))) ∧
      ∀ c T, TendstoInMeasure P (fun m => nativeMatrixCoordinateSum Z B c T m) atTop
        (fun ω => Z T ω c - Z 0 ω c -
          timeIntegral (fun t => ν * Z t ω c) T) := by
  obtain ⟨J, hJa, hJc, hJ0, hJI, hJunit⟩ :=
    MatrixBougerol.NaturalMultiplicativeProcess.exists_natural_multiplicative_solution B hB mB hpath ν
  let Z : Process Ω (MatrixDriver n → ℝ) := fun t ω => J t ω true
  have hZa : StronglyAdapted (naturalFiltration mB) Z := fun t =>
    (continuous_apply true).comp_stronglyMeasurable (hJa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    hJc.mono fun _ hc => (continuous_apply true).comp hc
  have hZi (c : MatrixDriver n) (T : Time) :
      (fun ω => Z T ω c - Z 0 ω c - timeIntegral (fun t => ν * Z t ω c) T) =ᵐ[P]
        fun ω => ∑ a, continuousLocalIto (hB a) (naturalFiltration mB)
          (stronglyAdapted_coordinate mB a)
          (fun s t hst => coordinate_increment_indep_past
            (fun a => (hB a).toIsPreBrownianReal) mB hpath a hst)
          (fun t ω => diffusionCoordinates a (Z t ω) c)
          (fun t => (lipschitzWith_diffusionCoordinate a c).continuous.comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (lipschitzWith_diffusionCoordinate a c).continuous.comp hc) T ω := by
    have hi := hJI true c T
    simpa only [jointDriftCoordinates, jointDiffusionCoordinates, driftCoordinates,
      ↓reduceIte, Z, Pi.smul_apply, smul_eq_mul, timeIntegral,
      intervalIntegral.integral_of_le T.coe_nonneg] using hi
  refine ⟨Z, hZa, hZc, hJ0.mono (fun _ h => h true),
    hJunit.mono (fun _ h t => (h t).1), ?_⟩
  intro c T
  have hsum := MatrixBougerol.JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
    (fun a m => itoSum (fun t ω => diffusionCoordinates a (Z t ω) c) (B a) T m)
    (fun a => continuousLocalIto (hB a) (naturalFiltration mB)
      (stronglyAdapted_coordinate mB a)
      (fun s t hst => coordinate_increment_indep_past
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a hst)
      (fun t ω => diffusionCoordinates a (Z t ω) c)
      (fun t => (lipschitzWith_diffusionCoordinate a c).continuous.comp_stronglyMeasurable (hZa t))
      (hZc.mono fun _ hc => (lipschitzWith_diffusionCoordinate a c).continuous.comp hc) T)
    (fun a _ m => by
      apply Measurable.aestronglyMeasurable
      unfold itoSum
      apply Finset.measurable_sum
      intro j _
      exact (((lipschitzWith_diffusionCoordinate a c).continuous.measurable.comp
        ((hZa _).mono ((naturalFiltration mB).le _)).measurable).mul
        ((mB a _).sub (mB a _))))
    (fun a _ => dyadicItoSum_tendstoInMeasure (hB a) (naturalFiltration mB)
      (stronglyAdapted_coordinate mB a)
      (fun s t hst => coordinate_increment_indep_past
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a hst)
      (fun t ω => diffusionCoordinates a (Z t ω) c)
      (fun t => (lipschitzWith_diffusionCoordinate a c).continuous.comp_stronglyMeasurable (hZa t))
      (hZc.mono fun _ hc => (lipschitzWith_diffusionCoordinate a c).continuous.comp hc) T)
  exact hsum.congr (fun _ => EventuallyEq.rfl) (hZi c T).symm

end GLNSpde
