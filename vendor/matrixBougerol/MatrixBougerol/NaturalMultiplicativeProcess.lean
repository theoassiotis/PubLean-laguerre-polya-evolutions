module

public import MatrixBougerol.FiniteBrownianFiltration
public import MatrixBougerol.MultiplicativeProcessConstruction

/-!
# Multiplicative matrices from independent Brownian coordinates

The only probabilistic inputs are a finite family of actual real Brownian
processes, measurable evaluations, and independence of their whole paths.
Their common natural filtration and every individual/mixed increment-past
condition needed by the genuine SDE construction and matrix Itô product are
produced internally. No solution, inverse, or joint-past independence is assumed.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.FiniteBrownianFiltration

namespace MatrixBougerol.NaturalMultiplicativeProcess

/-- Conjugate transposition preserves the actual inverse identification. -/
lemma inverse_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (M K : Matrix n n ℂ) (hK : K = M⁻¹) : Kᴴ = (Mᴴ)⁻¹ := by
  rw [hK, Matrix.conjTranspose_nonsing_inv]

/-- A constructed joint multiplicative matrix and its inverse, at arbitrary
real drift, driven by the given independent real Brownian coordinates.
The coefficient normalisation is exactly M dW / sqrt(2); both matrix initial
values are I. The natural-filtration conditions are conclusions of Brownian
independence, not additional input hypotheses. -/
theorem exists_natural_multiplicative_solution
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) P)
    (mB : ∀ j t, Measurable (B j t))
    (hpath : iIndepFun (fun j ω t => B j t ω) P) (ν : ℝ) :
    ∃ Z : ℝ≥0 → Ω → Bool → n × n × Bool → ℝ,
    ∃ hZa : StronglyAdapted (naturalFiltration mB) Z,
    ∃ hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω),
      (∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1) ∧
      (∀ b c S, (fun ω => Z S ω b c - Z 0 ω b c -
        ∫ u in Ioc (0 : ℝ) (S : ℝ), jointDriftCoordinates ν (Z u.toNNReal ω) b c) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) (naturalFiltration mB)
          (stronglyAdapted_coordinate mB j)
          (fun s t hst => coordinate_increment_indep_past (s := s) (t := t)
            (fun j => (hB j).toIsPreBrownianReal) mB hpath j hst)
          (fun t ω => jointDiffusionCoordinates j (Z t ω) b c)
          (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) S ω) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (matrixOfCoordinates (Z t ω true)) ∧
        matrixOfCoordinates (Z t ω false) = (matrixOfCoordinates (Z t ω true))⁻¹ ∧
        (matrixOfCoordinates (Z t ω false))ᴴ = ((matrixOfCoordinates (Z t ω true))ᴴ)⁻¹) := by
  obtain ⟨Z, hZa, hZc, hZ0, hZI, hinv⟩ :=
    MultiplicativeProcessConstruction.exists_joint_multiplicative_solution B hB
      (naturalFiltration mB) (stronglyAdapted_coordinate mB)
      (fun j s t hst => coordinate_increment_indep_past (s := s) (t := t)
        (fun j => (hB j).toIsPreBrownianReal) mB hpath j hst)
      (fun i j hij s t _ => distinct_increment_indepFun hpath i j hij s t)
      (fun i j _ s t hst => pair_increment_indep_past
        (fun j => (hB j).toIsPreBrownianReal) mB hpath i j hst) ν
  refine ⟨Z, hZa, hZc, hZ0, hZI, ?_⟩
  filter_upwards [hinv] with ω hω
  intro t
  exact ⟨(hω t).1, (hω t).2, inverse_conjTranspose _ _ (hω t).2⟩

end MatrixBougerol.NaturalMultiplicativeProcess
