module

public import MatrixBougerol.MultiplicativeProcessConstruction
public import MatrixBougerol.FiniteBrownianFiltration

/-!
# Source-specific uniqueness of the multiplicative matrix SDE

A genuine joint solution and its inverse are constructed internally. Each
competing continuous adapted solution is multiplied by that same inverse,
using the actual unrestricted matrix Itô formula. This proves uniqueness
for the paper's homogeneous multiplicative coefficients without a moment
or amplitude restriction. No generic local-SDE uniqueness is asserted.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.FiniteBrownianFiltration

namespace MatrixBougerol.MultiplicativeUniqueness

set_option backward.isDefEq.respectTransparency false in
/-- Pathwise uniqueness for the actual source multiplicative SDE, with ν
arbitrary and right Brownian multiplication normalized by 1/sqrt(2).
The proof constructs an inverse internally, rather than assuming one. -/
theorem multiplicative_pathwise_unique
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (X Y : ℝ≥0 → Ω → n × n × Bool → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX0 : ∀ᵐ ω ∂P, matrixOfCoordinates (X 0 ω) = 1)
    (hY0 : ∀ᵐ ω ∂P, matrixOfCoordinates (Y 0 ω) = 1)
    (hXI : ∀ c S, (fun ω => X S ω c - X 0 ω c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates ν (X u.toNNReal ω) c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => diffusionCoordinates j (X t ω) c)
        (fun t => (lipschitzWith_diffusionCoordinate j c).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (lipschitzWith_diffusionCoordinate j c).continuous.comp hc) S ω)
    (hYI : ∀ c S, (fun ω => Y S ω c - Y 0 ω c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates ν (Y u.toNNReal ω) c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => diffusionCoordinates j (Y t ω) c)
        (fun t => (lipschitzWith_diffusionCoordinate j c).continuous.comp_stronglyMeasurable (hYa t))
        (hYc.mono fun _ hc => (lipschitzWith_diffusionCoordinate j c).continuous.comp hc) S ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨Q, hQa, hQc, hQ0, hQI, _⟩ :=
    MultiplicativeProcessConstruction.exists_joint_multiplicative_solution B hB ℱ hBa hind hcross hjoint ν
  have hprod (U : ℝ≥0 → Ω → n × n × Bool → ℝ)
      (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
      (hU0 : ∀ᵐ ω ∂P, matrixOfCoordinates (U 0 ω) = 1)
      (hUI : ∀ c S, (fun ω => U S ω c - U 0 ω c -
        ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates ν (U u.toNNReal ω) c) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
          (fun t ω => diffusionCoordinates j (U t ω) c)
          (fun t => (lipschitzWith_diffusionCoordinate j c).continuous.comp_stronglyMeasurable (hUa t))
          (hUc.mono fun _ hc => (lipschitzWith_diffusionCoordinate j c).continuous.comp hc) S ω) :
      ∀ᵐ ω ∂P, ∀ t, matrixOfCoordinates (U t ω) * matrixOfCoordinates (Q t ω false) = 1 := by
    let Z : ℝ≥0 → Ω → Bool → n × n × Bool → ℝ :=
      fun t ω b => if b then U t ω else Q t ω false
    have hZa : StronglyAdapted ℱ Z := by
      intro t
      let : MeasurableSpace Ω := ℱ t
      apply (Measurable.of_eval (fun b => ?_)).stronglyMeasurable
      cases b
      · exact ((continuous_apply false).comp_stronglyMeasurable (hQa t)).measurable
      · exact (hUa t).measurable
    have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
      filter_upwards [hUc, hQc] with ω hu hq
      apply continuous_pi
      intro b
      cases b
      · exact (continuous_apply false).comp hq
      · exact hu
    have hZ0 : ∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1 := by
      filter_upwards [hU0, hQ0] with ω hu hq
      intro b
      cases b
      · exact hq false
      · exact hu
    have hZI b c S : (fun ω => Z S ω b c - Z 0 ω b c -
        ∫ u in Ioc (0 : ℝ) (S : ℝ), jointDriftCoordinates ν (Z u.toNNReal ω) b c) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
          (fun t ω => jointDiffusionCoordinates j (Z t ω) b c)
          (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) S ω := by
      cases b
      · convert hQI false c S using 1 <;>
          simp only [Z, jointDriftCoordinates, jointDiffusionCoordinates, Bool.false_eq_true, ↓reduceIte]
      · convert hUI c S using 1 <;>
          simp only [Z, jointDriftCoordinates, jointDiffusionCoordinates, ↓reduceIte]
    exact JointMultiplicativeProduct.joint_solution_product_eq_one
      B hB ℱ hBa hind hcross hjoint ν Z hZa hZc hZ0 hZI
  filter_upwards [hprod X hXa hXc hX0 hXI, hprod Y hYa hYc hY0 hYI] with ω hx hy
  intro t
  have hm : matrixOfCoordinates (X t ω) = matrixOfCoordinates (Y t ω) :=
    Matrix.left_inv_eq_left_inv (hx t) (hy t)
  have hc := congrArg coordinatesOfMatrix hm
  simpa only [coordinatesOfMatrix_matrixOfCoordinates] using hc

/-- The same pathwise uniqueness, with all driver-filtration conditions
derived from the paper's independent Brownian coordinates. -/
theorem natural_multiplicative_pathwise_unique
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (mB : ∀ j t, Measurable (B j t))
    (hpath : iIndepFun (fun j ω t => B j t ω) P)
    (ν : ℝ) (X Y : ℝ≥0 → Ω → n × n × Bool → ℝ)
    (hXa : StronglyAdapted (naturalFiltration mB) X) (hYa : StronglyAdapted (naturalFiltration mB) Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX0 : ∀ᵐ ω ∂P, matrixOfCoordinates (X 0 ω) = 1)
    (hY0 : ∀ᵐ ω ∂P, matrixOfCoordinates (Y 0 ω) = 1)
    (hXI : ∀ c S, (fun ω => X S ω c - X 0 ω c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates ν (X u.toNNReal ω) c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) (naturalFiltration mB) (stronglyAdapted_coordinate mB j) (fun s t hst => coordinate_increment_indep_past (s := s) (t := t)
          (fun j => (hB j).toIsPreBrownianReal) mB hpath j hst)
        (fun t ω => diffusionCoordinates j (X t ω) c)
        (fun t => (lipschitzWith_diffusionCoordinate j c).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (lipschitzWith_diffusionCoordinate j c).continuous.comp hc) S ω)
    (hYI : ∀ c S, (fun ω => Y S ω c - Y 0 ω c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates ν (Y u.toNNReal ω) c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) (naturalFiltration mB) (stronglyAdapted_coordinate mB j) (fun s t hst => coordinate_increment_indep_past (s := s) (t := t)
          (fun j => (hB j).toIsPreBrownianReal) mB hpath j hst)
        (fun t ω => diffusionCoordinates j (Y t ω) c)
        (fun t => (lipschitzWith_diffusionCoordinate j c).continuous.comp_stronglyMeasurable (hYa t))
        (hYc.mono fun _ hc => (lipschitzWith_diffusionCoordinate j c).continuous.comp hc) S ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  exact multiplicative_pathwise_unique B hB (naturalFiltration mB)
    (stronglyAdapted_coordinate mB)
    (fun j s t hst => coordinate_increment_indep_past
      (fun j => (hB j).toIsPreBrownianReal) mB hpath j hst)
    (fun i j hij s t _ => distinct_increment_indepFun hpath i j hij s t)
    (fun i j _ s t hst => pair_increment_indep_past
      (fun j => (hB j).toIsPreBrownianReal) mB hpath i j hst)
    ν X Y hXa hYa hXc hYc hX0 hY0 hXI hYI

end MatrixBougerol.MultiplicativeUniqueness
