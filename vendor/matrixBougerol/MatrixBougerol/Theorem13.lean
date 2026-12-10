module

public import MatrixBougerol.FiniteTimeBougerolConstruction
public import MatrixBougerol.Equation6LocalUniqueness

/-! Theorem 1.3 of arXiv:1707.09915v2. The actual zero-initial equation-(6)
solution is constructed and is unique in its continuous Hermitian canonical
class. One fixed negative-drift multiplicative process gives all fixed-time
forcing-integral laws. No moments or real-part bounds are input hypotheses. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.WNaturalVariationConstructionMatrices
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.Equation6L2Construction
open MatrixBougerol.Equation6L2Uniqueness MatrixBougerol.Equation6LocalUniqueness
open MatrixBougerol.FiniteTimeBougerolConstruction

namespace MatrixBougerol.Theorem13

/-- The matrix Bougerol identity: construct the unique zero-initial solution
of equation (6), and identify its law at every fixed time with the literal
independent-B forcing integral of one fixed M^(-ν). -/
theorem matrix_bougerol_identity
    {Ω Ω' n : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (s : ℂ)
    (C : (n × n × Bool) → ℝ≥0 → Ω' → ℝ)
    (hC : ∀ a, IsBrownianReal (C a) Q) (mC : ∀ a t, Measurable (C a t))
    (hCi : iIndepFun (fun a ω t => C a t ω) Q) :
    let ν := s.re + (Fintype.card n : ℝ) / 2
    let μ := Real.sqrt 2 * s.im
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := driver_increment_indep_past B hB mB hpath
    let 𝒢 := naturalFiltration mC
    let hCa := stronglyAdapted_coordinate mC
    let hinc := native_increment_indep C hC mC hCi
    ∃ L : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hLW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) L,
    ∃ hLa : StronglyAdapted ℱ L,
    ∃ hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω),
    ∃ Y : ℝ≥0 → Ω' → Matrix n n ℂ,
    ∃ hYa : StronglyAdapted 𝒢 Y,
    ∃ hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω),
    ∃ hσa : ∀ a r i j, StronglyAdapted 𝒢
      (matrixEntryCoordinate (fun t ω => paperDiffusion a (Y t ω)) r i j),
    ∃ hσc : ∀ a r i j, ∀ᵐ ω ∂Q, Continuous (fun t =>
      matrixEntryCoordinate (fun t ω => paperDiffusion a (Y t ω)) r i j t ω),
      (L 0 =ᵐ[P] fun _ => 1) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate L r i j T ω -
        matrixEntryCoordinate L r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => (-ν) • L t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a))
          (naturalFiltration (fun a t => mB (true,a) t))
          (stronglyAdapted_coordinate (fun a t => mB (true,a) t))
          (native_increment_indep (fun a => B (true,a)) (fun a => hB (true,a))
            (fun a t => mB (true,a) t) (hpath.precomp
              (show Function.Injective (fun a : n × n × Bool => (true,a)) from
                fun _ _ h => congrArg Prod.snd h)))
          forwardDiffusion continuous_forwardDiffusion L hLW hLc r i j T) ∧
      (∀ t ω, (Y t ω).IsHermitian) ∧ (Y 0 =ᵐ[Q] fun _ => 0) ∧
      (∀ᵐ ω ∂Q, ∀ T r i j,
        matrixEntryCoordinate Y r i j T ω - matrixEntryCoordinate Y r i j 0 ω -
        (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
          (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =
        ∑ a, continuousLocalIto (hC a) 𝒢 (hCa a) (hinc a)
          (matrixEntryCoordinate (fun t ω => paperDiffusion a (Y t ω)) r i j)
          (hσa a r i j) (hσc a r i j) T ω) ∧
      (∀ᵐ ω ∂Q, ∀ T r i j,
        matrixEntryCoordinate Y r i j T ω - matrixEntryCoordinate Y r i j 0 ω -
        (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
          (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =
        equation6ItoSum hC 𝒢 hCa hinc Y hYa hYc r i j T ω) ∧
      (∀ T, IdentDistrib (Y T)
        (sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
          (fun a => hind (false,a)) L μ hLa hLc T) Q P) ∧
      (∀ (Z : ℝ≥0 → Ω' → Matrix n n ℂ) (hZa : StronglyAdapted 𝒢 Z)
        (hZc : ∀ᵐ ω ∂Q, Continuous (fun t => Z t ω))
        (_hZH : ∀ᵐ ω ∂Q, ∀ t, (Z t ω).IsHermitian) (_hZ0 : Z 0 =ᵐ[Q] fun _ => 0)
        (_hZI : ∀ r i j T, (fun ω => matrixEntryCoordinate Z r i j T ω -
          matrixEntryCoordinate Z r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
            matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (Z t ω)) r i j u.toNNReal ω) =ᵐ[Q]
          equation6ItoSum hC 𝒢 hCa hinc Z hZa hZc r i j T),
        ∀ᵐ ω ∂Q, ∀ t, Z t ω=Y t ω) := by
  dsimp only
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  let 𝒢 := naturalFiltration mC
  let hCa := stronglyAdapted_coordinate mC
  let hinc := native_increment_indep C hC mC hCi
  have hSource :=
    exists_finite_time_bougerol_identity (Q := Q) B hB mB hpath s
  obtain ⟨_M, _K, _hMW, _hKW, _hMa, _hKa, _hMc, _hKc, _hXa, _hXc,
      L, hLW, hLa, hLc, _hΓ, _hΓi, hSpecs⟩ := hSource
  obtain ⟨hL0, hLI, hFixed, hUniversal⟩ := hSpecs.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Y, hYa, hYc, hσa, hσc, hYH, hY0, _hY2, _hYcap, hYP⟩ :=
    exists_equation6_l2_solution_natural C hC mC hCi s 0 Matrix.isHermitian_zero
  have hYHae : ∀ᵐ ω ∂Q, ∀ t, (Y t ω).IsHermitian :=
    Eventually.of_forall fun ω t => hYH t ω
  have hSum := paper_equation6ItoSum_eq hC 𝒢 hCa hinc Y hYa hYc hYHae hσa hσc
  have hYE : ∀ᵐ ω ∂Q, ∀ T r i j,
      matrixEntryCoordinate Y r i j T ω - matrixEntryCoordinate Y r i j 0 ω -
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
        (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =
      equation6ItoSum hC 𝒢 hCa hinc Y hYa hYc r i j T ω := by
    filter_upwards [hYP, hSum] with ω hp hs
    exact fun T r i j => (hp T r i j).trans (hs T r i j)
  have hYI r i j T := hYE.mono fun _ h => h T r i j
  have hc a b (hab : a ≠ b) v w (_ : v ≤ w) := distinct_increment_indepFun hCi a b hab v w
  have hj a b (_ : a ≠ b) v w (hvw : v ≤ w) := pair_increment_indep_past
    (fun a => (hC a).toIsPreBrownianReal) mC hCi a b hvw
  have hLaw := hUniversal C hC 𝒢 hCa hinc hCi hc hj Y hYa hYc hYHae hY0 hYI
  refine ⟨L, hLW, hLa, hLc, Y, hYa, hYc, hσa, hσc, hL0, hLI,
    hYH, hY0, hYP, hYE, ?_, ?_⟩
  · exact fun T => (hLaw.2 T).symm.trans (hFixed T)
  · intro Z hZa hZc hZH hZ0 hZI
    exact natural_equation6_pathwise_unique C hC mC hCi s 0 Z Y hZa hYa hZc hYc
      hZH hYHae hZ0 hY0 hZI hYI

end MatrixBougerol.Theorem13
