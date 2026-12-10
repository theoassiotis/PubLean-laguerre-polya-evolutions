module

public import MatrixBougerol.HuaPickrellKernelInvariance
public import MatrixBougerol.Equation6InvariantIdentification

/-! Theorem 1.1 of arXiv:1707.09915v2. The actual improper matrix forcing
integral converges almost surely and has the independently normalized
Hua–Pickrell density against the paper's entry-Lebesgue measure. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.WNaturalVariationConstructionMatrices MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6TransitionKernel MatrixBougerol.Equation6InvariantIdentification
open MatrixBougerol.HuaPickrellKernelInvariance MatrixBougerol.HuaPickrellMatrix
namespace MatrixBougerol.Theorem11

/-- The actual infinite Bougerol integral has the Hua–Pickrell law, with
exact complex parameter range Re(s)>−1/2 and the entry-density of equation(4).
The source process solves the native equation for M^(-ν), starts at I, and
is adapted to its own W-natural filtration. No stationary moments are inputs. -/
theorem matrix_bougerol_infinite_time_law
    {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (Fin N × Fin N × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (hs : (-1/2 : ℝ) < s.re) :
    let ν := s.re+(Fintype.card (Fin N) : ℝ)/2
    let μ := Real.sqrt 2*s.im
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := driver_increment_indep_past B hB mB hpath
    ∃ L : ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ,
    ∃ hLW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) L,
    ∃ hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω),
    let hLa := stronglyAdapted_transfer (fun a t => mB (true,a) t) ℱ (W_adapted mB) L hLW
    (L 0 =ᵐ[P] fun _ => 1) ∧
    (∀ r i j T, (fun ω => matrixEntryCoordinate L r i j T ω -
      matrixEntryCoordinate L r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • L t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a))
        (naturalFiltration (fun a t => mB (true,a) t))
        (stronglyAdapted_coordinate (fun a t => mB (true,a) t))
        (native_increment_indep (fun a => B (true,a)) (fun a => hB (true,a))
          (fun a t => mB (true,a) t) (hpath.precomp
            (show Function.Injective (fun a : Fin N × Fin N × Bool => (true,a)) from
              fun _ _ h => congrArg Prod.snd h)))
        forwardDiffusion continuous_forwardDiffusion L hLW hLc r i j T) ∧
    ∃ Z : Ω → Matrix (Fin N) (Fin N) ℂ, Measurable Z ∧ (∀ ω, (Z ω).IsHermitian) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => sourceForcingIntegral (fun a => hB (false,a)) ℱ
        (fun a => hBa (false,a)) (fun a => hind (false,a)) L μ hLa hLc t ω) atTop (nhds (Z ω))) ∧
      P.map (fun ω => hermitianProjectionState (Z ω)) = matrixMeasure s N hs ∧
      P.map (fun ω => hermitianProjectionState (Z ω)) =
        (hermitianEntryMeasure N).withDensity
          (fun H => ENNReal.ofReal
            ((∏ i : Fin N, scalarWeight s N (H.isHermitian.eigenvalues i)) / matrixNormalizer s N)) := by
  dsimp only
  obtain ⟨L,hLW,hLc,hL0,hLI,Z,hZ,hZH,hF,X,hXa,hXc,hXH,hX0,hXI,
      κ,hκ,hκlaw,_hLimit,hIdentify⟩ :=
    exists_source_kernels_identifying_invariant_probabilities B hB mB hpath s (by linarith only [hs])
  let C := fun a => B (true,a)
  let hC := fun a => hB (true,a)
  let mC := fun a t => mB (true,a) t
  have hCi : iIndepFun (fun a ω t => C a t ω) P :=
    hpath.precomp (g := fun a : Fin N × Fin N × Bool => (true,a))
      (fun _ _ h => congrArg Prod.snd h)
  have hInv := actual_equation6_kernels_invariant B hB mB hpath
    C hC mC hCi s X hXa hXc hXH hX0 hXI κ hκ hκlaw hs
  have hLaw := hIdentify (matrixMeasure s N hs) (fun k => hInv (k : ℝ≥0))
  exact ⟨L,hLW,hLc,hL0,hLI,Z,hZ,hZH,hF,hLaw.symm,
    hLaw.symm.trans (matrixMeasure_eq_entryDensity s N hs)⟩

end MatrixBougerol.Theorem11
