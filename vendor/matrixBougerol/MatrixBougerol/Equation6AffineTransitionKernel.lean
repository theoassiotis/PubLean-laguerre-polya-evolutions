module

public import MatrixBougerol.GeneralInitialBougerolLawFixed
public import MatrixBougerol.Equation6TransitionKernel

/-! One common random affine representation of all actual equation-(6)
fixed-time kernels. The affine paths themselves are not asserted to solve
that SDE. No state moments or real-part restriction are inputs. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open CauchyMoments LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.WNaturalVariationConstructionMatrices
open MatrixBougerol.Equation6L2Uniqueness MatrixBougerol.Equation6TransitionKernel
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.GeneralInitialBougerolLawFixed
namespace MatrixBougerol.Equation6AffineTransitionKernel

/-- The actual kernels admit one common fixed-time affine source law.
The source multiplicative process and its actual inverse are retained. -/
theorem exists_equation6_affine_transition_kernels
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (Fin N × Fin N × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (s : ℂ) :
    let W := fun a => B (true,a)
    let hW := fun a => hB (true,a)
    let mW := fun a t => mB (true,a) t
    let hpathW := hpath.precomp (g := fun a : Fin N × Fin N × Bool => (true,a))
      (fun _ _ h => congrArg Prod.snd h)
    let _C := fun a => B (false,a)
    let hC := fun a => hB (false,a)
    let mC := fun a t => mB (false,a) t
    let ℱ := naturalFiltration mC
    let hBa := stronglyAdapted_coordinate mC
    let hind := fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hC a).toIsPreBrownianReal) mC
      (hpath.precomp (g := fun a : Fin N × Fin N × Bool => (false,a))
        (fun _ _ h => congrArg Prod.snd h)) a huv
    ∃ L J : ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ,
    ∃ hLW : StronglyAdapted (naturalFiltration mW) L,
    ∃ hJW : StronglyAdapted (naturalFiltration mW) J,
    ∃ hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω),
    ∃ hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω),
      (∀ᵐ ω ∂P, L 0 ω = 1 ∧ J 0 ω = 1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (L t ω) ∧ L t ω * J t ω = 1 ∧ J t ω * L t ω = 1 ∧
        J t ω = (L t ω)⁻¹ ∧ (J t ω)ᴴ = ((L t ω)ᴴ)⁻¹) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate L r i j T ω - matrixEntryCoordinate L r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-(s.re+(N:ℝ)/2)) • L t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW (naturalFiltration mW)
          (stronglyAdapted_coordinate mW) (native_increment_indep W hW mW hpathW)
          forwardDiffusion continuous_forwardDiffusion L hLW hLc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate J r i j T ω - matrixEntryCoordinate J r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-(-(s.re+(N:ℝ)/2))) • J t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW (naturalFiltration mW)
          (stronglyAdapted_coordinate mW) (native_increment_indep W hW mW hpathW)
          inverseDiffusion continuous_inverseDiffusion J hJW hJc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate (fun t ω => (J t ω)ᴴ) r i j T ω -
        matrixEntryCoordinate (fun t ω => (J t ω)ᴴ) r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-(-(s.re+(N:ℝ)/2))) • (J t ω)ᴴ) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW (naturalFiltration mW)
          (stronglyAdapted_coordinate mW) (native_increment_indep W hW mW hpathW)
          adjointInverseDiffusion continuous_adjointInverseDiffusion (fun t ω => (J t ω)ᴴ)
          (fun t => continuous_adjoint.comp_stronglyMeasurable (hJW t))
          (hJc.mono fun _ hc => continuous_adjoint.comp hc) r i j T) ∧
    ∃ X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ,
    ∃ hXa : ∀ H, StronglyAdapted ℱ (X H),
    ∃ hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω),
      (∀ H t ω, (X H t ω).IsHermitian) ∧
      (∀ H, X H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ)) ∧
      (∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
        matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X H t ω)) r i j u.toNNReal ω) =ᵐ[P]
        equation6ItoSum hC ℱ hBa hind (X H) (hXa H) (hXc H) r i j T) ∧
      ∃ κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N),
        (∀ T, IsMarkovKernel (κ T)) ∧
        (∀ T H, κ T H = P.map (fun ω => hermitianProjectionState (X H T ω))) ∧
        (∀ T, Continuous (fun H => hermitianLawAt (P := P) (X H) T)) ∧
        ∀ t H, κ t H = P.map (fun ω => hermitianProjectionState
          (L t ω*(H : Matrix (Fin N) (Fin N) ℂ)*(L t ω)ᴴ +
            sourceForcingIntegral (fun a => hB (false,a)) (naturalFiltration mB)
              (fun a => stronglyAdapted_coordinate mB (false,a))
              (fun a => driver_increment_indep_past B hB mB hpath (false,a))
              L (Real.sqrt 2*s.im)
              (stronglyAdapted_transfer mW (naturalFiltration mB) (W_adapted mB) L hLW)
              hLc t ω)) := by
  dsimp only
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hpathW := hpath.precomp (g := fun a : Fin N × Fin N × Bool => (true,a))
    (fun _ _ h => congrArg Prod.snd h)
  let C := fun a => B (false,a)
  let hC := fun a => hB (false,a)
  let mC := fun a t => mB (false,a) t
  have hpathC := hpath.precomp (g := fun a : Fin N × Fin N × Bool => (false,a))
    (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨L,J,hLW,hJW,hLc,hJc,hinit,hinv,hLI,hJI,hJadjI⟩ :=
    exists_W_natural_source_matrices W hW mW hpathW (-(s.re+(N:ℝ)/2))
  obtain ⟨X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hκmap,hcont⟩ :=
    exists_equation6_transition_kernels C hC mC hpathC s
  refine ⟨L,J,hLW,hJW,hLc,hJc,hinit,hinv,hLI,hJI,hJadjI,
    X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hκmap,hcont,?_⟩
  intro t H
  have hc a b (hab : a ≠ b) u v (_ : u ≤ v) :=
    distinct_increment_indepFun hpathC a b hab u v
  have hj a b (_ : a ≠ b) u v (huv : u ≤ v) :=
    pair_increment_indep_past (fun a => (hC a).toIsPreBrownianReal) mC hpathC a b huv
  have hLaw := any_equation6_solution_identDistrib_fixed_affine B hB mB hpath s
    L hLW hLc (hinit.mono fun _ h => h.1) (by simpa only [Fintype.card_fin] using hLI)
    (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian
    C hC (naturalFiltration mC) (stronglyAdapted_coordinate mC)
    (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hC a).toIsPreBrownianReal) mC hpathC a huv)
    hpathC hc hj (X H) (hXa H) (hXc H)
    (Eventually.of_forall fun ω u => hXH H u ω) (hX0 H) (hXI H) t
  rw [hκmap]
  exact (hLaw.comp (continuous_hermitianProjectionState N).measurable).map_eq

end MatrixBougerol.Equation6AffineTransitionKernel
