module

public import MatrixBougerol.Equation6InvariantIdentificationKernel
public import MatrixBougerol.Equation6TransitionKernel

/-! Actual source kernels and the common improper-integral limit identify
any invariant probability. Hua–Pickrell invariance is not asserted and
remains an explicit separate obligation for Theorem 1.1. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator BoundedContinuousFunction
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.Equation6L2Uniqueness MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.WNaturalVariationConstructionMatrices MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.GeneralInitialBougerolLawSource MatrixBougerol.Equation6TransitionKernel
open MatrixBougerol.Equation6InvariantIdentificationBasic MatrixBougerol.Equation6InvariantIdentificationKernel

namespace MatrixBougerol.Equation6InvariantIdentification

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} [NeZero N]

/-- Source-only construction of the actual kernels and improper-integral
limit. Every probability invariant for these integer-time kernels equals
the literal integral's limiting law; no invariant probability is assumed
in the construction or claimed to exist. -/
theorem exists_source_kernels_identifying_invariant_probabilities
    (B : (Bool × (Fin N × Fin N × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (hs : -(1/2 : ℝ) < s.re) :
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
    let mC := fun a t => mB (true,a) t
    let 𝒢 := naturalFiltration mC
    let hCa := stronglyAdapted_coordinate mC
    let hCi := hpath.precomp (show Function.Injective (fun a : Fin N × Fin N × Bool => (true,a)) from
      fun _ _ h => congrArg Prod.snd h)
    let hinc := fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hB (true,a)).toIsPreBrownianReal) mC hCi a huv
    ∃ X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ,
    ∃ hXa : ∀ H, StronglyAdapted 𝒢 (X H),
    ∃ hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω),
      (∀ H t ω, (X H t ω).IsHermitian) ∧
      (∀ H, X H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ)) ∧
      (∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
        matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X H t ω)) r i j u.toNNReal ω) =ᵐ[P]
        equation6ItoSum (fun a => hB (true,a)) 𝒢 hCa hinc (X H) (hXa H) (hXc H) r i j T) ∧
    ∃ κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N),
      (∀ T, IsMarkovKernel (κ T)) ∧
      (∀ T H, κ T H = P.map (fun ω => hermitianProjectionState (X H T ω))) ∧
      (∀ (H : HermitianMatrix N) (f : HermitianMatrix N →ᵇ ℝ),
        Tendsto (fun k : ℕ => ∫ y, f y ∂κ (k : ℝ≥0) H) atTop
          (nhds (∫ y, f y ∂P.map (fun ω => hermitianProjectionState (Z ω))))) ∧
      ∀ (π : Measure (HermitianMatrix N)) [IsProbabilityMeasure π],
        (∀ k : ℕ, (κ (k : ℝ≥0)).Invariant π) →
          π = P.map (fun ω => hermitianProjectionState (Z ω)) := by
  dsimp only
  obtain ⟨L,hLW,hLc,hL0,hLI,Z,hZ,hZH,hF,hAll⟩ :=
    exists_common_all_start_limit_law B hB mB hpath s hs
  let C := fun a => B (true,a)
  let hC := fun a => hB (true,a)
  let mC := fun a t => mB (true,a) t
  have hCi : iIndepFun (fun a ω t => C a t ω) P :=
    hpath.precomp (g := fun a : Fin N × Fin N × Bool => (true,a))
      (fun _ _ h => congrArg Prod.snd h)
  let 𝒢 := naturalFiltration mC
  let hCa := stronglyAdapted_coordinate mC
  let hinc := fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
    (fun a => (hC a).toIsPreBrownianReal) mC hCi a huv
  obtain ⟨X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hκlaw,_hκcont⟩ :=
    exists_equation6_transition_kernels C hC mC hCi s
  have hcross a b (hab : a ≠ b) u v (_huv : u ≤ v) :=
    distinct_increment_indepFun hCi a b hab u v
  have hjoint a b (_hab : a ≠ b) u v (huv : u ≤ v) :=
    pair_increment_indep_past (fun a => (hC a).toIsPreBrownianReal) mC hCi a b huv
  have hDist (H : HermitianMatrix N) :
      TendstoInDistribution (X H) atTop Z (fun _ => P) P :=
    hAll (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian C hC 𝒢 hCa hinc hCi hcross hjoint
      (X H) (hXa H) (hXc H) (Eventually.of_forall fun ω t => hXH H t ω) (hX0 H) (hXI H)
  let Y := fun (H : HermitianMatrix N) t ω => hermitianProjectionState (X H t ω)
  have hYeq H t : (fun ω => (Y H t ω : Matrix (Fin N) (Fin N) ℂ)) =ᵐ[P] X H t :=
    Eventually.of_forall fun ω => Equation6CoordinateLipschitz.hermitianProjection_eq _ (hXH H t ω)
  have hYdist H : TendstoInDistribution (fun t ω => (Y H t ω : Matrix (Fin N) (Fin N) ℂ))
      atTop Z (fun _ => P) P :=
    (hDist H).congr (fun t => (hYeq H t).symm) (Eventually.of_forall fun _ => rfl)
  have hmapZ : (fun ω => hermitianProjectionState (Z ω)) =
      fun ω => (⟨Z ω, (hZH ω).isSelfAdjoint⟩ : HermitianMatrix N) := by
    funext ω
    apply Subtype.ext
    exact Equation6CoordinateLipschitz.hermitianProjection_eq _ (hZH ω)
  refine ⟨L,hLW,hLc,hL0,hLI,Z,hZ,hZH,hF,X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hκlaw,?_,?_⟩
  · intro H f
    have ht := integral_tendsto_of_hermitian_matrix_law (Y H) Z hZH hZ atTop (hYdist H) f
    have hn := ht.comp (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ≥0)) atTop atTop)
    simpa only [Function.comp_def, hκlaw, hmapZ, Y] using hn
  · intro π hπ hinv
    have hi := invariant_eq_of_actual_kernel_matrix_limit κ hκ Y Z hZH hZ hκlaw hYdist π hinv
    simpa only [hmapZ] using hi

end MatrixBougerol.Equation6InvariantIdentification
