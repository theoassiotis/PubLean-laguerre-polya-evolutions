module

public import MatrixBougerol.GeneralInitialBougerolLaw

/-! Fixed-time affine laws for every actual equation-(6) solution. One
prescribed native negative-drift source process works for all deterministic
Hermitian initial states. No convergence or stationary law is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.VariationProcess
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.VariationSDEConstruction MatrixBougerol.VariationIto
open MatrixBougerol.GammaProcess MatrixBougerol.GammaBrownian
open MatrixBougerol.MatrixRotationSubstitution MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.GeneralInitialBougerolLaw MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.WNaturalVariationConstructionMatrices
open MatrixBougerol.MatrixForcingLawTransport MatrixBougerol.MatrixForcingLawTransportIndependent
open MatrixBougerol.HermitianForcingIntegral

namespace MatrixBougerol.GeneralInitialBougerolLawFixed

variable {Ω Ω' n : Type*} [Fintype n] [DecidableEq n]
  {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Every actual equation-(6) solution has the fixed-time affine law of ONE
prescribed native negative-drift multiplicative process. No decay, limiting
law, real-part restriction or state moments are input. This is a terminal-law
statement; the affine process is not asserted to solve equation (6). -/
theorem any_equation6_solution_identDistrib_fixed_affine
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (L : ℝ≥0 → Ω → Matrix n n ℂ)
    (hLW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) L)
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hL0 : L 0 =ᵐ[P] fun _ => 1)
    (hLI : ∀ r i j T, (fun ω => matrixEntryCoordinate L r i j T ω -
      matrixEntryCoordinate L r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => (-(s.re+(Fintype.card n : ℝ)/2)) • L t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a))
        (naturalFiltration (fun a t => mB (true,a) t))
        (stronglyAdapted_coordinate (fun a t => mB (true,a) t))
        (native_increment_indep (fun a => B (true,a)) (fun a => hB (true,a))
          (fun a t => mB (true,a) t) (hpath.precomp
            (show Function.Injective (fun a : n × n × Bool => (true,a)) from
              fun _ _ h => congrArg Prod.snd h)))
        forwardDiffusion continuous_forwardDiffusion L hLW hLc r i j T)
    (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian)
    (C : (n × n × Bool) → ℝ≥0 → Ω' → ℝ)
    (hC : ∀ u, IsBrownianReal (C u) Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : ∀ u, StronglyAdapted 𝒢 (C u))
    (hinc : ∀ u v w, v ≤ w → Indep
      (MeasurableSpace.comap (fun ω => C u w ω-C u v ω) inferInstance) (𝒢 v) Q)
    (hCi : iIndepFun (fun u ω t => C u t ω) Q)
    (hcrossC : ∀ u v, u ≠ v → ∀ a b, a ≤ b →
      IndepFun (fun ω => C u b ω-C u a ω) (fun ω => C v b ω-C v a ω) Q)
    (hjointC : ∀ u v, u ≠ v → ∀ a b, a ≤ b → Indep (MeasurableSpace.comap
      (fun ω => (C u b ω-C u a ω, C v b ω-C v a ω)) inferInstance) (𝒢 a) Q)
    (Y : ℝ≥0 → Ω' → Matrix n n ℂ) (hYa : StronglyAdapted 𝒢 Y)
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (hYH : ∀ᵐ ω ∂Q, ∀ t, (Y t ω).IsHermitian) (hY0 : Y 0 =ᵐ[Q] fun _ => X₀)
    (hYI : ∀ r i j T, (fun ω => matrixEntryCoordinate Y r i j T ω -
      matrixEntryCoordinate Y r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =ᵐ[Q]
      equation6ItoSum hC 𝒢 hCa hinc Y hYa hYc r i j T) :
    ∀ T, IdentDistrib (Y T)
      (fun ω => L T ω * X₀ * (L T ω)ᴴ + sourceForcingIntegral
        (fun a => hB (false,a)) (naturalFiltration mB)
        (fun a => stronglyAdapted_coordinate mB (false,a))
        (fun a => driver_increment_indep_past B hB mB hpath (false,a))
        L (Real.sqrt 2*s.im)
        (stronglyAdapted_transfer (fun a t => mB (true,a) t) (naturalFiltration mB)
          (W_adapted mB) L hLW) hLc T ω) Q P := by
  let ν := s.re+(Fintype.card n : ℝ)/2
  let μ := Real.sqrt 2*s.im
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  let hLa := stronglyAdapted_transfer (fun a t => mB (true,a) t) ℱ (W_adapted mB) L hLW
  have hSource :=
    exists_general_initial_bougerol_identity (Q := Q) B hB mB hpath s X₀ hX₀
  obtain ⟨M,K,hMW,hKW,hMa,hKa,hMc,hKc,hXa,hXc,
      Lx,hLxW,hLxa,hLxc,hΓ,hΓi,hSpecs⟩ := hSource
  obtain ⟨hLx0,hLxI,hFixed,hUniversal⟩ := hSpecs.2.2.2.2.2.2.2.2.2.2
  let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀ K
  have hPair := tagged_natural_multiplicative_pair_identDistrib B hB mB hpath
    B hB mB hpath (-ν) Lx L hLxW hLW hLxc hLc hLx0 hL0 hLxI hLI
  have hJoint := sourceForcingIntegral_joint_identDistrib
    (fun a => hB (false,a)) ℱ (fun a => hBa (false,a)) (fun a => hind (false,a))
    (fun a => hB (false,a)) ℱ (fun a => hBa (false,a)) (fun a => hind (false,a))
    Lx L hLxa hLa hLxc hLc μ hPair
  have hYX := (hUniversal C hC 𝒢 hCa hinc hCi hcrossC hjointC Y hYa hYc hYH hY0 hYI).2
  let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) L μ hLa hLc
  let R := fun t ω => L t ω * X₀ * (L t ω)ᴴ + F t ω
  have hLaw (T : ℝ≥0) : IdentDistrib (Y T) (R T) Q P := by
    have ht := hJoint.comp (show Measurable (fun p :
      (ℝ≥0 → Matrix n n ℂ) × (ℝ≥0 → Matrix n n ℂ) =>
        p.2 T * X₀ * (p.2 T)ᴴ + p.1 T) from by fun_prop)
    exact (hYX T).symm.trans ((hFixed T).trans ht)
  exact hLaw

end MatrixBougerol.GeneralInitialBougerolLawFixed
