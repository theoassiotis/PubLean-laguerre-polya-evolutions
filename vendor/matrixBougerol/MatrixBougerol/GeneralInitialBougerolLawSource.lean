module

public import MatrixBougerol.GeneralInitialBougerolLawLimit
public import MatrixBougerol.MatrixForcingInfiniteLimit
public import MatrixBougerol.MultiplicativeRowEnergySource

/-! Closed source all-start convergence in distribution. The actual improper
forcing integral is constructed once, and the same limit law is shared by
every continuous adapted Hermitian solution from a deterministic start.
No stationarity or Hua–Pickrell identification is asserted. -/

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
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.GeneralInitialBougerolLawDecay

open MatrixBougerol.GeneralInitialBougerolLawLimit MatrixBougerol.MultiplicativeRowEnergy

namespace MatrixBougerol.GeneralInitialBougerolLawSource

variable {Ω n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- One actual source integral limit determines the limiting law for every
fixed deterministic Hermitian initial matrix and every genuine source solution. -/
theorem exists_common_all_start_limit_law
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (hs : -(1/2 : ℝ) < s.re) :
    let ν := s.re+(Fintype.card n : ℝ)/2
    let μ := Real.sqrt 2*s.im
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := driver_increment_indep_past B hB mB hpath
    ∃ L : ℝ≥0 → Ω → Matrix n n ℂ,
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
            (show Function.Injective (fun a : n × n × Bool => (true,a)) from
              fun _ _ h => congrArg Prod.snd h)))
        forwardDiffusion continuous_forwardDiffusion L hLW hLc r i j T) ∧
    ∃ Z : Ω → Matrix n n ℂ, Measurable Z ∧ (∀ ω, (Z ω).IsHermitian) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => sourceForcingIntegral (fun a => hB (false,a)) ℱ
        (fun a => hBa (false,a)) (fun a => hind (false,a)) L μ hLa hLc t ω) atTop (nhds (Z ω))) ∧
    ∀ {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (X₀ : Matrix n n ℂ) (_hX₀ : X₀.IsHermitian)
    (C : (n × n × Bool) → ℝ≥0 → Ω' → ℝ)
    (hC : ∀ u, IsBrownianReal (C u) Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : ∀ u, StronglyAdapted 𝒢 (C u))
    (hinc : ∀ u v w, v ≤ w → Indep
      (MeasurableSpace.comap (fun ω => C u w ω-C u v ω) inferInstance) (𝒢 v) Q)
    (_hCi : iIndepFun (fun u ω t => C u t ω) Q)
    (_hcrossC : ∀ u v, u ≠ v → ∀ a b, a ≤ b →
      IndepFun (fun ω => C u b ω-C u a ω) (fun ω => C v b ω-C v a ω) Q)
    (_hjointC : ∀ u v, u ≠ v → ∀ a b, a ≤ b → Indep (MeasurableSpace.comap
      (fun ω => (C u b ω-C u a ω, C v b ω-C v a ω)) inferInstance) (𝒢 a) Q)
    (Y : ℝ≥0 → Ω' → Matrix n n ℂ) (hYa : StronglyAdapted 𝒢 Y)
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (_hYH : ∀ᵐ ω ∂Q, ∀ t, (Y t ω).IsHermitian) (_hY0 : Y 0 =ᵐ[Q] fun _ => X₀)
    (_hYI : ∀ r i j T, (fun ω => matrixEntryCoordinate Y r i j T ω -
      matrixEntryCoordinate Y r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =ᵐ[Q]
      equation6ItoSum hC 𝒢 hCa hinc Y hYa hYc r i j T),
      TendstoInDistribution Y atTop Z (fun _ => Q) P := by
  dsimp only
  let ν := s.re+(Fintype.card n : ℝ)/2
  let μ := Real.sqrt 2*s.im
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hpathW : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (g := fun a : n × n × Bool => (true,a))
      (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨L,_K,hLW,_hKW,hLc,_hKc,hinit,_hinv,hLI,_hKI,_hKadjI⟩ :=
    exists_W_natural_source_matrices W hW mW hpathW (-ν)
  have hL0 : L 0 =ᵐ[P] fun _ => 1 := hinit.mono fun _ h => h.1
  have hν : ((Fintype.card n : ℝ)-1)/2 < ν := by dsimp [ν]; linarith
  obtain ⟨Z,hZ,hZH,hF⟩ := MatrixForcingInfiniteLimit.native_source_forcing_integral_converges
    B hB mB hpath ν μ L hLW hLc hL0 hLI hν
  let a := (2*ν-(Fintype.card n : ℝ)+1)/4
  have ha : 0 < a := by dsimp [a]; linarith
  have hLenv := natural_multiplicative_global_exponential_envelope
    W hW mW hpathW ν L hLW hLc hL0 hLI hν
  refine ⟨L,hLW,hLc,hL0,hLI,Z,hZ,hZH,hF,?_⟩
  intro Ω' mΩ' Q hQ X₀ hX₀ C hC 𝒢 hCa hinc hCi hcrossC hjointC Y hYa hYc hYH hY0 hYI
  exact any_equation6_solution_tendsto_fixed_forcing_limit B hB mB hpath s
    L hLW hLc hL0 hLI a ha hLenv Z hZ hF X₀ hX₀
    C hC 𝒢 hCa hinc hCi hcrossC hjointC Y hYa hYc hYH hY0 hYI

end MatrixBougerol.GeneralInitialBougerolLawSource
