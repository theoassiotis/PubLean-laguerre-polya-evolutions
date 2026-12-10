module

public import MatrixBougerol.SourceEquation6VariationLaw
public import MatrixBougerol.SourceForcingReversalTransfer
public import MatrixBougerol.MultiplicativeReversalLaw
public import MatrixBougerol.SignedReverseBrownianModel
public import MatrixBougerol.MatrixForcingLawTransportIndependent

/-! The fixed-time Bougerol law with an arbitrary deterministic Hermitian
initial matrix. One negative-drift multiplicative process works for every
separate terminal law. Its decaying initial conjugation is retained jointly
with the forcing integral; no whole-process law identity is asserted. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.VariationProcess
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.VariationSDEConstruction MatrixBougerol.VariationIto
open MatrixBougerol.GammaProcess MatrixBougerol.GammaBrownian
open MatrixBougerol.MatrixRotationSubstitution MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.SourceEquation6VariationLaw MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.WNaturalVariationConstructionMatrices MatrixBougerol.MultiplicativeReversalLaw
open MatrixBougerol.SignedReverseBrownianModel MatrixBougerol.ReverseBrownianFiltration
open MatrixBougerol.SourceForcingReversalTransfer MatrixBougerol.MultiplicativeDriverIndependence
open MatrixBougerol.MatrixForcingLawTransport MatrixBougerol.MatrixForcingLawTransportIndependent
open MatrixBougerol.HermitianForcingIntegral

namespace MatrixBougerol.GeneralInitialBougerolLaw

variable {Ω Ω' n : Type*} [Fintype n] [DecidableEq n]
  {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem exists_general_initial_bougerol_identity
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian) :
    let ν := s.re + (Fintype.card n : ℝ) / 2
    let μ := Real.sqrt 2 * s.im
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := driver_increment_indep_past B hB mB hpath
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ _hMW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) M,
    ∃ _hKW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) K,
    ∃ hMa : StronglyAdapted ℱ M,
    ∃ hKa : StronglyAdapted ℱ K,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
    let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) M μ hMa hMc X₀ K
    ∃ hXa : StronglyAdapted ℱ X,
    ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
    ∃ L : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hLW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) L,
    ∃ hLa : StronglyAdapted ℱ L,
    ∃ hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω),
    ∃ hΓ : ∀ u, IsBrownianReal (gammaCoordinate hB ℱ hBa hind X hXa hXc u) P,
    ∃ hΓi : ∀ u s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω =>
      gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω -
      gammaCoordinate hB ℱ hBa hind X hXa hXc u s ω) inferInstance) (ℱ s) P,
      IsGaussianProcess (fun p : Σ _ : n × n × Bool, ℝ≥0 => fun ω =>
        gammaCoordinate hB ℱ hBa hind X hXa hXc p.1 p.2 ω) P ∧
      iIndepFun (fun u ω t => gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω) P ∧
      (∀ v w, v ≤ w → Indep (MeasurableSpace.comap (fun ω u =>
        gammaCoordinate hB ℱ hBa hind X hXa hXc u w ω -
        gammaCoordinate hB ℱ hBa hind X hXa hXc u v ω) inferInstance) (ℱ v) P) ∧
      (∀ᵐ ω ∂P, M 0 ω = 1 ∧ K 0 ω = 1 ∧ X 0 ω = X₀ ∧
        gammaProcess hB ℱ hBa hind X hXa hXc 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t,
        (IsUnit (M t ω) ∧ M t ω * K t ω = 1 ∧ K t ω * M t ω = 1 ∧
          K t ω = (M t ω)⁻¹ ∧ (K t ω)ᴴ = ((M t ω)ᴴ)⁻¹) ∧
        (X t ω).IsHermitian ∧
        X t ω = (M t ω)⁻¹ * interiorProcess (fun a => hB (false,a)) ℱ
          (fun a => hBa (false,a)) (fun a => hind (false,a)) M μ hMa hMc X₀ t ω * ((M t ω)⁻¹)ᴴ) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) ℱ
          (fun a => hBa (true,a)) (fun a => hind (true,a))
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate K r i j T ω - matrixEntryCoordinate K r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
          (W_adapted mB) (W_increment_indep_past hB mB hpath)
          inverseDiffusion continuous_inverseDiffusion K hKa hKc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j T ω -
        matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • (K t ω)ᴴ) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
          (W_adapted mB) (W_increment_indep_past hB mB hpath)
          adjointInverseDiffusion continuous_adjointInverseDiffusion (fun t ω => (K t ω)ᴴ)
          (fun t => continuous_adjoint.comp_stronglyMeasurable (hKa t))
          (hKc.mono fun _ hc => continuous_adjoint.comp hc) r i j T) ∧
      (∀ᵐ ω ∂P, ∀ T r i j,
        matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω =
        (∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => sourceDrift ν μ (X t ω)) r i j u.toNNReal ω) +
        ∑ u, continuousLocalIto (hΓ u) ℱ
          (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1 (hΓi u)
          (matrixEntryCoordinate (fun t ω => equation6Coefficient (X t ω) u) r i j)
          (equation6_coordinate_adapted ℱ X hXa u r i j)
          (equation6_coordinate_continuous X hXc u r i j) T ω) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
        matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =ᵐ[P]
        equation6ItoSum hΓ ℱ
          (fun u => (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1) hΓi X hXa hXc r i j T) ∧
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
      (∀ T, IdentDistrib (X T)
        (fun ω => L T ω * X₀ * (L T ω)ᴴ + sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
          (fun a => hind (false,a)) L μ hLa hLc T ω) P P) ∧
      ∀ (C : (n × n × Bool) → ℝ≥0 → Ω' → ℝ)
        (hC : ∀ u, IsBrownianReal (C u) Q) (𝒢 : Filtration ℝ≥0 mΩ')
        (hCa : ∀ u, StronglyAdapted 𝒢 (C u))
        (hinc : ∀ u v w, v ≤ w → Indep
          (MeasurableSpace.comap (fun ω => C u w ω - C u v ω) inferInstance) (𝒢 v) Q)
        (_hCi : iIndepFun (fun u ω t => C u t ω) Q)
        (_hcrossC : ∀ u v, u ≠ v → ∀ a b, a ≤ b →
          IndepFun (fun ω => C u b ω - C u a ω) (fun ω => C v b ω - C v a ω) Q)
        (_hjointC : ∀ u v, u ≠ v → ∀ a b, a ≤ b → Indep (MeasurableSpace.comap
          (fun ω => (C u b ω - C u a ω, C v b ω - C v a ω)) inferInstance) (𝒢 a) Q)
        (Y : ℝ≥0 → Ω' → Matrix n n ℂ) (hYa : StronglyAdapted 𝒢 Y)
        (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
        (_hYH : ∀ᵐ ω ∂Q, ∀ t, (Y t ω).IsHermitian) (_hY0 : Y 0 =ᵐ[Q] fun _ => X₀)
        (_hYI : ∀ r i j T, (fun ω => matrixEntryCoordinate Y r i j T ω -
          matrixEntryCoordinate Y r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
            matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =ᵐ[Q]
          equation6ItoSum hC 𝒢 hCa hinc Y hYa hYc r i j T),
        IdentDistrib
          (fun ω => ((fun t => X t ω), (fun p : (n × n × Bool) × ℝ≥0 =>
            gammaCoordinate hB ℱ hBa hind X hXa hXc p.1 p.2 ω)))
          (fun ω => ((fun t => Y t ω), (fun p : (n × n × Bool) × ℝ≥0 => C p.1 p.2 ω))) P Q ∧
        ∀ T, IdentDistrib (X T) (Y T) P Q := by
  dsimp only
  let ν := s.re + (Fintype.card n : ℝ) / 2
  let μ := Real.sqrt 2 * s.im
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  obtain ⟨M, K, hMW, hKW, hMa, hKa, hMc, hKc, hXa, hXc, hΓ, hΓi,
      hG, hI, hΓvec, hinit, hinv, hMres, hKres, hKadjres, hXI, hXE, hUniversal⟩ :=
    exists_source_variation_with_equation6_law (Q := Q) B hB mB hpath s X₀ hX₀
  let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀ K
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hpathW : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (g := fun a : n × n × Bool => (true,a))
      (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨L, _KL, hLW, _hKLW, hLc, _hKLc, hLinit, _hLinv, hLI, _hKLI, _hKLadjI⟩ :=
    exists_W_natural_source_matrices W hW mW hpathW (-ν)
  have hLa : StronglyAdapted ℱ L := stronglyAdapted_transfer mW ℱ (W_adapted mB) L hLW
  have hL0 : L 0 =ᵐ[P] fun _ => 1 := hLinit.mono fun _ h => h.1
  have hMK : ∀ᵐ ω ∂P, ∀ t, M t ω*K t ω=1 := hinv.mono fun _ h t => (h t).1.2.1
  have hKM : ∀ᵐ ω ∂P, ∀ t, K t ω*M t ω=1 := hinv.mono fun _ h t => (h t).1.2.2.1
  have hc a b (hab : a ≠ b) p q (_ : p ≤ q) := distinct_increment_indepFun
    hpath (true,a) (true,b) (fun h => hab (congrArg Prod.snd h)) p q
  have hj a b (_ : a ≠ b) p q (hpq : p ≤ q) := pair_increment_indep_past
    (fun a => (hB a).toIsPreBrownianReal) mB hpath (true,a) (true,b) hpq
  have hWGP : IsGaussianProcess (driver W) P :=
    driver_isGaussianProcess (fun a => (hW a).toIsPreBrownianReal) hpathW
  have hBlocks := tagged_whole_paths_indep B mB hpath
  have hBW (a : n × n × Bool) : IndepFun (fun ω t => B (false,a) t ω)
      (fun ω p => driver W p ω) P :=
    hBlocks.symm.comp (Measurable.of_eval fun t => measurable_pi_apply (a,t)) measurable_id
  have hFixed (T : ℝ≥0) : IdentDistrib (X T)
      (fun ω => L T ω * X₀ * (L T ω)ᴴ + sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
        (fun a => hind (false,a)) L μ hLa hLc T ω) P P := by
    obtain ⟨Mhat, hHatW, hHatC, hHat0, hHatI, hPrefix⟩ :=
      exists_multiplicative_reverse_prefix W hW mW hpathW ℱ (W_adapted mB)
        (W_increment_indep_past hB mB hpath) hc hj ν M K hMa hKa hMc hMres hMK hKM T
    let E := signedReverseDriver B T
    have hE := signedReverse_isBrownian hB T
    have mE := signedReverse_measurable mB T
    have hEi := signedReverse_path_indep hpath T
    let 𝒢 := signedNaturalFiltration mB T
    have hEa := signedReverse_adapted mB T
    have hEinc p v w (hvw : v ≤ w) := signedReverse_increment_indep hB mB hpath T p hvw
    have hHatA : StronglyAdapted 𝒢 Mhat := W_natural_adapted_signed mB T Mhat hHatW
    have hTerm := variation_terminal_reversal_to_solution
      (fun a => hB (false,a)) hWGP (fun a t => mB (false,a) t) mW hBW
      M K hMW hKW hMc T 𝒢 (fun a => hEa (false,a)) (fun a => hEinc (false,a))
      Mhat hHatA hHatW hHatC hPrefix ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) μ hMa
    have hPair := tagged_natural_multiplicative_pair_identDistrib B hB mB hpath
      E hE mE hEi (-ν) L Mhat hLW hHatW hLc hHatC hL0 hHat0 hLI hHatI
    have hForce := sourceForcingIntegral_joint_identDistrib
      (fun a => hB (false,a)) ℱ (fun a => hBa (false,a)) (fun a => hind (false,a))
      (fun a => hE (false,a)) 𝒢 (fun a => hEa (false,a)) (fun a => hEinc (false,a))
      L Mhat hLa hHatA hLc hHatC μ hPair
    have hForceT := hForce.comp (show Measurable (fun p :
        (ℝ≥0 → Matrix n n ℂ) × (ℝ≥0 → Matrix n n ℂ) =>
          p.2 T * X₀ * (p.2 T)ᴴ + p.1 T) from by fun_prop)
    have hTermInitial : X T =ᵐ[P] fun ω => Mhat T ω * X₀ * (Mhat T ω)ᴴ +
        sourceForcingIntegral (fun a => hE (false,a)) 𝒢 (fun a => hEa (false,a))
          (fun a => hEinc (false,a)) Mhat μ hHatA hHatC T ω := by
      filter_upwards [hTerm, hPrefix, hinit] with ω hf hp h0
      have hKT : K T ω = Mhat T ω := by
        simpa only [tsub_self, h0.1, Matrix.mul_one] using hp T le_rfl
      change K T ω * (0 + sourceForcingIntegral (fun a => hB (false,a)) ℱ
        (fun a => hBa (false,a)) (fun a => hind (false,a)) M μ hMa hMc T ω) *
          (K T ω)ᴴ = _ at hf
      rw [zero_add] at hf
      change K T ω * (X₀ + sourceForcingIntegral (fun a => hB (false,a)) ℱ
        (fun a => hBa (false,a)) (fun a => hind (false,a)) M μ hMa hMc T ω) *
          (K T ω)ᴴ = _
      rw [Matrix.mul_add, Matrix.add_mul, hf, hKT]
      rfl
    have hXmeas : Measurable (X T) := ((hXa T).mono (ℱ.le T)).measurable
    exact (IdentDistrib.of_ae_eq hXmeas.aemeasurable hTermInitial).trans hForceT.symm
  exact ⟨M, K, hMW, hKW, hMa, hKa, hMc, hKc, hXa, hXc,
    L, hLW, hLa, hLc, hΓ, hΓi, hG, hI, hΓvec, hinit, hinv, hMres, hKres, hKadjres,
    hXI, hXE, hL0, hLI, hFixed, hUniversal⟩

end MatrixBougerol.GeneralInitialBougerolLaw
