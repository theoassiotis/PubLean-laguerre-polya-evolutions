module

public import MatrixBougerol.WNaturalVariationConstructionNormalized
public import MatrixBougerol.Equation6LawTransport

/-! A source-only construction of the literal variation process and its
universal equation-(6) solution law. The independent external solution need
not have moments. This is not yet the forcing-integral reversal of Theorem 1.3. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.VariationProcess
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.VariationSDEConstruction MatrixBougerol.VariationIto
open MatrixBougerol.GammaProcess MatrixBougerol.GammaBrownian
open MatrixBougerol.MatrixRotationSubstitution MatrixBougerol.Equation6L2Uniqueness

namespace MatrixBougerol.SourceEquation6VariationLaw

/-- Full-vector increment/past independence implies each coordinate version;
no Brownian or Gaussian conclusion is assumed or used in this adapter. -/
theorem coordinate_past_of_vector {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Γ : ι → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (hvec : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω i => Γ i t ω - Γ i s ω) inferInstance) (ℱ s) P)
    (i : ι) (s t : ℝ≥0) (hst : s ≤ t) : Indep
      (MeasurableSpace.comap (fun ω => Γ i t ω - Γ i s ω) inferInstance) (ℱ s) P := by
  change Indep (MeasurableSpace.comap
    ((fun z : ι → ℝ => z i) ∘ (fun ω k => Γ k t ω - Γ k s ω)) inferInstance) (ℱ s) P
  rw [← MeasurableSpace.comap_comp]
  exact indep_of_indep_of_le_left (hvec s t hst)
    (MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le)

/-- The pair, rather than only its two marginals, is independent of the full
past whenever the entire driver increment vector is. -/
theorem pair_past_of_vector {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Γ : ι → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (hvec : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω i => Γ i t ω - Γ i s ω) inferInstance) (ℱ s) P)
    (i j : ι) (s t : ℝ≥0) (hst : s ≤ t) : Indep (MeasurableSpace.comap
      (fun ω => (Γ i t ω - Γ i s ω, Γ j t ω - Γ j s ω)) inferInstance) (ℱ s) P := by
  change Indep (MeasurableSpace.comap
    ((fun z : ι → ℝ => (z i,z j)) ∘ (fun ω k => Γ k t ω - Γ k s ω)) inferInstance) (ℱ s) P
  rw [← MeasurableSpace.comap_comp]
  exact indep_of_indep_of_le_left (hvec s t hst) (MeasurableSpace.comap_mono
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).comap_le)

variable {Ω Ω' n : Type*} [Fintype n] [DecidableEq n]
  {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Construct the literal W-natural variation solution from the original
independent Brownian source model, retain its actual M/K equations, and prove
its joint/fixed-time law comparison with every external equation-(6) solution.
There is no external solution, inverse, moment, or law premise in the producer. -/
theorem exists_source_variation_with_equation6_law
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
      hG, hI, hΓvec, hinit, hinv, hMres, hKres, hKadjres, hXI⟩ :=
    WNaturalVariationConstructionNormalized.exists_W_natural_normalized_variation_solution
      B hB mB hpath ν μ X₀ hX₀
  let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀ K
  let Γ := gammaCoordinate hB ℱ hBa hind X hXa hXc
  have hΓa u : StronglyAdapted ℱ (Γ u) :=
    (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1
  have hΓscalar := coordinate_past_of_vector Γ ℱ hΓvec
  have hΓpair u v (_ : u ≠ v) a b (hab : a ≤ b) := pair_past_of_vector Γ ℱ hΓvec u v a b hab
  have hΓcross u v (huv : u ≠ v) a b (_ : a ≤ b) := distinct_increment_indepFun hI u v huv a b
  have hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian := hinv.mono fun _ h t => (h t).2.1
  have hX0 : X 0 =ᵐ[P] fun _ => X₀ := hinit.mono fun _ h => h.2.2.1
  have hXE r i j T : (fun ω => matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hΓ ℱ hΓa hΓi X hXa hXc r i j T := by
    filter_upwards [hXI, hXH] with ω hx hh
    have hd : (∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => sourceDrift ν μ (X t ω)) r i j u.toNNReal ω) =
        ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      exact congrArg (fun A : Matrix n n ℂ => if r then (A i j).im else (A i j).re)
        (NormalizedVariationConstruction.sourceDrift_eq_equation6 s (X u.toNNReal ω) (hh u.toNNReal))
    have he := hx T r i j
    change matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω = _ at he
    rw [hd] at he
    change _ = ∑ u, _
    linarith only [he]
  refine ⟨M, K, hMW, hKW, hMa, hKa, hMc, hKc, hXa, hXc, hΓ, hΓi,
    hG, hI, hΓvec, hinit, hinv, hMres, hKres, hKadjres, hXI, hXE, ?_⟩
  intro C hC 𝒢 hCa hinc hCi hcrossC hjointC Y hYa hYc hYH hY0 hYI
  have hlaw := Equation6LawTransport.equation6_solution_joint_identDistrib
    hΓ ℱ hΓa hΓscalar hI hΓcross hΓpair hC 𝒢 hCa hinc hCi hcrossC hjointC
    s X₀ X Y hXa hYa hXc hYc hXH hYH hX0 hY0 hXE hYI
  exact ⟨hlaw, fun T => hlaw.comp ((measurable_pi_apply T).comp measurable_fst)⟩

end MatrixBougerol.SourceEquation6VariationLaw
