module

public import MatrixBougerol.GeneralSDELawTransport
public import MatrixBougerol.Equation6L2Uniqueness
public import MatrixBougerol.FiniteBrownianFiltration

/-! Cross-model joint laws for actual Hermitian solutions of equation (6).
The source coefficients' Lipschitz/growth constants are proved internally;
no state moments or real-part restriction on the complex parameter occur. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.Equation6CoordinateLipschitz
open MatrixBougerol.Equation6L2Construction MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.MatrixRotationSubstitution MatrixBougerol.VariationIto

namespace MatrixBougerol.Equation6LawTransport

section Filtered

variable {n Ω Ω' : Type*} [Fintype n] [DecidableEq n]
  {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}
  (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
  (hBi : iIndepFun (fun a ω t => B a t ω) P)
  (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
    IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
  (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
    (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (ℱ s) P)
  {C : (n × n × Bool) → ℝ≥0 → Ω' → ℝ}
  (hC : ∀ a, IsBrownianReal (C a) Q) (𝒢 : Filtration ℝ≥0 mΩ')
  (hCa : ∀ a, StronglyAdapted 𝒢 (C a))
  (hinc : ∀ a s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => C a t ω - C a s ω) inferInstance) (𝒢 s) Q)
  (hCi : iIndepFun (fun a ω t => C a t ω) Q)
  (hcrossC : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
    IndepFun (fun ω => C a t ω - C a s ω) (fun ω => C b t ω - C b s ω) Q)
  (hjointC : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
    (fun ω => (C a t ω - C a s ω, C b t ω - C b s ω)) inferInstance) (𝒢 s) Q)
  (s : ℂ) (X₀ : Matrix n n ℂ)
  (X : ℝ≥0 → Ω → Matrix n n ℂ) (Y : ℝ≥0 → Ω' → Matrix n n ℂ)
  (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted 𝒢 Y)
  (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
  (hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian)
  (hYH : ∀ᵐ ω ∂Q, ∀ t, (Y t ω).IsHermitian)
  (hX0 : X 0 =ᵐ[P] fun _ => X₀) (hY0 : Y 0 =ᵐ[Q] fun _ => X₀)
  (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
    matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =ᵐ[P]
    equation6ItoSum hB ℱ hBa hind X hXa hXc r i j T)
  (hYI : ∀ r i j T, (fun ω => matrixEntryCoordinate Y r i j T ω -
    matrixEntryCoordinate Y r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =ᵐ[Q]
    equation6ItoSum hC 𝒢 hCa hinc Y hYa hYc r i j T)

include hBi hcross hjoint hCi hcrossC hjointC hXH hYH hX0 hY0 hXI hYI

/-- Actual equation-(6) solutions with the same deterministic start have the
same joint whole-path law with their Brownian coordinate fields, across
qualifying probability models. The parameter `s` is an arbitrary complex number. -/
theorem equation6_solution_joint_identDistrib :
    IdentDistrib
      (fun ω => ((fun t => X t ω), (fun p : (n × n × Bool) × ℝ≥0 => B p.1 p.2 ω)))
      (fun ω => ((fun t => Y t ω), (fun p : (n × n × Bool) × ℝ≥0 => C p.1 p.2 ω))) P Q := by
  let FX := fun t ω => flattenMatrixLinear (X t ω)
  let FY := fun t ω => flattenMatrixLinear (Y t ω)
  have hFXa : StronglyAdapted ℱ FX := fun t =>
    (flattenMatrixLinear (n := n)).continuous.comp_stronglyMeasurable (hXa t)
  have hFYa : StronglyAdapted 𝒢 FY := fun t =>
    (flattenMatrixLinear (n := n)).continuous.comp_stronglyMeasurable (hYa t)
  have hFXc : ∀ᵐ ω ∂P, Continuous (fun t => FX t ω) :=
    hXc.mono fun _ hc => (flattenMatrixLinear (n := n)).continuous.comp hc
  have hFYc : ∀ᵐ ω ∂Q, Continuous (fun t => FY t ω) :=
    hYc.mono fun _ hc => (flattenMatrixLinear (n := n)).continuous.comp hc
  have hFXeq := source_residual_to_flattened hB ℱ hBa hind s X₀ X hXa hXc hXH hX0 hXI
  have hFYeq := source_residual_to_flattened hC 𝒢 hCa hinc s X₀ Y hYa hYc hYH hY0 hYI
  have hlaw := GeneralSDELawTransport.globally_lipschitz_solution_joint_identDistrib
    (Fintype.card (n × n × Bool)) (Fintype.card (n × n × Bool))
    (fun a => B (coordinateEquiv.symm a)) (fun a => hB (coordinateEquiv.symm a)) ℱ
    (fun a => hBa (coordinateEquiv.symm a)) (fun a => hind (coordinateEquiv.symm a))
    (hBi.precomp (coordinateEquiv (n := n)).symm.injective)
    (fun a b hab u v huv => hcross (coordinateEquiv.symm a) (coordinateEquiv.symm b)
      (fun he => hab ((coordinateEquiv (n := n)).symm.injective he)) u v huv)
    (fun a b hab u v huv => hjoint (coordinateEquiv.symm a) (coordinateEquiv.symm b)
      (fun he => hab ((coordinateEquiv (n := n)).symm.injective he)) u v huv)
    (fun a => C (coordinateEquiv.symm a)) (fun a => hC (coordinateEquiv.symm a)) 𝒢
    (fun a => hCa (coordinateEquiv.symm a)) (fun a => hinc (coordinateEquiv.symm a))
    (hCi.precomp (coordinateEquiv (n := n)).symm.injective)
    (fun a b hab u v huv => hcrossC (coordinateEquiv.symm a) (coordinateEquiv.symm b)
      (fun he => hab ((coordinateEquiv (n := n)).symm.injective he)) u v huv)
    (fun a b hab u v huv => hjointC (coordinateEquiv.symm a) (coordinateEquiv.symm b)
      (fun he => hab ((coordinateEquiv (n := n)).symm.injective he)) u v huv)
    (flattenedDrift s) flattenedDiffusion (driftLipschitz (n := n) s) (diffusionLipschitz (n := n))
    (driftGrowth (n := n) s) (diffusionGrowth (n := n))
    (lipschitzWith_flattenedDrift s) lipschitzWith_flattenedDiffusion
    (flattenedDrift_growth s) flattenedDiffusion_growth
    (flattenMatrixLinear X₀) FX FY hFXa hFYa hFXc hFYc hFXeq hFYeq
  let decode := fun z : ((ℝ≥0 → Fin (Fintype.card (n × n × Bool)) → ℝ) ×
      (Fin (Fintype.card (n × n × Bool)) × ℝ≥0 → ℝ)) =>
    ((fun t => matrixLinear (unflatten (z.1 t))),
      (fun p : (n × n × Bool) × ℝ≥0 => z.2 (coordinateEquiv p.1, p.2)))
  have hm : Measurable decode := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro t
      exact (matrixLinear (n := n)).continuous.measurable.comp
        (lipschitzWith_unflatten.continuous.measurable.comp
          ((measurable_pi_apply t).comp measurable_fst))
    · exact Measurable.of_eval fun p => (measurable_pi_apply (coordinateEquiv p.1, p.2)).comp measurable_snd
  have hdecode (A : Matrix n n ℂ) : matrixLinear (unflatten (flattenMatrixLinear A)) = A := by
    rw [unflatten_flattenMatrix]
    exact matrixOfCoordinates_coordinatesOfMatrix A
  have hx : decode ∘ (fun ω => ((fun t => FX t ω),
      (fun p : Fin (Fintype.card (n × n × Bool)) × ℝ≥0 => B (coordinateEquiv.symm p.1) p.2 ω))) =
      (fun ω => ((fun t => X t ω), (fun p : (n × n × Bool) × ℝ≥0 => B p.1 p.2 ω))) := by
    funext ω
    apply Prod.ext
    · exact funext fun t => hdecode (X t ω)
    · exact funext fun p => by simp only [decode, Function.comp_apply, Equiv.symm_apply_apply]
  have hy : decode ∘ (fun ω => ((fun t => FY t ω),
      (fun p : Fin (Fintype.card (n × n × Bool)) × ℝ≥0 => C (coordinateEquiv.symm p.1) p.2 ω))) =
      (fun ω => ((fun t => Y t ω), (fun p : (n × n × Bool) × ℝ≥0 => C p.1 p.2 ω))) := by
    funext ω
    apply Prod.ext
    · exact funext fun t => hdecode (Y t ω)
    · exact funext fun p => by simp only [decode, Function.comp_apply, Equiv.symm_apply_apply]
  have hd := hlaw.comp hm
  rw [hx, hy] at hd
  exact hd

/-- Fixed-time matrix laws of actual equation-(6) solutions agree across
Brownian models, without state moment assumptions or a restriction on `s.re`. -/
theorem equation6_solution_identDistrib (T : ℝ≥0) : IdentDistrib (X T) (Y T) P Q :=
  (equation6_solution_joint_identDistrib hB ℱ hBa hind hBi hcross hjoint
    hC 𝒢 hCa hinc hCi hcrossC hjointC s X₀ X Y hXa hYa hXc hYc hXH hYH hX0 hY0 hXI hYI).comp
      ((measurable_pi_apply T).comp measurable_fst)

end Filtered

section Natural

open MatrixBougerol.FiniteBrownianFiltration

variable {n Ω Ω' : Type*} [Fintype n] [DecidableEq n]
  {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
  (hBi : iIndepFun (fun a ω t => B a t ω) P)
  (C : (n × n × Bool) → ℝ≥0 → Ω' → ℝ)
  (hC : ∀ a, IsBrownianReal (C a) Q) (mC : ∀ a t, Measurable (C a t))
  (hCi : iIndepFun (fun a ω t => C a t ω) Q)
  (s : ℂ) (X₀ : Matrix n n ℂ)
  (X : ℝ≥0 → Ω → Matrix n n ℂ) (Y : ℝ≥0 → Ω' → Matrix n n ℂ)
  (hXa : StronglyAdapted (naturalFiltration mB) X)
  (hYa : StronglyAdapted (naturalFiltration mC) Y)
  (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
  (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
  (hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian)
  (hYH : ∀ᵐ ω ∂Q, ∀ t, (Y t ω).IsHermitian)
  (hX0 : X 0 =ᵐ[P] fun _ => X₀) (hY0 : Y 0 =ᵐ[Q] fun _ => X₀)
  (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
    matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =ᵐ[P]
    equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
      (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hB a).toIsPreBrownianReal) mB hBi a huv) X hXa hXc r i j T)
  (hYI : ∀ r i j T, (fun ω => matrixEntryCoordinate Y r i j T ω -
    matrixEntryCoordinate Y r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =ᵐ[Q]
    equation6ItoSum hC (naturalFiltration mC) (stronglyAdapted_coordinate mC)
      (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hC a).toIsPreBrownianReal) mC hCi a huv) Y hYa hYc r i j T)

include hXH hYH hX0 hY0 hXI hYI

/-- In the joint natural filtrations, every increment/past and mixed-driver
condition is produced from independent whole Brownian coordinate paths. -/
theorem natural_equation6_solution_joint_identDistrib :
    IdentDistrib
      (fun ω => ((fun t => X t ω), (fun p : (n × n × Bool) × ℝ≥0 => B p.1 p.2 ω)))
      (fun ω => ((fun t => Y t ω), (fun p : (n × n × Bool) × ℝ≥0 => C p.1 p.2 ω))) P Q := by
  exact equation6_solution_joint_identDistrib hB (naturalFiltration mB)
    (stronglyAdapted_coordinate mB)
    (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hB a).toIsPreBrownianReal) mB hBi a huv) hBi
    (fun a b hab u v _ => distinct_increment_indepFun hBi a b hab u v)
    (fun a b _ u v huv => pair_increment_indep_past
      (fun a => (hB a).toIsPreBrownianReal) mB hBi a b huv)
    hC (naturalFiltration mC) (stronglyAdapted_coordinate mC)
    (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hC a).toIsPreBrownianReal) mC hCi a huv) hCi
    (fun a b hab u v _ => distinct_increment_indepFun hCi a b hab u v)
    (fun a b _ u v huv => pair_increment_indep_past
      (fun a => (hC a).toIsPreBrownianReal) mC hCi a b huv)
    s X₀ X Y hXa hYa hXc hYc hXH hYH hX0 hY0 hXI hYI

/-- Natural-model fixed-time matrix law uniqueness for every complex parameter. -/
theorem natural_equation6_solution_identDistrib (T : ℝ≥0) : IdentDistrib (X T) (Y T) P Q :=
  (natural_equation6_solution_joint_identDistrib B hB mB hBi C hC mC hCi s X₀
    X Y hXa hYa hXc hYc hXH hYH hX0 hY0 hXI hYI).comp
      ((measurable_pi_apply T).comp measurable_fst)

end Natural

end MatrixBougerol.Equation6LawTransport
