module

public import MatrixBougerol.NaturalMultiplicativeProcess
public import MatrixBougerol.JointSourceMatrices
public import MatrixBougerol.NaturalFiltrationItoTransfer
public import MatrixBougerol.AdaptedProcessIndependence
public import MatrixBougerol.MatrixMultiplicativeUniqueness

/-! Independence of the actual source multiplicative process from the
independent additive Brownian driver, obtained through a genuine W-natural
version and pathwise uniqueness rather than an independence premise on M. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.NaturalMultiplicativeProcess MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.JointSourceMatrices MatrixBougerol.MatrixItoProduct
open MatrixBougerol.NaturalFiltrationItoTransfer MatrixBougerol.AdaptedProcessIndependence

namespace MatrixBougerol.MultiplicativeDriverIndependence

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The complete true-tag and false-tag driver paths are independent, as
actual measurable projections of the given mutually independent coordinate paths. -/
theorem tagged_whole_paths_indep {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P) :
    IndepFun (fun ω (p : (n × n × Bool) × ℝ≥0) => B (true,p.1) p.2 ω)
      (fun ω (p : (n × n × Bool) × ℝ≥0) => B (false,p.1) p.2 ω) P := by
  let S : Set (Bool × (n × n × Bool)) := {a | a.1 = true}
  let T : Set (Bool × (n × n × Bool)) := {a | a.1 = false}
  have hST : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro a hs ht
    have h : (true : Bool) = false := hs.symm.trans ht
    cases h
  have h := hpath.indepFun_set S T hST (fun a => Measurable.of_eval (fun t => mB a t))
  have hS : Measurable (fun f : S → ℝ≥0 → ℝ => fun p : (n × n × Bool) × ℝ≥0 =>
      f ⟨(true,p.1),rfl⟩ p.2) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply _)
  have hT : Measurable (fun f : T → ℝ≥0 → ℝ => fun p : (n × n × Bool) × ℝ≥0 =>
      f ⟨(false,p.1),rfl⟩ p.2) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply _)
  exact h.comp hS hT

/-- A genuine multiplicative solution constructed in W's own natural
filtration, together with its actual native integral residual and independence
from the entire additive Brownian coordinate path. -/
theorem exists_W_natural_forward_solution {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (ν : ℝ) :
    let W := fun a => B (true,a)
    let hW := fun a => hB (true,a)
    let mW := fun a t => mB (true,a) t
    let hWpath := hpath.precomp (show Function.Injective (fun a : n × n × Bool => (true,a)) from
      fun _ _ h => (Prod.mk.inj h).2)
    let ℱW := naturalFiltration mW
    let hWa := stronglyAdapted_coordinate mW
    let hWi := fun a p q (hpq : p ≤ q) => coordinate_increment_indep_past
      (fun a => (hW a).toIsPreBrownianReal) mW hWpath a hpq
    ∃ N : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hNa : StronglyAdapted ℱW N,
    ∃ hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω),
      (N 0 =ᵐ[P] fun _ => 1) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate N r i j T ω -
        matrixEntryCoordinate N r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW ℱW hWa hWi forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T) ∧
      IndepFun (fun ω t => N t ω)
        (fun ω (p : (n × n × Bool) × ℝ≥0) => B (false,p.1) p.2 ω) P := by
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hWpath : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (fun _ _ h => (Prod.mk.inj h).2)
  let ℱW := naturalFiltration mW
  let hWa := stronglyAdapted_coordinate mW
  let hWi := fun a p q (hpq : p ≤ q) => coordinate_increment_indep_past
    (fun a => (hW a).toIsPreBrownianReal) mW hWpath a hpq
  obtain ⟨Z, hZa, hZc, hZ0, hZI, _⟩ := exists_natural_multiplicative_solution W hW mW hWpath ν
  let ZM := fun t ω => Z t ω true
  have hZMa : StronglyAdapted ℱW ZM := fun t => (continuous_apply true).comp_stronglyMeasurable (hZa t)
  have hZMc : ∀ᵐ ω ∂P, Continuous (fun t => ZM t ω) := hZc.mono fun _ h => (continuous_apply true).comp h
  let N := fun t ω => matrixOfCoordinates (ZM t ω)
  have hNa : StronglyAdapted ℱW N := fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZMa t)
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := hZMc.mono fun _ h => continuous_matrixOfCoordinates.comp h
  refine ⟨N, hNa, hNc, hZ0.mono (fun _ h => h true), ?_, ?_⟩
  · apply matrix_residual_of_coordinates W hW ℱW hWa hWi forwardDiffusion continuous_forwardDiffusion
      diffusionCoordinates (fun a c => (lipschitzWith_diffusionCoordinate a c).continuous)
      matrixOfCoordinates_diffusion ν ZM hZMa hZMc
    intro c T
    simpa only [jointDriftCoordinates, jointDiffusionCoordinates, ite_true] using hZI true c T
  · exact indepFun_wholeProcess mW N hNa _ (tagged_whole_paths_indep B mB hpath)

/-- Actual native forward integrals transfer from the W-natural filtration
into the original common filtration, on one event for every time and entry. -/
theorem forward_integral_transfer {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable (W a t)) (ℱ : Filtration ℝ≥0 mΩ)
    (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hWi : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P)
    (N : ℝ≥0 → Ω → Matrix n n ℂ) (hNa : StronglyAdapted (naturalFiltration mW) N)
    (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω)) :
    ∀ᵐ ω ∂P, ∀ T r i j,
      matrixIntegralValue W hW (naturalFiltration mW) (stronglyAdapted_coordinate mW)
        (natural_increment_indep mW ℱ hWa hWi) forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T ω =
      matrixIntegralValue W hW ℱ hWa hWi forwardDiffusion continuous_forwardDiffusion N
        (stronglyAdapted_transfer mW ℱ hWa N hNa) hNc r i j T ω := by
  have he r i j := finite_sum_transfer hW mW ℱ hWa hWi
    (fun a => matrixEntryCoordinate (fun t ω => forwardDiffusion a (N t ω)) r i j)
    (fun a t => ((JointSourceMatrices.continuous_entry r i j).comp (continuous_forwardDiffusion a)).comp_stronglyMeasurable (hNa t))
    (fun a => hNc.mono fun _ hc => ((JointSourceMatrices.continuous_entry r i j).comp (continuous_forwardDiffusion a)).comp hc)
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr (he r i)))] with ω hω
  exact fun T r i j => hω r i j T

section Source

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (ν : ℝ)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted (naturalFiltration mB) M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
        (W_adapted mB) (W_increment_indep_past hB mB hpath)
        forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)

include hB hpath ν hMa hMc hM0 hMI

/-- A supplied actual joint-filtration multiplicative solution has a genuine
W-natural version. No natural adaptation of the raw supplied process is inferred. -/
theorem exists_W_natural_version :
    ∃ N : ℝ≥0 → Ω → Matrix n n ℂ,
      StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) N ∧
      (∀ᵐ ω ∂P, Continuous (fun t => N t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, N t ω = M t ω) ∧
      IndepFun (fun ω t => N t ω)
        (fun ω (p : (n × n × Bool) × ℝ≥0) => B (false,p.1) p.2 ω) P := by
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  let ℱ := naturalFiltration mB
  let hWa := W_adapted mB
  let hWi := W_increment_indep_past hB mB hpath
  obtain ⟨N, hNa, hNc, hN0, hNI, hNind⟩ := exists_W_natural_forward_solution B hB mB hpath ν
  have hNaA : StronglyAdapted ℱ N := stronglyAdapted_transfer mW ℱ hWa N hNa
  have hTrans := forward_integral_transfer W hW mW ℱ hWa hWi N hNa hNc
  have hNIA r i j T : (fun ω => matrixEntryCoordinate N r i j T ω -
      matrixEntryCoordinate N r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hWi forwardDiffusion continuous_forwardDiffusion N hNaA hNc r i j T :=
    (hNI r i j T).trans (hTrans.mono fun _ h => h T r i j)
  have hc a b (hab : a ≠ b) p q (_ : p ≤ q) :=
    distinct_increment_indepFun hpath (true,a) (true,b) (fun h => hab (Prod.mk.inj h).2) p q
  have hj a b (_ : a ≠ b) p q (hpq : p ≤ q) := pair_increment_indep_past
    (fun a => (hB a).toIsPreBrownianReal) mB hpath (true,a) (true,b) hpq
  have hNM := MatrixMultiplicativeUniqueness.matrix_multiplicative_pathwise_unique W hW ℱ hWa hWi hc hj ν
    N M hNaA hMa hNc hMc hN0 hM0 hNIA hMI
  exact ⟨N, hNa, hNc, hNM, hNind⟩

/-- Independence of the whole actual source multiplicative path and the
whole additive Brownian path follows from the source SDE, without any
independence or moment premise on M. -/
theorem multiplicative_indep_additive_driver :
    IndepFun (fun ω t => M t ω)
      (fun ω (p : (n × n × Bool) × ℝ≥0) => B (false,p.1) p.2 ω) P := by
  obtain ⟨N, _, _, hNM, hNind⟩ := exists_W_natural_version B hB mB hpath ν M hMa hMc hM0 hMI
  exact hNind.congr (hNM.mono fun _ h => funext h) ae_eq_rfl

/-- The same independence for the literal complex additive Brownian matrix
path reconstructed from its false-tag real and imaginary coordinates. -/
theorem multiplicative_indep_additive_matrix :
    IndepFun (fun ω t => M t ω)
      (fun ω t => matrixOfCoordinates (fun c => B (false,c) t ω)) P := by
  have hm : Measurable (fun f : ((n × n × Bool) × ℝ≥0) → ℝ =>
      fun t => matrixOfCoordinates (fun c => f (c,t))) :=
    Measurable.of_eval fun t => continuous_matrixOfCoordinates.measurable.comp
      (Measurable.of_eval fun c => measurable_pi_apply (c,t))
  exact (multiplicative_indep_additive_driver B hB mB hpath ν M hMa hMc hM0 hMI).comp measurable_id hm

end Source

end MatrixBougerol.MultiplicativeDriverIndependence
