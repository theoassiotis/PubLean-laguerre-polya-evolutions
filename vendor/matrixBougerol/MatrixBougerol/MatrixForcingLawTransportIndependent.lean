module

public import MatrixBougerol.MatrixForcingLawTransport
public import MatrixBougerol.MultiplicativeLawTransport
public import MatrixBougerol.MultiplicativeDriverIndependence
public import Mathlib.Probability.IdentDistribIndep

/-! Joint source multiplicative/additive path laws from independent tagged
Brownian models. Independence of M is derived from genuine W-natural
adaptation, not added as a solution hypothesis. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MultiplicativeLawTransport
open MatrixBougerol.PicardLawTransportBrownian MatrixBougerol.AdaptedProcessIndependence

namespace MatrixBougerol.MatrixForcingLawTransportIndependent

/-- The actual W-natural multiplicative solution, paired with the independent
false-tag Brownian matrix, has the same whole pair law across tagged models.
No independence or law premise is imposed on the multiplicative solutions. -/
theorem tagged_natural_multiplicative_pair_identDistrib
    {n Ω Ω' : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (D : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hD : ∀ a, IsBrownianReal (D a) P) (mD : ∀ a t, Measurable (D a t))
    (hDi : iIndepFun (fun a ω t => D a t ω) P)
    (E : (Bool × (n × n × Bool)) → ℝ≥0 → Ω' → ℝ)
    (hE : ∀ a, IsBrownianReal (E a) Q) (mE : ∀ a t, Measurable (E a t))
    (hEi : iIndepFun (fun a ω t => E a t ω) Q)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (N : ℝ≥0 → Ω' → Matrix n n ℂ)
    (hMa : StronglyAdapted (naturalFiltration (fun a t => mD (true,a) t)) M)
    (hNa : StronglyAdapted (naturalFiltration (fun a t => mE (true,a) t)) N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂Q, Continuous (fun t => N t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 1) (hN0 : ∀ᵐ ω ∂Q, N 0 ω = 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => D (true,a)) (fun a => hD (true,a))
        (naturalFiltration (fun a t => mD (true,a) t))
        (stronglyAdapted_coordinate (fun a t => mD (true,a) t))
        (fun a _s _t hst => coordinate_increment_indep_past
          (fun a => (hD (true,a)).toIsPreBrownianReal) (fun a t => mD (true,a) t)
          (iIndepFun.precomp (fun _ _ h => congrArg Prod.snd h) hDi) a hst)
        forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)
    (hNI : ∀ r i j T, (fun ω => matrixEntryCoordinate N r i j T ω - matrixEntryCoordinate N r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[Q]
      matrixIntegralValue (fun a => E (true,a)) (fun a => hE (true,a))
        (naturalFiltration (fun a t => mE (true,a) t))
        (stronglyAdapted_coordinate (fun a t => mE (true,a) t))
        (fun a _s _t hst => coordinate_increment_indep_past
          (fun a => (hE (true,a)).toIsPreBrownianReal) (fun a t => mE (true,a) t)
          (iIndepFun.precomp (fun _ _ h => congrArg Prod.snd h) hEi) a hst)
        forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T) :
    IdentDistrib
      (fun ω => ((fun t => M t ω), (fun p : (n × n × Bool) × ℝ≥0 => D (false,p.1) p.2 ω)))
      (fun ω => ((fun t => N t ω), (fun p : (n × n × Bool) × ℝ≥0 => E (false,p.1) p.2 ω))) P Q := by
  have ht : Function.Injective (fun a : n × n × Bool => (true,a)) := fun _ _ h => congrArg Prod.snd h
  have hf : Function.Injective (fun a : n × n × Bool => (false,a)) := fun _ _ h => congrArg Prod.snd h
  have hMlaw := (natural_multiplicative_solution_joint_identDistrib
    (fun a => D (true,a)) (fun a => hD (true,a)) (fun a t => mD (true,a) t)
    (iIndepFun.precomp ht hDi)
    (fun a => E (true,a)) (fun a => hE (true,a)) (fun a t => mE (true,a) t)
    (iIndepFun.precomp ht hEi) ν M N hMa hNa hMc hNc hM0 hN0 hMI hNI).comp measurable_fst
  have hBlaw := brownian_field_identDistrib
    (fun a => (hD (false,a)).toIsPreBrownianReal) (fun a => (hE (false,a)).toIsPreBrownianReal)
    (fun a t => mD (false,a) t) (fun a t => mE (false,a) t)
    (iIndepFun.precomp hf hDi) (iIndepFun.precomp hf hEi)
  have hMB := indepFun_wholeProcess (fun a t => mD (true,a) t) M hMa _
    (MultiplicativeDriverIndependence.tagged_whole_paths_indep D mD hDi)
  have hNB := indepFun_wholeProcess (fun a t => mE (true,a) t) N hNa _
    (MultiplicativeDriverIndependence.tagged_whole_paths_indep E mE hEi)
  exact hMlaw.prodMk hBlaw hMB hNB

end MatrixBougerol.MatrixForcingLawTransportIndependent
