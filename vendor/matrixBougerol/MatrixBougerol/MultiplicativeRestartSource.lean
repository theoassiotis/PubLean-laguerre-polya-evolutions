module

public import MatrixBougerol.MultiplicativeRestartVersion

/-! Closed source producer of the multiplicative process, inverse, and
future-increment-natural deterministic restart. Only the paper's independent
Brownian coordinate model, real drift and deterministic restart time are inputs. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MultiplicativeRestartVersion MatrixBougerol.MultiplicativeRestartNatural

namespace MatrixBougerol.MultiplicativeRestartSource

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

theorem exists_source_restart_natural_version
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (ν : ℝ) (s : ℝ≥0) :
    let ℱ := naturalFiltration mB
    let W := fun a => B (true,a)
    let hW := fun a => hB (true,a)
    let mW := fun a t => mB (true,a) t
    let hWpath := hpath.precomp (show Function.Injective (fun a : n × n × Bool => (true,a)) from
      fun _ _ h => (Prod.mk.inj h).2)
    let Ws := fun a => shiftedBrownian (W a) s
    let hWs := fun a => shiftedBrownian_isBrownian (hW a) s
    let mWs := shifted_driver_measurable W mW s
    let hpathWs := shifted_driver_path_indep W hWpath s
    let ℱWs := naturalFiltration mWs
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMa : StronglyAdapted ℱ M,
    ∃ _hKa : StronglyAdapted ℱ K,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ _hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
      (∀ᵐ ω ∂P, M 0 ω=1 ∧ K 0 ω=1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω) ∧ M t ω*K t ω=1 ∧ K t ω*M t ω=1 ∧
        K t ω=(M t ω)⁻¹ ∧ (K t ω)ᴴ=((M t ω)ᴴ)⁻¹) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
        matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW ℱ (W_adapted mB) (W_increment_indep_past hB mB hpath)
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      ∃ N : ℝ≥0 → Ω → Matrix n n ℂ,
      ∃ hNa : StronglyAdapted ℱWs N,
      ∃ hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω),
        (N 0 =ᵐ[P] fun _ => 1) ∧
        (∀ r i j T, (fun ω => matrixEntryCoordinate N r i j T ω -
          matrixEntryCoordinate N r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
            matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[P]
          matrixIntegralValue Ws hWs ℱWs (stronglyAdapted_coordinate mWs)
            (forward_natural_increment_indep_past Ws hWs mWs hpathWs)
            forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T) ∧
        (∀ᵐ ω ∂P, ∀ t, N t ω=(M s ω)⁻¹*M (s+t) ω) := by
  dsimp only
  let ℱ := naturalFiltration mB
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hWpath : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (fun _ _ h => (Prod.mk.inj h).2)
  let hWa := W_adapted mB
  let hind := W_increment_indep_past hB mB hpath
  obtain ⟨M,K,hMa,hKa,hMc,hKc,hinit,hinv,hMI,_,_⟩ := exists_joint_source_matrices B hB mB hpath ν
  have hcross a b (hab : a ≠ b) p q (_ : p ≤ q) :=
    distinct_increment_indepFun hpath (true,a) (true,b) (fun h => hab (Prod.mk.inj h).2) p q
  have hjoint a b (_ : a ≠ b) p q (hpq : p ≤ q) :=
    pair_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath (true,a) (true,b) hpq
  have hKM : ∀ᵐ ω ∂P, K s ω*M s ω=1 := hinv.mono fun _ h => (h s).2.2.1
  obtain ⟨N,hNa,hNc,hN0,hNI,hN⟩ := exists_restart_natural_version W hW mW hWpath
    ℱ hWa hind hcross hjoint ν M K hMa hKa hMc hMI s hKM
  refine ⟨M,K,hMa,hKa,hMc,hKc,hinit,hinv,hMI,N,hNa,hNc,hN0,hNI,?_⟩
  filter_upwards [hN,hinv] with ω hn hi
  intro t
  exact (hn t).trans (congrArg (fun A : Matrix n n ℂ => A*M (s+t) ω) (hi s).2.2.2.1)

end MatrixBougerol.MultiplicativeRestartSource
