module

public import MatrixBougerol.MultiplicativeRestartShift
public import MatrixBougerol.JointSourceMatrices

/-! Actual deterministic restart of the source multiplicative matrix SDE.
The inverse coefficient multiplies on the left; diffusivity is 1/sqrt(2)
and the drift remains +nu. No restart or stochastic-shift identity is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.VariationIto
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.MultiplicativeRestartShift MatrixBougerol.JointSourceMatrices

namespace MatrixBougerol.MultiplicativeRestart

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Literal restart K_s M_(s+t); K may be the constructed inverse process. -/
def restart (M K : ℝ≥0 → Ω → Matrix n n ℂ) (s : ℝ≥0) :
    ℝ≥0 → Ω → Matrix n n ℂ := fun t ω => K s ω*M (s+t) ω

omit [DecidableEq n] [IsProbabilityMeasure P] in
theorem restart_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (M K : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hKa : StronglyAdapted ℱ K) (s : ℝ≥0) :
    StronglyAdapted (shiftedFiltration ℱ s) (restart M K s) := by
  have hKs : StronglyMeasurable[shiftedFiltration ℱ s 0] (K s) := by
    change StronglyMeasurable[ℱ (s+0)] (K s)
    rw [add_zero]
    exact hKa s
  exact left_adapted _ (K s) hKs (shiftMatrix M s) (shiftMatrix_adapted ℱ M hMa s)

omit [DecidableEq n] [IsProbabilityMeasure P] in
theorem restart_continuous (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t => restart M K s t ω) :=
  left_continuous (K s) (shiftMatrix M s) (shiftMatrix_continuous M hMc s)

omit [IsProbabilityMeasure P] in
theorem restart_zero (M K : ℝ≥0 → Ω → Matrix n n ℂ) (s : ℝ≥0)
    (hKM : ∀ᵐ ω ∂P, K s ω*M s ω=1) : restart M K s 0 =ᵐ[P] fun _ => 1 := by
  change ∀ᵐ ω ∂P, K s ω*M (s+0) ω=1
  simpa only [add_zero] using hKM

theorem forwardDiffusion_left (C A : Matrix n n ℂ) (a : n × n × Bool) :
    C*forwardDiffusion a A = forwardDiffusion a (C*A) := by
  simp only [forwardDiffusion, Matrix.mul_smul, Matrix.mul_assoc]

theorem restart_forward_sde
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a p q, p ≤ q → Indep
      (MeasurableSpace.comap (fun ω => W a q ω-W a p ω) inferInstance) (ℱ p) P)
    (ν : ℝ) (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hKa : StronglyAdapted ℱ K)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)
    (s : ℝ≥0) :
    ∀ r i j T, (fun ω => matrixEntryCoordinate (restart M K s) r i j T ω -
      matrixEntryCoordinate (restart M K s) r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • restart M K s t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => shiftedBrownian (W a) s)
        (fun a => shiftedBrownian_isBrownian (hW a) s) (shiftedFiltration ℱ s)
        (fun a => shiftedBrownian_adapted ℱ (W a) (hWa a) s)
        (fun a => shiftedBrownian_increment_indep ℱ (W a) (hind a) s)
        forwardDiffusion continuous_forwardDiffusion (restart M K s)
        (restart_adapted ℱ M K hMa hKa s) (restart_continuous M K hMc s) r i j T := by
  let σ := fun a t ω => forwardDiffusion a (M t ω)
  have hσa a : StronglyAdapted ℱ (σ a) := fun t => (continuous_forwardDiffusion a).comp_stronglyMeasurable (hMa t)
  have hσc a : ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω) :=
    hMc.mono fun _ hc => (continuous_forwardDiffusion a).comp hc
  have hMres r i j T : (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hW ℱ hWa hind σ hσa hσc r i j T := hMI r i j T
  have hac : ∀ᵐ ω ∂P, Continuous (fun t => ν • M t ω) := hMc.mono fun _ hc => hc.const_smul ν
  have hshift := matrix_sde_timeShift hW ℱ hWa hind σ hσa hσc M (fun t ω => ν • M t ω) hac hMres s
  let ℱs := shiftedFiltration ℱ s
  let hWs := fun a => shiftedBrownian_isBrownian (hW a) s
  let hWsa := fun a => shiftedBrownian_adapted ℱ (W a) (hWa a) s
  let hWis := fun a => shiftedBrownian_increment_indep ℱ (W a) (hind a) s
  have hKs : StronglyMeasurable[ℱs 0] (K s) := by
    change StronglyMeasurable[ℱ (s+0)] (K s)
    rw [add_zero]
    exact hKa s
  let τ := fun a t ω => K s ω*σ a (s+t) ω
  have hτa a : StronglyAdapted ℱs (τ a) :=
    left_adapted ℱs (K s) hKs (shiftMatrix (σ a) s) (shiftMatrix_adapted ℱ (σ a) (hσa a) s)
  have hτc a : ∀ᵐ ω ∂P, Continuous (fun t => τ a t ω) :=
    left_continuous (K s) (shiftMatrix (σ a) s) (shiftMatrix_continuous (σ a) (hσc a) s)
  have hl := matrix_initial_left_sde hWs ℱs hWsa hWis
    (fun a => shiftMatrix (σ a) s) (fun a => shiftMatrix_adapted ℱ (σ a) (hσa a) s)
    (fun a => shiftMatrix_continuous (σ a) (hσc a) s)
    (K s) hKs (shiftMatrix M s) (shiftMatrix (fun t ω => ν • M t ω) s)
    (shiftMatrix_continuous _ hac s) hshift
  let N := restart M K s
  have hNa := restart_adapted ℱ M K hMa hKa s
  have hNc := restart_continuous M K hMc s
  let η := fun a t ω => forwardDiffusion a (N t ω)
  have hηa a : StronglyAdapted ℱs (η a) := fun t => (continuous_forwardDiffusion a).comp_stronglyMeasurable (hNa t)
  have hηc a : ∀ᵐ ω ∂P, Continuous (fun t => η a t ω) := hNc.mono fun _ hc => (continuous_forwardDiffusion a).comp hc
  have he := coordinateItoSum_congr hWs ℱs hWsa hWis τ η hτa hηa hτc hηc
    (Eventually.of_forall fun ω t a => forwardDiffusion_left (K s ω) (M (s+t) ω) a)
  intro r i j T
  filter_upwards [hl r i j T, he] with ω hl he
  have hd : (fun t ω => K s ω*(ν • M (s+t) ω)) = (fun t ω => ν • N t ω) := by
    funext t ω
    simp only [N, restart, Matrix.mul_smul]
  rw [show (fun t ω => K s ω*shiftMatrix (fun t ω => ν • M t ω) s t ω) =
      (fun t ω => ν • N t ω) from hd] at hl
  exact hl.trans (he T r i j)

end MatrixBougerol.MultiplicativeRestart
