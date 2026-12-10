module

public import MatrixBougerol.MultiplicativeRestart
public import MatrixBougerol.MultiplicativeRestartNatural

/-! Future-driver-natural versions of the actual deterministic restart.
All shifted Brownian and mixed-variation model data are proved from the
original genuine model. No restart equation or natural adaptation is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MultiplicativeRestart MatrixBougerol.MultiplicativeRestartNatural

namespace MatrixBougerol.MultiplicativeRestartVersion

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem shifted_driver_measurable
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (mW : ∀ a t, Measurable (W a t))
    (s : ℝ≥0) (a : n × n × Bool) (t : ℝ≥0) :
    Measurable (shiftedBrownian (W a) s t) := (mW a (s+t)).sub (mW a s)

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem shifted_driver_path_indep
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ)
    (hpath : iIndepFun (fun a ω t => W a t ω) P) (s : ℝ≥0) :
    iIndepFun (fun a ω t => shiftedBrownian (W a) s t ω) P := by
  exact hpath.comp (fun _ (f : ℝ≥0 → ℝ) t => f (s+t)-f s)
    (fun _ => Measurable.of_eval fun t => (measurable_pi_apply (s+t)).sub (measurable_pi_apply s))

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem shifted_cross
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ)
    (hcross : ∀ a b, a ≠ b → ∀ u v, u ≤ v →
      IndepFun (fun ω => W a v ω-W a u ω) (fun ω => W b v ω-W b u ω) P)
    (s : ℝ≥0) (a b : n × n × Bool) (hab : a ≠ b) (u v : ℝ≥0) (huv : u ≤ v) :
    IndepFun (fun ω => shiftedBrownian (W a) s v ω-shiftedBrownian (W a) s u ω)
      (fun ω => shiftedBrownian (W b) s v ω-shiftedBrownian (W b) s u ω) P := by
  have he (a : n × n × Bool) :
      (fun ω => shiftedBrownian (W a) s v ω-shiftedBrownian (W a) s u ω) =
        (fun ω => W a (s+v) ω-W a (s+u) ω) := by funext ω; unfold shiftedBrownian; ring
  rw [he a, he b]
  exact hcross a b hab (s+u) (s+v) (add_le_add le_rfl huv)

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem shifted_joint
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (hjoint : ∀ a b, a ≠ b → ∀ u v, u ≤ v → Indep (MeasurableSpace.comap
      (fun ω => (W a v ω-W a u ω, W b v ω-W b u ω)) inferInstance) (ℱ u) P)
    (s : ℝ≥0) (a b : n × n × Bool) (hab : a ≠ b) (u v : ℝ≥0) (huv : u ≤ v) :
    Indep (MeasurableSpace.comap (fun ω =>
      (shiftedBrownian (W a) s v ω-shiftedBrownian (W a) s u ω,
        shiftedBrownian (W b) s v ω-shiftedBrownian (W b) s u ω)) inferInstance)
      (shiftedFiltration ℱ s u) P := by
  have he : (fun ω =>
      (shiftedBrownian (W a) s v ω-shiftedBrownian (W a) s u ω,
        shiftedBrownian (W b) s v ω-shiftedBrownian (W b) s u ω)) =
      (fun ω => (W a (s+v) ω-W a (s+u) ω,W b (s+v) ω-W b (s+u) ω)) := by
    funext ω
    apply Prod.ext <;> unfold shiftedBrownian <;> ring
  rw [he]
  exact hjoint a b hab (s+u) (s+v) (add_le_add le_rfl huv)

/-- The actual restart has a constructed future-increment-natural version
with its own source equation and equality to the raw ratio at every time on
one full-measure event. All original SDE hypotheses are genuine source data. -/
theorem exists_restart_natural_version
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable (W a t)) (hpath : iIndepFun (fun a ω t => W a t ω) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a p q, p ≤ q → Indep
      (MeasurableSpace.comap (fun ω => W a q ω-W a p ω) inferInstance) (ℱ p) P)
    (hcross : ∀ a b, a ≠ b → ∀ u v, u ≤ v →
      IndepFun (fun ω => W a v ω-W a u ω) (fun ω => W b v ω-W b u ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ u v, u ≤ v → Indep (MeasurableSpace.comap
      (fun ω => (W a v ω-W a u ω, W b v ω-W b u ω)) inferInstance) (ℱ u) P)
    (ν : ℝ) (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hKa : StronglyAdapted ℱ K)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)
    (s : ℝ≥0) (hKM : ∀ᵐ ω ∂P, K s ω*M s ω=1) :
    let Ws := fun a => shiftedBrownian (W a) s
    let hWs := fun a => shiftedBrownian_isBrownian (hW a) s
    let mWs := shifted_driver_measurable W mW s
    let hpathWs := shifted_driver_path_indep W hpath s
    let ℱWs := naturalFiltration mWs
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
      (∀ᵐ ω ∂P, ∀ t, N t ω=K s ω*M (s+t) ω) := by
  dsimp only
  exact exists_natural_forward_version (fun a => shiftedBrownian (W a) s)
    (fun a => shiftedBrownian_isBrownian (hW a) s) (shifted_driver_measurable W mW s)
    (shifted_driver_path_indep W hpath s) (shiftedFiltration ℱ s)
    (fun a => shiftedBrownian_adapted ℱ (W a) (hWa a) s)
    (fun a => shiftedBrownian_increment_indep ℱ (W a) (hind a) s)
    (shifted_cross W hcross s) (shifted_joint W ℱ hjoint s) ν (restart M K s)
    (restart_adapted ℱ M K hMa hKa s) (restart_continuous M K hMc s)
    (restart_zero M K s hKM) (restart_forward_sde W hW ℱ hWa hind ν M K hMa hKa hMc hMI s)

end MatrixBougerol.MultiplicativeRestartVersion
