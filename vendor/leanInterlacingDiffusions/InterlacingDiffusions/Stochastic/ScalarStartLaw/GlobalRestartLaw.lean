module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartDeterministic
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelCountable
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelIndependence
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStability
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorStability
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CountableRestartMixture
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RoundedStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartMixtureLimit

/-! Exact whole-path restart on an actual bounded globally Lipschitz scalar
basis, using conditioning on an arbitrary initial event. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))

/-- The deterministic-start law of the actual complete scale paths is
measurable on the product path sigma algebra. -/
theorem measurable_globalScalarSolution_pathLaw
    (Z : ∀ x, GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x) :
    Measurable (fun x => Measure.map (fun ω t => (Z x).path t ω) P) :=
  measurable_path_law_of_coordinate_tendstoInMeasure
    (fun x ω t => (Z x).path t ω)
    (fun x t => (((Z x).adapted t).mono (ℱ.le t)).measurable)
    (fun _ _ h t => globalScalarSolutions_tendstoInMeasure_of_start hσ Z h t)

omit [IsProbabilityMeasure P] in
private theorem tendstoInMeasure_restrict_of_tendstoInMeasure {E : Type*}
    [EDist E] {f : ℕ → Ω → E} {g : Ω → E} (A : Set Ω)
    (h : TendstoInMeasure P f atTop g) : TendstoInMeasure (P.restrict A) f atTop g := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)

include hσb

/-- An actual solution from a square-integrable random start has the
deterministic-start mixture law on each event measurable initially,
when the whole Brownian path is independent of that initial sigma algebra. -/
theorem randomInitialScalarSolution_pathLaw_eq_bind
    (Z : ∀ x, GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x)
    {η : Ω → ℝ} (Y : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσ.continuous η)
    (hη2 : MemLp η 2 P)
    (hIndependent : Indep (MeasurableSpace.comap (fun ω t => B t ω) inferInstance) (ℱ 0) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    Measure.map (fun ω t => Y.path t ω) (P.restrict A) =
      (Measure.map η (P.restrict A)).bind (fun x => Measure.map (fun ω t => (Z x).path t ω) P) := by
  let i (n : ℕ) (ω : Ω) := roundedStartIndex n (η ω)
  let ξ (n : ℕ) (ω : Ω) := roundedStartValue n (i n ω)
  have hi (n) : Measurable[ℱ 0] (i n) :=
    (measurable_roundedStartIndex n).comp Y.initial_stronglyMeasurable.measurable
  have hξ₀ (n) : Measurable[ℱ 0] (ξ n) := (measurable_roundedStartValue n).comp (hi n)
  have hξm (n) : Measurable (ξ n) := (hξ₀ n).mono (ℱ.le 0) le_rfl
  have hηm : Measurable η := (Y.initial_stronglyMeasurable.mono (ℱ.le 0)).measurable
  let X (n : ℕ) : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσ.continuous (ξ n) :=
    countableStartScalarSolution (hi n) (fun j => Z (roundedStartValue n j))
  have hd (n) (ω : Ω) : ‖ξ n ω - η ω‖ ≤ 1 / (n + 1 : ℝ) := by
    rw [norm_sub_rev, Real.norm_eq_abs]
    exact abs_sub_roundedStartValue_le n (η ω)
  have hdLp (n) : MemLp (fun ω => ξ n ω - η ω) 2 P :=
    (memLp_const (1 / (n + 1 : ℝ))).of_le ((hξm n).sub hηm).aestronglyMeasurable (by
      filter_upwards [] with ω
      exact (hd n ω).trans (le_abs_self _))
  have hξ2 (n) : MemLp (ξ n) 2 P := by
    have he : (fun ω => ξ n ω - η ω) + η = ξ n :=
      funext fun ω => by simp only [Pi.add_apply, sub_add_cancel]
    exact he ▸ (hdLp n).add hη2
  have hSq (n) : (∫ ω, (ξ n ω - η ω)^2 ∂P) ≤ (1 / (n + 1 : ℝ))^2 := by
    have he : (∫ _ : Ω, (1 / (n + 1 : ℝ))^2 ∂P) = (1 / (n + 1 : ℝ))^2 := by
      simp [integral_const]
    rw [← he]
    refine integral_mono (hdLp n).integrable_sq (integrable_const _) (fun ω => ?_)
    rw [← sq_abs (ξ n ω - η ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd n ω) _
  have hStart : Tendsto (fun n => ∫ ω, (ξ n ω - η ω)^2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hSq ?_
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
        (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0)).pow 2
  have hClose (t : ℝ≥0) : TendstoInMeasure P (fun n => (X n).path t) atTop (Y.path t) := by
    apply real_tendstoInMeasure_of_mean_square_tendsto
    · exact fun n => (((X n).martingale_memLp_of_bounded C hσb (hξ2 n)).2 t).sub
        ((Y.martingale_memLp_of_bounded C hσb hη2).2 t)
    · refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
        (fun n => randomInitialScalarSolution_squareStability (X n) Y L C hσ hσb (hξ2 n) hη2 t) ?_
      simpa only [mul_zero, zero_mul] using
        (hStart.const_mul 2).mul_const (Real.exp (2 * (L : ℝ)^2 * (t : ℝ)))
  let K (x : ℝ) := Measure.map (fun ω t => (Z x).path t ω) P
  have hK : Measurable K := measurable_globalScalarSolution_pathLaw hσ Z
  have hMix (n : ℕ) :
      Measure.map (fun ω t => (X n).path t ω) (P.restrict A) =
        (Measure.map (ξ n) (P.restrict A)).bind K := by
    have h := countable_select_map_restrict_eq_bind (P := P) (ℱ.le 0) (hi n)
      (X := fun j ω t => (Z (roundedStartValue n j)).path t ω)
      (fun j => Measurable.of_eval (fun t =>
        (((Z (roundedStartValue n j)).adapted t).mono (ℱ.le t)).measurable))
      (fun j => (global_scalar_path_indep hσ hσb (Z (roundedStartValue n j)) hIndependent).symm)
      hA
    change _ = (Measure.map (roundedStartValue n ∘ i n) (P.restrict A)).bind K
    rw [← Measure.map_map (measurable_roundedStartValue n) ((hi n).mono (ℱ.le 0) le_rfl),
      Measure.bind_map (measurable_roundedStartValue n).aemeasurable hK.aemeasurable]
    exact h
  exact pathLaw_eq_bind_of_coordinate_limit
    (fun x ω t => (Z x).path t ω)
    (fun x t => (((Z x).adapted t).mono (ℱ.le t)).measurable) hK
    (fun _ _ h t => globalScalarSolutions_tendstoInMeasure_of_start hσ Z h t)
    ξ η hξm hηm (ae_of_all _ (fun ω => roundedStartValue_tendsto (η ω)))
    (fun n ω t => (X n).path t ω) (fun ω t => Y.path t ω)
    (fun n t => (((X n).adapted t).mono (ℱ.le t)).measurable)
    (fun t => ((Y.adapted t).mono (ℱ.le t)).measurable)
    (fun t => tendstoInMeasure_restrict_of_tendstoInMeasure A (hClose t)) hMix

/-- The conditional law of the literal future of a global scale solution
is its deterministic-start law from the actual state at time `s`. -/
theorem globalScalarSolution_future_pathLaw_eq_bind
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (Z : ∀ x, GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x)
    (x : ℝ) (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    Measure.map (fun ω t => (Z x).path (s+t) ω) (P.restrict A) =
      (Measure.map ((Z x).path s) (P.restrict A)).bind
        (fun y => Measure.map (fun ω t => (Z y).path t ω) P) := by
  let ℱs := shiftedFiltration ℱ s
  let Bs := shiftedBrownian B s
  have h₀ : ℱs 0 = ℱ s := by simp [ℱs, shiftedFiltration]
  let hBs := shiftedBrownian_isBrownian hB s
  let hBsa := shiftedBrownian_adapted ℱ B hBa s
  let hinds := shiftedBrownian_increment_indep ℱ B hind s
  have hnulls (N) (hN : MeasurableSet N) (hNP : P N = 0) : MeasurableSet[ℱs 0] N := by
    rw [h₀]
    exact ℱ.mono bot_le _ (hnull N hN hNP)
  let Y (y : ℝ) : GlobalScalarSolution P Bs hBs ℱs hBsa hinds σ hσ.continuous y :=
    (exists_global_scalar_bounded hBs ℱs hBsa hinds hnulls σ L C hσ hσb y).some
  have hη2 : MemLp ((Z x).path s) 2 P :=
    ((globalScalarSolution_toRandomInitial (Z x)).martingale_memLp_of_bounded C hσb (memLp_const x)).2 s
  have hInd : Indep (MeasurableSpace.comap (fun ω t => Bs t ω) inferInstance) (ℱs 0) P := by
    rw [h₀]
    exact brownianFuture_indep_const hBa hind s
  have hAs : MeasurableSet[ℱs 0] A := h₀.symm ▸ hA
  have hLaw := randomInitialScalarSolution_pathLaw_eq_bind hσ hσb Y
    (globalScalarSolution_shiftedRandomInitial (Z x) s) hη2 hInd hAs
  have hZ (y : ℝ) : Measure.map (fun ω t => (Y y).path t ω) P =
      Measure.map (fun ω t => (Z y).path t ω) P :=
    (global_scalar_path_identDistrib hBs hB ℱs ℱ hBsa hBa hinds hind σ L C hσ hσb y (Y y) (Z y)).map_eq
  simpa only [globalScalarSolution_shiftedRandomInitial, hZ] using hLaw

end InterlacingDiffusions.Stochastic.ScalarStartLaw
