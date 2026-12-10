module

public import LaguerreEvolution.Internal.ContinuousLocalItoObject
public import LaguerreEvolution.Internal.RealL2DominatedConvergence
import Mathlib.Tactic

/-! Actual predictable-closure inputs for continuous adapted integrands with
finite expected horizon energy. Raw joint measurability is a proved output. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

lemma realAmplitudeClip_norm_le (n : ℕ) (x : ℝ) : ‖realAmplitudeClip n x‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
  constructor
  · apply le_max_of_le_right
    exact le_min (by linarith [abs_nonneg x, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (neg_abs_le x)
  · exact max_le (by linarith [abs_nonneg x, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      ((min_le_right (n : ℝ) x).trans (le_abs_self x))

lemma realAmplitudeClip_tendsto (x : ℝ) :
    Tendsto (fun n => realAmplitudeClip n x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  exact (realAmplitudeClip_eq_of_bound n x
    ((Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn))).symm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def clippedAdaptedInput (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0) (n : ℕ) :
    predictableL2Closure ℱ P :=
  continuousAdaptedInput ℱ (fun t ω => realAmplitudeClip n (K t ω))
    (fun t => (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t))
    (hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h) n T
    (Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω))

lemma clippedAdaptedInput_coeFn (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0) (n : ℕ) :
    ((clippedAdaptedInput ℱ K hKa hKc T n).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T :=
  continuousAdaptedInput_coeFn _ _ _ _ _ _ _

lemma clipped_horizon_tendsto (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (z : ℝ × Ω) :
    Tendsto (fun n => horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T z)
      atTop (𝓝 (horizonIntegrand K T z)) := by
  by_cases hz : z ∈ itoTimeWindow T
  · simpa only [horizonIntegrand,indicator_of_mem hz] using realAmplitudeClip_tendsto (K z.1.toNNReal z.2)
  · simp only [horizonIntegrand,indicator_of_notMem hz]
    exact tendsto_const_nhds

lemma horizonIntegrand_aestronglyMeasurable_of_continuous_adapted
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0) :
    AEStronglyMeasurable (horizonIntegrand K T) (volume.prod P) := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((Lp.memLp (clippedAdaptedInput ℱ K hKa hKc T n).val).ae_eq
      (clippedAdaptedInput_coeFn ℱ K hKa hKc T n)).aestronglyMeasurable)
  exact Eventually.of_forall (clipped_horizon_tendsto K T)

set_option backward.isDefEq.respectTransparency false in
lemma exists_finiteEnergyAdaptedInput (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (henergy : Integrable (fun z => horizonIntegrand K T z ^ 2) (volume.prod P)) :
    ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
      Tendsto (clippedAdaptedInput ℱ K hKa hKc T) atTop (𝓝 H) := by
  let F := fun n => horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T
  have hF (n) : MemLp (F n) 2 (volume.prod P) :=
    (Lp.memLp (clippedAdaptedInput ℱ K hKa hKc T n).val).ae_eq
      (clippedAdaptedInput_coeFn ℱ K hKa hKc T n)
  have hK : MemLp (horizonIntegrand K T) 2 (volume.prod P) :=
    (memLp_two_iff_integrable_sq
      (horizonIntegrand_aestronglyMeasurable_of_continuous_adapted ℱ K hKa hKc T)).mpr henergy
  have hb (n) : ∀ᵐ z ∂volume.prod P, ‖F n z‖ ≤ ‖horizonIntegrand K T z‖ := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ itoTimeWindow T
    · simpa only [F,horizonIntegrand,indicator_of_mem hz] using realAmplitudeClip_norm_le n (K z.1.toNNReal z.2)
    · simp only [F,horizonIntegrand,indicator_of_notMem hz,norm_zero,le_refl]
  obtain ⟨hG,hconv⟩ := realL2_dominated_limit F (horizonIntegrand K T) (horizonIntegrand K T)
    hF hK hb (Eventually.of_forall (clipped_horizon_tendsto K T))
  have he (n) : (hF n).toLp (F n) = (clippedAdaptedInput ℱ K hKa hKc T n).val :=
    Lp.ext ((hF n).coeFn_toLp.trans (clippedAdaptedInput_coeFn ℱ K hKa hKc T n).symm)
  simp only [he] at hconv
  have hmem := (predictableL2Closure_isClosed ℱ P).mem_of_tendsto hconv
    (Eventually.of_forall fun n => (clippedAdaptedInput ℱ K hKa hKc T n).property)
  exact ⟨⟨hG.toLp (horizonIntegrand K T),hmem⟩,hG.coeFn_toLp,tendsto_subtype_rng.mpr hconv⟩

noncomputable def finiteEnergyAdaptedInput (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (henergy : Integrable (fun z => horizonIntegrand K T z ^ 2) (volume.prod P)) :
    predictableL2Closure ℱ P :=
  (exists_finiteEnergyAdaptedInput ℱ K hKa hKc T henergy).choose

lemma finiteEnergyAdaptedInput_spec (ℱ : Filtration ℝ≥0 mΩ)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (henergy : Integrable (fun z => horizonIntegrand K T z ^ 2) (volume.prod P)) :
    ((finiteEnergyAdaptedInput ℱ K hKa hKc T henergy).val : ℝ × Ω → ℝ)
        =ᵐ[volume.prod P] horizonIntegrand K T ∧
      Tendsto (clippedAdaptedInput ℱ K hKa hKc T) atTop
        (𝓝 (finiteEnergyAdaptedInput ℱ K hKa hKc T henergy)) :=
  (exists_finiteEnergyAdaptedInput ℱ K hKa hKc T henergy).choose_spec

end LaguerreGeneral.Internal
