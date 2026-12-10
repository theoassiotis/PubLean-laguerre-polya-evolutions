module

public import LaguerreEvolution.Internal.ContinuousFiniteEnergyAdaptedInput
public import LaguerreEvolution.Internal.ItoCutoffEnergy
public import LaguerreEvolution.Internal.BoundedItoMomentBounds
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! Finite expected horizon energy upgrades the canonical continuous local
integral to its actual terminal L² isometry and a true martingale. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}
variable (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
variable (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
variable (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))

set_option backward.isDefEq.respectTransparency false in
lemma continuousLocalIto_eq_finiteEnergy_terminal (T : ℝ≥0)
    (henergy : Integrable (fun z => horizonIntegrand K T z ^ 2) (volume.prod P)) :
    continuousLocalIto hB ℱ hBa hind K hKa hKc T =ᵐ[P]
      itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
        (finiteEnergyAdaptedInput ℱ K hKa hKc T henergy) := by
  obtain ⟨_hIa,_hIc,I,hIf,hchar⟩ := continuousLocalIto_spec hB ℱ hBa hind K hKa hKc
  have hIN (n : ℕ) : I n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
      (clippedAdaptedInput ℱ K hKa hKc T n) := by
    obtain ⟨H,hH,hIH⟩ := (hIf n).2.2.2.2 T
    have he : H = clippedAdaptedInput ℱ K hKa hKc T n :=
      Subtype.ext (Lp.ext (hH.trans (clippedAdaptedInput_coeFn ℱ K hKa hKc T n).symm))
    simpa only [he] using hIH
  have hpoint : ∀ᵐ ω ∂P, Tendsto (fun n => I n T ω) atTop
      (𝓝 (continuousLocalIto hB ℱ hBa hind K hKa hKc T ω)) := by
    filter_upwards [hchar,hKc] with ω hω hc
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈C⌉₊] with n hn
    exact hω T n (fun s hs => (hC s ⟨bot_le,hs⟩).trans
      ((Nat.le_ceil C).trans (Nat.cast_le.mpr hn))) T le_rfl
  have hpoint' : ∀ᵐ ω ∂P, Tendsto
      (fun n => itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
        (clippedAdaptedInput ℱ K hKa hKc T n) ω) atTop
      (𝓝 (continuousLocalIto hB ℱ hBa hind K hKa hKc T ω)) := by
    filter_upwards [hpoint,ae_all_iff.mpr hIN] with ω hω hn
    exact hω.congr' (Eventually.of_forall hn)
  have hconv := itoTerminalIsometry_tendsto hB.toIsPreBrownianReal ℱ hBa hind atTop
    (clippedAdaptedInput ℱ K hKa hKc T) (finiteEnergyAdaptedInput ℱ K hKa hKc T henergy)
    (finiteEnergyAdaptedInput_spec ℱ K hKa hKc T henergy).2
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun n => (Lp.memLp _).aestronglyMeasurable) hpoint')
    (tendstoInMeasure_of_tendsto_Lp hconv)

lemma continuousLocalIto_own_terminal_of_finiteEnergy
    (henergy : ∀ T, Integrable (fun z => horizonIntegrand K T z ^ 2) (volume.prod P)) :
    ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
      continuousLocalIto hB ℱ hBa hind K hKa hKc T =ᵐ[P]
        itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  intro T
  exact ⟨finiteEnergyAdaptedInput ℱ K hKa hKc T (henergy T),
    (finiteEnergyAdaptedInput_spec ℱ K hKa hKc T (henergy T)).1,
    continuousLocalIto_eq_finiteEnergy_terminal hB ℱ hBa hind K hKa hKc T (henergy T)⟩

lemma continuousLocalIto_memLp_of_finiteEnergy (T : ℝ≥0)
    (henergy : Integrable (fun z => horizonIntegrand K T z ^ 2) (volume.prod P)) :
    MemLp (continuousLocalIto hB ℱ hBa hind K hKa hKc T) 2 P :=
  (Lp.memLp _).ae_eq
    (continuousLocalIto_eq_finiteEnergy_terminal hB ℱ hBa hind K hKa hKc T henergy).symm

set_option backward.isDefEq.respectTransparency false in
lemma martingale_of_own_ito_terminal_characterization
    (I : ℝ≥0 → Ω → ℝ) (hIa : StronglyAdapted ℱ I)
    (hI : ∀ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
      I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) :
    Martingale I ℱ P := by
  refine ⟨hIa, ?_⟩
  intro s t hst
  obtain ⟨Hs,hHs,hIs⟩ := hI s
  obtain ⟨Ht,hHt,hIt⟩ := hI t
  have htr : predictableL2Truncate ℱ P s Ht = Hs := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [predictableL2Truncate_coeFn ℱ P s Ht,hHt,hHs] with z hz ht hs
    rw [hz]
    by_cases hzs : z ∈ itoTimeWindow s
    · have hzt : z ∈ itoTimeWindow t :=
        ⟨hzs.1,hzs.2.trans (show (s : ℝ) ≤ t from hst)⟩
      simp only [ht,hs,horizonIntegrand,indicator_of_mem hzt,indicator_of_mem hzs]
    · simp only [hs,horizonIntegrand,indicator_of_notMem hzs]
  have hce := itoL2Process_ae_eq_value hB.toIsPreBrownianReal ℱ hBa hind Ht s
  have hval : itoL2Value hB.toIsPreBrownianReal ℱ hBa hind s Ht =
      itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind Hs := by
    change itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
      (predictableL2Truncate ℱ P s Ht) = _
    rw [htr]
  rw [hval] at hce
  exact (condExp_congr_ae hIt).trans (hce.trans hIs.symm)

lemma continuousLocalIto_martingale_of_finiteEnergy
    (henergy : ∀ T, Integrable (fun z => horizonIntegrand K T z ^ 2) (volume.prod P)) :
    Martingale (continuousLocalIto hB ℱ hBa hind K hKa hKc) ℱ P :=
  martingale_of_own_ito_terminal_characterization hB ℱ hBa hind K
    (continuousLocalIto hB ℱ hBa hind K hKa hKc)
    (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1
    (continuousLocalIto_own_terminal_of_finiteEnergy hB ℱ hBa hind K hKa hKc henergy)

lemma continuousLocalIto_zero_mean_of_finiteEnergy
    (henergy : ∀ T, Integrable (fun z => horizonIntegrand K T z ^ 2) (volume.prod P)) :
    ∀ T, (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc T ω ∂P) = 0 :=
  ito_terminal_characterization_zero_mean hB.toIsPreBrownianReal ℱ hBa hind K
    (continuousLocalIto hB ℱ hBa hind K hKa hKc)
    (continuousLocalIto_martingale_of_finiteEnergy hB ℱ hBa hind K hKa hKc henergy)
    (continuousLocalIto_own_terminal_of_finiteEnergy hB ℱ hBa hind K hKa hKc henergy)

lemma continuousLocalIto_energy_of_finiteEnergy (T : ℝ≥0)
    (henergy : Integrable (fun z => horizonIntegrand K T z ^ 2) (volume.prod P)) :
    (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc T ω ^ 2 ∂P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, K r.toNNReal ω ^ 2 ∂P := by
  calc
    _ = ∫ ω, itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
        (finiteEnergyAdaptedInput ℱ K hKa hKc T henergy) ω ^ 2 ∂P :=
      integral_congr_ae ((continuousLocalIto_eq_finiteEnergy_terminal hB ℱ hBa hind K hKa hKc T henergy).mono
        fun _ h => congrArg (fun r : ℝ => r ^ 2) h)
    _ = _ := ito_terminal_cutoff_energy_time hB.toIsPreBrownianReal ℱ hBa hind K T
      (finiteEnergyAdaptedInput ℱ K hKa hKc T henergy)
      (finiteEnergyAdaptedInput_spec ℱ K hKa hKc T henergy).1

end LaguerreGeneral.Internal
