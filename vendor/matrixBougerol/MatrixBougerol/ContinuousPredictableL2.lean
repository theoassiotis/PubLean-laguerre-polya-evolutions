module

public import LaguerreEvolution.Internal.ContinuousLocalItoObject
public import LaguerreEvolution.Internal.RealL2DominatedConvergence
import Mathlib.Tactic

/-!
# Continuous adapted square-integrable predictable inputs

Finite-horizon product-L² integrability replaces a deterministic amplitude
bound. The actual predictable L² class is produced by bounded amplitude
approximations and closedness, not supplied as a construction premise.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.ContinuousPredictableL2

theorem norm_realAmplitudeClip_le (n : ℕ) (x : ℝ) :
    ‖realAmplitudeClip n x‖ ≤ ‖x‖ := by
  by_cases hx : ‖x‖ ≤ (n : ℝ)
  · rw [realAmplitudeClip_eq_of_bound n x hx]
  · exact (realAmplitudeClip_bound n x).trans (le_of_not_ge hx)

theorem realAmplitudeClip_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => realAmplitudeClip n x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  exact (realAmplitudeClip_eq_of_bound n x
    ((Nat.le_ceil ‖x‖).trans (by exact_mod_cast hn))).symm

theorem realAmplitudeClip_zero (n : ℕ) : realAmplitudeClip n 0 = 0 :=
  realAmplitudeClip_eq_of_bound n 0 (by simp)

theorem horizonIntegrand_amplitudeClip {Ω : Type*}
    (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) :
    horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T =
      fun z => realAmplitudeClip n (horizonIntegrand K T z) := by
  funext z
  by_cases hz : z ∈ itoTimeWindow T
  · simp only [horizonIntegrand, indicator_of_mem hz]
  · simp only [horizonIntegrand, indicator_of_notMem hz, realAmplitudeClip_zero]

theorem memLp_realAmplitudeClip {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (hf : MemLp f 2 μ) (n : ℕ) :
    MemLp (fun x => realAmplitudeClip n (f x)) 2 μ :=
  hf.of_le ((realAmplitudeClip_continuous n).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_realAmplitudeClip_le n (f x))

theorem realAmplitudeClip_toLp_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (hf : MemLp f 2 μ) :
    Tendsto (fun n => (memLp_realAmplitudeClip f hf n).toLp (fun x => realAmplitudeClip n (f x)))
      atTop (𝓝 (hf.toLp f)) := by
  obtain ⟨hg, hconv⟩ := realL2_dominated_limit
    (fun n x => realAmplitudeClip n (f x)) f f (memLp_realAmplitudeClip f hf) hf
    (fun n => Eventually.of_forall fun x => norm_realAmplitudeClip_le n (f x))
    (Eventually.of_forall fun x => realAmplitudeClip_tendsto (f x))
  exact hconv

/-- An actual continuous adapted integrand with a finite horizon L² norm
belongs to the concrete predictable-simple closure. -/
theorem horizonIntegrand_mem_predictableL2Closure_of_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (hK : MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    hK.toLp (horizonIntegrand K T) ∈ predictableL2Closure ℱ P := by
  have hmem (n : ℕ) :
      (memLp_realAmplitudeClip (horizonIntegrand K T) hK n).toLp
        (fun z => realAmplitudeClip n (horizonIntegrand K T z)) ∈ predictableL2Closure ℱ P := by
    have hna : StronglyAdapted ℱ (fun t ω => realAmplitudeClip n (K t ω)) :=
      fun t => (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa t)
    have hnc : ∀ᵐ ω ∂P, Continuous (fun t => realAmplitudeClip n (K t ω)) :=
      hKc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
    have hnb : ∀ᵐ ω ∂P, ∀ t, ‖realAmplitudeClip n (K t ω)‖ ≤ ((n : ℝ≥0) : ℝ) :=
      Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω)
    have hm := horizonIntegrand_mem_predictableL2Closure ℱ
      (fun t ω => realAmplitudeClip n (K t ω)) hna hnc n T hnb
    have hfn : horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T =ᵐ[volume.prod P]
        (fun z => realAmplitudeClip n (horizonIntegrand K T z)) :=
      Eventually.of_forall fun z => congrFun (horizonIntegrand_amplitudeClip K T n) z
    have heq : (horizonIntegrand_memLp_two ℱ
        (fun t ω => realAmplitudeClip n (K t ω)) hna hnc n T hnb).toLp
        (horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T) =
        (memLp_realAmplitudeClip (horizonIntegrand K T) hK n).toLp
          (fun z => realAmplitudeClip n (horizonIntegrand K T z)) := by
      apply Lp.ext
      exact (horizonIntegrand_memLp_two ℱ
        (fun t ω => realAmplitudeClip n (K t ω)) hna hnc n T hnb).coeFn_toLp.trans
        (hfn.trans (memLp_realAmplitudeClip (horizonIntegrand K T) hK n).coeFn_toLp.symm)
    rw [← heq]
    exact hm
  exact (predictableL2Closure_isClosed ℱ P).mem_of_tendsto
    (realAmplitudeClip_toLp_tendsto (horizonIntegrand K T) hK)
    (Eventually.of_forall hmem)

/-- The literal L² class of the horizon integrand, with proved membership. -/
noncomputable def continuousPredictableL2Input
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (hK : MemLp (horizonIntegrand K T) 2 (volume.prod P)) : predictableL2Closure ℱ P :=
  ⟨hK.toLp (horizonIntegrand K T),
    horizonIntegrand_mem_predictableL2Closure_of_memLp ℱ K hKa hKc T hK⟩

theorem continuousPredictableL2Input_coeFn
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (hK : MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    ((continuousPredictableL2Input ℱ K hKa hKc T hK).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand K T := hK.coeFn_toLp

theorem predictable_amplitudeClip_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hK : MemLp (horizonIntegrand K T) 2 (volume.prod P))
    (H : ℕ → predictableL2Closure ℱ P) (G : predictableL2Closure ℱ P)
    (hH : ∀ n, ((H n).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => realAmplitudeClip n (K t ω)) T)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T) :
    Tendsto H atTop (𝓝 G) := by
  have hgc : hK.toLp (horizonIntegrand K T) = G.val :=
    Lp.ext (hK.coeFn_toLp.trans hG.symm)
  have hfc (n) : (memLp_realAmplitudeClip (horizonIntegrand K T) hK n).toLp
      (fun z => realAmplitudeClip n (horizonIntegrand K T z)) = (H n).val := by
    have hH' : ((H n).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        (fun z => realAmplitudeClip n (horizonIntegrand K T z)) :=
      (hH n).trans (Eventually.of_forall fun z => congrFun (horizonIntegrand_amplitudeClip K T n) z)
    exact Lp.ext ((memLp_realAmplitudeClip (horizonIntegrand K T) hK n).coeFn_toLp.trans hH'.symm)
  have hc := realAmplitudeClip_toLp_tendsto (horizonIntegrand K T) hK
  simp only [hgc, hfc] at hc
  exact tendsto_subtype_rng.mpr hc

/-- The previously constructed local continuous integral has the actual
terminal L² integral class whenever the finite-horizon integrand is L². -/
theorem continuousLocalIto_terminal_of_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (hK : MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    continuousLocalIto hB ℱ hBa hind K hKa hKc T =ᵐ[P]
      itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
        (continuousPredictableL2Input ℱ K hKa hKc T hK) := by
  obtain ⟨_, _, I, hIf, hchar⟩ := continuousLocalIto_spec hB ℱ hBa hind K hKa hKc
  choose H hH hI using fun n => (hIf n).2.2.2.2 T
  let G := continuousPredictableL2Input ℱ K hKa hKc T hK
  have hHG : Tendsto H atTop (𝓝 G) := predictable_amplitudeClip_tendsto ℱ K T hK H G hH
    (continuousPredictableL2Input_coeFn ℱ K hKa hKc T hK)
  have hconv : TendstoInMeasure P (fun n => I n T) atTop
      (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G) :=
    TendstoInMeasure.congr (fun n => (hI n).symm) ae_eq_rfl
      (tendstoInMeasure_of_tendsto_Lp
        (itoTerminalIsometry_tendsto hB.toIsPreBrownianReal ℱ hBa hind atTop H G hHG))
  have hpoint : ∀ᵐ ω ∂P, Tendsto (fun n => I n T ω) atTop
      (𝓝 (continuousLocalIto hB ℱ hBa hind K hKa hKc T ω)) := by
    filter_upwards [hchar, hKc] with ω hω hc
    obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
      hc.continuousOn
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈D⌉₊] with n hn
    apply hω T n _ T le_rfl
    intro s hs
    exact (hD s ⟨bot_le, hs⟩).trans ((Nat.le_ceil D).trans (by exact_mod_cast hn))
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae
      (fun n => ((hIf n).1 T).mono (ℱ.le T) |>.aestronglyMeasurable) hpoint) hconv

theorem continuousLocalIto_memLp_of_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (hK : MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    MemLp (continuousLocalIto hB ℱ hBa hind K hKa hKc T) 2 P :=
  (Lp.memLp _).ae_eq (continuousLocalIto_terminal_of_memLp hB ℱ hBa hind K hKa hKc T hK).symm

theorem continuousLocalIto_energy_of_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (hK : MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc T ω ^ 2 ∂P) =
      ∫ z, horizonIntegrand K T z ^ 2 ∂volume.prod P := by
  let G := continuousPredictableL2Input ℱ K hKa hKc T hK
  calc
    _ = ∫ ω, itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G ω ^ 2 ∂P :=
      integral_congr_ae ((continuousLocalIto_terminal_of_memLp hB ℱ hBa hind K hKa hKc T hK).mono
        fun _ h => congrArg (fun x : ℝ => x ^ 2) h)
    _ = ∫ z, G.val z ^ 2 ∂volume.prod P := itoTerminalIsometry_energy hB.toIsPreBrownianReal ℱ hBa hind G
    _ = _ := integral_congr_ae ((continuousPredictableL2Input_coeFn ℱ K hKa hKc T hK).mono
      fun _ h => congrArg (fun x : ℝ => x ^ 2) h)

theorem continuousPredictableL2Input_truncate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (S T : ℝ≥0) (hST : S ≤ T)
    (hS : MemLp (horizonIntegrand K S) 2 (volume.prod P))
    (hT : MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    predictableL2Truncate ℱ P S (continuousPredictableL2Input ℱ K hKa hKc T hT) =
      continuousPredictableL2Input ℱ K hKa hKc S hS := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [predictableL2Truncate_coeFn ℱ P S (continuousPredictableL2Input ℱ K hKa hKc T hT),
    continuousPredictableL2Input_coeFn ℱ K hKa hKc T hT,
    continuousPredictableL2Input_coeFn ℱ K hKa hKc S hS] with z htr hzT hzS
  rw [htr, hzS]
  by_cases hz : z ∈ itoTimeWindow S
  · have hz' : z ∈ itoTimeWindow T := by
      change (0 : ℝ) < z.1 ∧ z.1 ≤ (T : ℝ)
      change (0 : ℝ) < z.1 ∧ z.1 ≤ (S : ℝ) at hz
      exact ⟨hz.1, hz.2.trans (by exact_mod_cast hST)⟩
    rw [indicator_of_mem hz, hzT]
    simp only [horizonIntegrand, indicator_of_mem hz, indicator_of_mem hz']
  · simp only [indicator_of_notMem hz, horizonIntegrand]

theorem itoL2Process_ae_eq_continuousLocalIto_of_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (S T : ℝ≥0) (hST : S ≤ T)
    (hS : MemLp (horizonIntegrand K S) 2 (volume.prod P))
    (hT : MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    itoL2Process hB.toIsPreBrownianReal ℱ hBa hind
      (continuousPredictableL2Input ℱ K hKa hKc T hT) S =ᵐ[P]
        continuousLocalIto hB ℱ hBa hind K hKa hKc S := by
  have h := itoL2Process_ae_eq_value hB.toIsPreBrownianReal ℱ hBa hind
    (continuousPredictableL2Input ℱ K hKa hKc T hT) S
  change itoL2Process hB.toIsPreBrownianReal ℱ hBa hind _ S =ᵐ[P]
    itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind
      (predictableL2Truncate ℱ P S (continuousPredictableL2Input ℱ K hKa hKc T hT)) at h
  rw [continuousPredictableL2Input_truncate ℱ K hKa hKc S T hST hS hT] at h
  exact h.trans (continuousLocalIto_terminal_of_memLp hB ℱ hBa hind K hKa hKc S hS).symm

/-- Finite expected energy on every finite horizon upgrades the actual local
continuous integral to a true martingale in the original filtration. -/
theorem continuousLocalIto_martingale_of_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hK : ∀ T, MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    Martingale (continuousLocalIto hB ℱ hBa hind K hKa hKc) ℱ P := by
  refine ⟨(continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1, ?_⟩
  intro S T hST
  let G := continuousPredictableL2Input ℱ K hKa hKc T (hK T)
  have heqS := itoL2Process_ae_eq_continuousLocalIto_of_memLp
    hB ℱ hBa hind K hKa hKc S T hST (hK S) (hK T)
  have heqT := itoL2Process_ae_eq_continuousLocalIto_of_memLp
    hB ℱ hBa hind K hKa hKc T T le_rfl (hK T) (hK T)
  exact (condExp_congr_ae heqT.symm).trans
    (((itoL2Process_martingale hB.toIsPreBrownianReal ℱ hBa hind G).2 S T hST).trans heqS)

end MatrixBougerol.ContinuousPredictableL2
