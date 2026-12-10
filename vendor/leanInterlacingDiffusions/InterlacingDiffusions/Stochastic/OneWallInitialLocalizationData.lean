module

public import InterlacingDiffusions.Stochastic.OneWallGlobalStieltjes
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! Initial-sigma-field pasting of actual one-wall solutions. Canonical local
integrals agree on each samplewise prefix on which the actual integrands agree.
No integrand equality on other samples is required. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

section Locality
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}

/-- Actual canonical local integrals agree on every samplewise prefix on which
the actual integrands agree, on one event carrying all horizons. -/
theorem continuousLocalIto_prefix_locality_imp (K L : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∀ s ≤ T, K s ω = L s ω) →
      ∀ t ≤ T, continuousLocalIto hB ℱ hBa hind K hKa hKc t ω =
        continuousLocalIto hB ℱ hBa hind L hLa hLc t ω := by
  obtain ⟨_, _, I, hIf, hchar⟩ := continuousLocalIto_spec hB ℱ hBa hind L hLa hLc
  let Ln := fun n t ω => realAmplitudeClip n (L t ω)
  have hLna (n) : StronglyAdapted ℱ (Ln n) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hLa t)
  have hLnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Ln n t ω) :=
    hLc.mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hLnb (n) : ∀ᵐ ω ∂P, ∀ t, ‖Ln n t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => realAmplitudeClip_bound _ _
  have hKI (n) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind K hKa hKc
    (Ln n) (hLna n) (hLnc n) n (hLnb n) (I n) (hIf n).2.2.1 (hIf n).2.2.2.2
  filter_upwards [hLc, hchar, ae_all_iff.mpr hKI] with ω hl hc hki T hkl
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hl.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ T) : ‖L s ω‖ ≤ (n : ℝ) :=
    (hC s ⟨bot_le, hs⟩).trans (Nat.le_ceil C)
  have he : ∀ s ≤ T, K s ω = Ln n s ω := fun s hs =>
    (hkl s hs).trans (realAmplitudeClip_eq_of_bound n _ (hb s hs)).symm
  intro t ht
  exact (hki n T he t ht).trans (hc T n hb t ht).symm
end Locality

/-- Selection by an initial measurable integer preserves strong adaptedness. -/
theorem stronglyAdapted_initial_nat_select {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (index : Ω → ℕ) (hi : Measurable[ℱ 0] index)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (hX : ∀ n, StronglyAdapted ℱ (X n)) :
    StronglyAdapted ℱ (fun t ω => X (index ω) t ω) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hi' : Measurable index := hi.mono (ℱ.mono bot_le) le_rfl
  have hm : Measurable (fun p : Ω × ℕ => X p.2 t p.1) :=
    measurable_from_prod_countable_left fun n => (hX n t).measurable
  exact (hm.comp (measurable_id.prodMk hi')).stronglyMeasurable

section Pasting
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {ξ : Ω → ℝ} {l : Ω → C(ℝ≥0, ℝ)}

/-- Pasting on a time-zero measurable countable partition preserves the actual
global equation and the actual local Stieltjes contact certificates. -/
def oneLowerWallGlobalSolution_paste
    (index : Ω → ℕ) (hi : Measurable[ℱ 0] index)
    (ξn : ℕ → Ω → ℝ) (ln : ℕ → Ω → C(ℝ≥0, ℝ))
    (S : ∀ n, OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b (ξn n) (ln n))
    (hξ : ∀ ω, ξn (index ω) ω = ξ ω) (hl : ∀ ω, ln (index ω) ω = l ω)
    (hσ : Continuous σ) (hb : Continuous b) :
    OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (S (index ω)).path t ω
  let R : ℝ≥0 → Ω → ℝ := fun t ω => (S (index ω)).push t ω
  have hXa : StronglyAdapted ℱ X :=
    stronglyAdapted_initial_nat_select ℱ index hi (fun n => (S n).path) (fun n => (S n).adapted)
  have hRa : StronglyAdapted ℱ R :=
    stronglyAdapted_initial_nat_select ℱ index hi (fun n => (S n).push) (fun n => (S n).push_adapted)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
    filter_upwards [ae_all_iff.mpr (fun n => (S n).continuous_path)] with ω h
    exact h (index ω)
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => R t ω) := by
    filter_upwards [ae_all_iff.mpr (fun n => (S n).continuous_push)] with ω h
    exact h (index ω)
  have hKa : StronglyAdapted ℱ (fun t ω => σ (X t ω)) :=
    fun t => hσ.comp_stronglyMeasurable (hXa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => σ (X t ω)) := hXc.mono fun _ h => hσ.comp h
  have hIto (n) := continuousLocalIto_prefix_locality_imp (hB := hB) (hBa := hBa) (hind := hind)
    (fun t ω => σ ((S n).path t ω)) (fun t ω => σ (X t ω))
    (S n).noise_adapted hKa (S n).noise_continuous hKc
  refine {
    path := X
    push := R
    adapted := hXa
    push_adapted := hRa
    initial := fun ω => ((S (index ω)).initial ω).trans (hξ ω)
    push_zero := fun ω => (S (index ω)).push_zero ω
    continuous_path := hXc
    continuous_push := hRc
    monotone_push := ?_
    wall_bound := ?_
    local_regulator := ?_
    noise_adapted := hKa
    noise_continuous := hKc
    drift_integrable := ?_
    integral_equation := ?_ }
  · filter_upwards [ae_all_iff.mpr (fun n => (S n).monotone_push)] with ω h
    exact h (index ω)
  · filter_upwards [ae_all_iff.mpr (fun n => (S n).wall_bound)] with ω h t
    have hh := h (index ω) t
    rw [hl ω] at hh
    exact hh
  · filter_upwards [ae_all_iff.mpr (fun n => (S n).local_regulator)] with ω h T
    obtain ⟨k,hc,h0,hk,hcontact⟩ := h (index ω) T
    refine ⟨k,hc,h0,hk,?_⟩
    filter_upwards [hcontact] with t ht
    exact ht.trans (congrArg (fun w : C(ℝ≥0, ℝ) => w t) (hl ω))
  · filter_upwards [hXc] with ω hc s t
    exact ((hb.comp hc).comp continuous_real_toNNReal).intervalIntegrable s t
  · filter_upwards [ae_all_iff.mpr (fun n => (S n).integral_equation),
      ae_all_iff.mpr hIto] with ω he hiω T
    have h := he (index ω) T
    have hI := hiω (index ω) T (fun s _ => rfl) T le_rfl
    rw [hξ ω] at h
    exact h.trans hI
end Pasting
end InterlacingDiffusions.Stochastic
