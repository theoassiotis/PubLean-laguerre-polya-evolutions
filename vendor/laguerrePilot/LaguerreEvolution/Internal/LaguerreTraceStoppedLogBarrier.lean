module

public import LaguerreEvolution.Internal.LaguerreTraceGapExit
public import LaguerreEvolution.Internal.LaguerreTraceLogIto
public import LaguerreEvolution.Internal.LaguerreTraceLogValueBounds
import Mathlib.Tactic

/-! Actual source Step 2 logarithmic noncollision barrier below a trace cap.
The probability bound is uniform in the gap regularization; true stopped
means and every derivative/integrability condition are produced from the
actual cutoff coordinate SDE on its original Brownian basis. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_stopped_log_barrier {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ R δ ℓ η κ : ℝ) (hθ : (1/2 : ℝ) ≤ θ)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hδη : δ ≤ η) (hℓη : ℓ ≤ η)
    (hηR : η < R) (hηκ : η ≤ κ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P,∀ t i,0 ≤ X t ω i)
    (hXI : ∀ i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω i))) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hgap0 : ∀ᵐ ω ∂P,∀ i j,i ≠ j → κ ≤ |X 0 ω i-X 0 ω j|)
    (htrace0 : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω) ≤ R) (T : ℝ≥0) :
    P.real (closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T \
      closedPrefixEvent (fun t ω => R-laguerreTrace n (X t ω)) T) ≤
      ((1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*(Real.log R-Real.log κ))/(Real.log R-Real.log η) := by
  let K := (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)
  let F := fun z => jacobiSmoothLogVandermonde n ℓ z-K*Real.log R
  let f := fun t ω => laguerreTraceGapSensor n R η (X t ω)
  let ρ := boundedClosedExitTime f T
  let A := closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T \
    closedPrefixEvent (fun t ω => R-laguerreTrace n (X t ω)) T
  let c₀ := K*(Real.log κ-Real.log R)
  have hη : 0 < η := hδ.trans_le hδη
  have hR : 0 < R := hη.trans hηR
  have hκ : 0 < κ := hη.trans_le hηκ
  have hf : Continuous F := (jacobiSmoothLogVandermonde_contDiff n ℓ hℓ).continuous.sub continuous_const
  have hfa : StronglyAdapted ℱ f := fun t =>
    (laguerreTraceGapSensor_continuous n R η).comp_stronglyMeasurable (hXa t)
  have hfc : ∀ᵐ ω ∂P,Continuous (fun t => f t ω) :=
    hXc.mono fun _ hc => (laguerreTraceGapSensor_continuous n R η).comp hc
  have hAm : MeasurableSet A :=
    ((ℱ.le T) _ (closedPrefixEvent_measurable ℱ _
      (fun t => (jacobiGapSensor_continuous n η).comp_stronglyMeasurable (hXa t)) T)).diff
    ((ℱ.le T) _ (closedPrefixEvent_measurable ℱ _
      (fun t => stronglyMeasurable_const.sub ((laguerreTrace_continuous n).comp_stronglyMeasurable (hXa t))) T))
  obtain ⟨I,_hI,hJm,hJc,_hJ2,hpath⟩ := laguerre_cutoff_logV_ito_martingale n d θ R δ ℓ hR.le hδ hℓ
    B hB ℱ hBa hind hcross hjoint X hXa hXc hXI
  let J := finiteItoDriverSum I Finset.univ
  have hJ0 : J 0=ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [hpath] with ω hω
    have hh := hω 0
    simpa only [sub_self,NNReal.coe_zero,Ioc_self,Measure.restrict_empty,integral_zero_measure,add_zero] using hh.symm
  have hJs := continuous_martingale_closed_exit_mean ℱ f hfa hfc J hJm hJc T
  have hJmean : (∫ ω,J (ρ ω) ω ∂P)=0 :=
    hJs.2.2.trans ((integral_congr_ae hJ0).trans (integral_zero Ω ℝ))
  have hcap : ∀ᵐ ω ∂P, ∀ s ≤ ρ ω,
      X s ω ∈ Icc (0 : Fin n → ℝ) (fun _ => R) := by
    filter_upwards [hXc,hX,hgap0,htrace0] with ω hc hx hg ht s hs
    have hh := laguerre_trace_gap_exit_cap n R η X T ω hc
      (fun i j hij => hηκ.trans (hg i j hij)) ht s hs
    exact ⟨hx s,fun i => (laguerreTrace_coordinate_le n _ (hx s) i).trans hh.2⟩
  have htracecap : ∀ᵐ ω ∂P,laguerreTrace n (X (ρ ω) ω) ≤ R := by
    filter_upwards [hXc,hgap0,htrace0] with ω hc hg ht
    exact (laguerre_trace_gap_exit_cap n R η X T ω hc
      (fun i j hij => hηκ.trans (hg i j hij)) ht (ρ ω) le_rfl).2
  let Z := fun ω => F (X (ρ ω) ω)
  have hZm : AEStronglyMeasurable Z P := by
    have hm := closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc n X hXa hXc T T
    have he (ω) : min T (ρ ω)=ρ ω := min_eq_right (boundedClosedExitTime_le f T ω)
    change AEStronglyMeasurable (fun ω => X (min T (ρ ω)) ω) P at hm
    simp only [he] at hm
    exact hf.comp_aestronglyMeasurable hm
  obtain ⟨CF,hCF⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) (fun _ => R))).exists_bound_of_continuousOn hf.continuousOn
  have hZi : Integrable Z P := by
    apply (integrable_const CF).mono' hZm
    filter_upwards [hcap] with ω hc
    exact hCF _ (hc _ le_rfl)
  have hLower : ∀ᵐ ω ∂P,c₀+J (ρ ω) ω ≤ Z ω := by
    filter_upwards [hpath,hX,hgap0] with ω hp hx hg
    have hd := laguerre_cutoff_log_prefix_rate_integral_nonneg n d θ R δ ℓ η hθ hδ hℓ hδη hℓη X T ω hx
    have hi := jacobiSmoothLogVandermonde_initial_lower n ℓ κ hℓ hκ (hℓη.trans hηκ) (X 0 ω) hg
    have he := hp (ρ ω)
    change K*Real.log κ ≤ jacobiSmoothLogVandermonde n ℓ (X 0 ω) at hi
    have hZ : Z ω=jacobiSmoothLogVandermonde n ℓ (X (ρ ω) ω)-K*Real.log R := rfl
    dsimp only [c₀]
    linarith only [hi,hd,he,hZ]
  have hl := integral_mono_ae ((integrable_const c₀).add hJs.1) hZi hLower
  simp only [Pi.add_apply] at hl
  rw [integral_add (integrable_const _) hJs.1,hJmean] at hl
  simp only [integral_const,probReal_univ,one_smul,add_zero] at hl
  have hAi : Integrable (A.indicator (fun _ => Real.log η-Real.log R)) P :=
    (integrable_const _).indicator hAm
  have hUpper : ∀ᵐ ω ∂P,Z ω ≤ A.indicator (fun _ => Real.log η-Real.log R) ω := by
    filter_upwards [hXc,hX,hgap0,htrace0,htracecap] with ω hc hx hg ht htc
    by_cases hh : ω ∈ A
    · rw [Set.indicator_of_mem hh]
      obtain ⟨i,j,hij,hgap⟩ := laguerre_trace_gap_exit_pair_contact n R η X T ω hc
        (fun i j hij => hηκ.trans (hg i j hij)) ht hh.1 hh.2
      have hp := smoothLogV_trace_cap_centered_le_pair n ℓ R hℓ hR (hℓη.trans hηR.le)
        (X (ρ ω) ω) (hx _) htc i j hij
      have he := (jacobiSmoothLogGap_log_jets ℓ hℓ _ (show ℓ ≤
          |X (ρ ω) ω i-X (ρ ω) ω j| by rw [hgap]; exact hℓη)).1
      change Z ω ≤ _ at hp
      exact hp.trans_eq (by rw [he,hgap])
    · rw [Set.indicator_of_notMem hh]
      exact smoothLogV_trace_cap_centered_nonpos n ℓ R hℓ hR (hℓη.trans hηR.le) _ (hx _) htc
  have hu := integral_mono_ae hZi hAi hUpper
  rw [integral_indicator_const _ hAm,smul_eq_mul] at hu
  change P.real A ≤ (K*(Real.log R-Real.log κ))/(Real.log R-Real.log η)
  apply (le_div_iff₀ (sub_pos.mpr (Real.log_lt_log hη hηR))).mpr
  dsimp only [c₀] at hl
  linarith only [hl,hu]

end LaguerreGeneral.Internal
