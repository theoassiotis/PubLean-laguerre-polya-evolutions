module

public import LaguerreEvolution.Internal.LaguerreTraceExit
public import LaguerreEvolution.Internal.LaguerreLogVandermondeGenerator
public import LaguerreEvolution.Internal.LaguerreDriftRegularity
import Mathlib.Tactic

/-! Actual compact trace/gap exit and the cutoff source log-rate before it.
The trace cap controls infinity; the gap cap removes the rational poles. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def laguerreTraceGapSensor (n : ℕ) (R η : ℝ) (z : Fin n → ℝ) : ℝ :=
  min (jacobiGapSensor n η z) (R-laguerreTrace n z)

lemma laguerreTraceGapSensor_continuous (n : ℕ) (R η : ℝ) :
    Continuous (laguerreTraceGapSensor n R η) :=
  (jacobiGapSensor_continuous n η).min (continuous_const.sub (laguerreTrace_continuous n))

lemma laguerreTraceGapSensor_nonneg_iff (n : ℕ) (R η : ℝ) (z : Fin n → ℝ) :
    0 ≤ laguerreTraceGapSensor n R η z ↔
      (∀ i j,i ≠ j → η ≤ |z i-z j|) ∧ laguerreTrace n z ≤ R := by
  simp only [laguerreTraceGapSensor,le_min_iff,jacobiGapSensor_nonneg_iff,sub_nonneg]

lemma laguerre_trace_gap_exit_cap {Ω : Type*} (n : ℕ) (R η : ℝ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => X t ω))
    (hgap0 : ∀ i j,i ≠ j → η ≤ |X 0 ω i-X 0 ω j|)
    (htrace0 : laguerreTrace n (X 0 ω) ≤ R) (s : ℝ≥0)
    (hs : s ≤ boundedClosedExitTime (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω) :
    (∀ i j,i ≠ j → η ≤ |X s ω i-X s ω j|) ∧ laguerreTrace n (X s ω) ≤ R := by
  apply (laguerreTraceGapSensor_nonneg_iff n R η _).mp
  apply boundedClosedExitTime_nonneg_through _ T ω
    ((laguerreTraceGapSensor_continuous n R η).comp hc) _ s hs
  exact (laguerreTraceGapSensor_nonneg_iff n R η _).mpr ⟨hgap0,htrace0⟩

lemma laguerre_trace_gap_exit_pair_contact {Ω : Type*} (n : ℕ) (R η : ℝ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => X t ω))
    (hgap0 : ∀ i j,i ≠ j → η ≤ |X 0 ω i-X 0 ω j|)
    (htrace0 : laguerreTrace n (X 0 ω) ≤ R)
    (hh : ω ∈ closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T)
    (hnot : ω ∉ closedPrefixEvent (fun t ω => R-laguerreTrace n (X t ω)) T) :
    ∃ i j,i ≠ j ∧
      |X (boundedClosedExitTime (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω) ω i-
       X (boundedClosedExitTime (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω) ω j|=η := by
  let f := fun t ω => laguerreTraceGapSensor n R η (X t ω)
  let ρ := boundedClosedExitTime f T ω
  have hfc : Continuous (fun t => f t ω) := (laguerreTraceGapSensor_continuous n R η).comp hc
  have hevent : ω ∈ closedPrefixEvent f T := by
    obtain ⟨s,hs,hgap⟩ := (closedPrefixEvent_iff _ T ω ((jacobiGapSensor_continuous n η).comp hc)).mp hh
    apply (closedPrefixEvent_iff f T ω hfc).mpr
    exact ⟨s,hs,(min_le_left _ _).trans hgap⟩
  have hpos : 0 < R-laguerreTrace n (X ρ ω) := by
    by_contra! hn
    apply hnot
    apply (closedPrefixEvent_iff _ T ω (continuous_const.sub ((laguerreTrace_continuous n).comp hc))).mpr
    exact ⟨ρ,boundedClosedExitTime_le f T ω,hn⟩
  have htouch := boundedClosedExitTime_contact_of_closedPrefixEvent f T ω hfc hevent
  change min (jacobiGapSensor n η (X ρ ω)) (R-laguerreTrace n (X ρ ω)) ≤ 0 at htouch
  have hg : jacobiGapSensor n η (X ρ ω) ≤ 0 := by
    rcases min_le_iff.mp htouch with hh | hh
    · exact hh
    · exact False.elim ((not_le_of_gt hpos) hh)
  obtain ⟨i,j,hij,hijη⟩ := (jacobiGapSensor_nonpos_iff n η _).mp hg
  have hcap := laguerre_trace_gap_exit_cap n R η X T ω hc hgap0 htrace0 ρ le_rfl
  exact ⟨i,j,hij,le_antisymm hijη (hcap.1 i j hij)⟩

lemma laguerre_cutoff_log_ito_rate_nonneg_before_exit {Ω : Type*}
    (n : ℕ) (d θ R δ ℓ η : ℝ) (hθ : (1/2 : ℝ) ≤ θ)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hδη : δ ≤ η) (hℓη : ℓ ≤ η)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ≥0)
    (hX : ∀ i,0 ≤ X s ω i)
    (hs : s < boundedClosedExitTime (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω) :
    0 ≤ (∑ i,vectorPartial (jacobiSmoothLogVandermonde n ℓ) i (X s ω)*
        laguerreDriftRegularization n d θ R δ (X s ω) i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (jacobiSmoothLogVandermonde n ℓ) i i (X s ω)*
        laguerreItoDiffusion (laguerreClip R (X s ω i))^2) := by
  have hh := boundedClosedExitTime_before (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω s hs
  obtain ⟨hg,ht⟩ := lt_min_iff.mp hh
  have hgap := (jacobiGapSensor_pos_iff n η (X s ω)).mp hg
  have hcap (i : Fin n) : X s ω i ∈ Icc (0 : ℝ) R :=
    ⟨hX i,(laguerreTrace_coordinate_le n _ hX i).trans (by linarith only [ht])⟩
  have he := laguerreDriftRegularization_eq_source n d θ R δ hδ (X s ω) hcap
    (fun i j hij => hδη.trans (hgap i j hij).le)
  simp only [he,laguerreClip_eq_self R _ (hcap _)]
  exact laguerre_logV_source_ito_nonneg n d θ ℓ hθ hℓ (X s ω) hX
    (fun i j hij => hℓη.trans (hgap i j hij).le)

lemma laguerre_cutoff_log_prefix_rate_integral_nonneg {Ω : Type*}
    (n : ℕ) (d θ R δ ℓ η : ℝ) (hθ : (1/2 : ℝ) ≤ θ)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hδη : δ ≤ η) (hℓη : ℓ ≤ η)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hX : ∀ s i,0 ≤ X s ω i) :
    0 ≤ ∫ r in Ioc (0 : ℝ)
      ((boundedClosedExitTime (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω : ℝ≥0) : ℝ),
      (∑ i,vectorPartial (jacobiSmoothLogVandermonde n ℓ) i (X r.toNNReal ω)*
        laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (jacobiSmoothLogVandermonde n ℓ) i i (X r.toNNReal ω)*
        laguerreItoDiffusion (laguerreClip R (X r.toNNReal ω i))^2) := by
  let ρ := boundedClosedExitTime (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (ρ : ℝ))] with r hr hne
  have hrNN : r.toNNReal ≤ ρ := Real.toNNReal_le_iff_le_coe.mpr hr.2
  have hrρ : r.toNNReal < ρ := by
    apply lt_of_le_of_ne hrNN
    intro he
    apply hne
    exact (Real.coe_toNNReal r hr.1.le).symm.trans (congrArg (fun q : ℝ≥0 => (q : ℝ)) he)
  exact laguerre_cutoff_log_ito_rate_nonneg_before_exit n d θ R δ ℓ η hθ hδ hℓ hδη hℓη
    X T ω r.toNNReal (hX _) hrρ

end LaguerreGeneral.Internal
