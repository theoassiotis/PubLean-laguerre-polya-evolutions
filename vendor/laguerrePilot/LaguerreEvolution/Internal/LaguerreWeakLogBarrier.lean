module

public import LaguerreEvolution.Internal.NEWLaguerreTraceCompactTest
public import LaguerreEvolution.Internal.LaguerreTraceGapExit
public import LaguerreEvolution.Internal.LaguerreTraceLogValueBounds
public import LaguerreEvolution.Internal.JacobiSymmetricLogBarrier
import Mathlib.Tactic

/-! Post-deterministic-time logarithmic barriers for the actual weak limit,
with a trace cap controlling infinity and original-filtration event weights. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal.ItoTimeShift
namespace LaguerreGeneral.Internal

lemma laguerre_compact_log_generator_nonneg (n : ℕ) (d θ ℓ R : ℝ)
    (hθ : (1/2 : ℝ) ≤ θ) (hℓ : 0 < ℓ) (z : Fin n → ℝ)
    (hz : ∀ i,0 ≤ z i) (ht : laguerreTrace n z ≤ R)
    (hgap : ∀ i j,i ≠ j → ℓ ≤ |z i-z j|) :
    0 ≤ symmetricLaguerreGeneratorExtension n d θ (laguerreCompactLogTest n ℓ R) z := by
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hij
    have hh := hgap i j hij
    rw [he,sub_self,abs_zero] at hh
    exact (not_le_of_gt hℓ) hh
  rw [symmetricLaguerreGeneratorExtension_congr_germ d θ
    (laguerreCompactLogTest_contDiff n ℓ R hℓ)
    (jacobiSmoothLogVandermonde_contDiff n ℓ hℓ)
    (laguerreCompactLogTest_perm n ℓ R)
    (fun σ x => jacobiSmoothLogVandermonde_perm n ℓ x σ)
    (laguerreCompactLogTest_eventually_eq n ℓ R z hz ht)]
  rw [symmetricLaguerreGeneratorExtension_eq_ito_rate n d θ _
    (jacobiSmoothLogVandermonde_contDiff n ℓ hℓ)
    (fun σ x => jacobiSmoothLogVandermonde_perm n ℓ x σ) z hinj hz]
  exact laguerre_logV_source_ito_nonneg n d θ ℓ hθ hℓ z hz hgap

lemma laguerre_compact_log_prefix_integral_nonneg {Ω : Type*}
    (n : ℕ) (d θ ℓ R η : ℝ) (hθ : (1/2 : ℝ) ≤ θ)
    (hℓ : 0 < ℓ) (hℓη : ℓ ≤ η)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hX : ∀ s i,0 ≤ X s ω i) :
    0 ≤ ∫ u in Ioc (0 : ℝ)
      ((boundedClosedExitTime (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω : ℝ≥0) : ℝ),
      symmetricLaguerreGeneratorExtension n d θ (laguerreCompactLogTest n ℓ R) (X u.toNNReal ω) := by
  let ρ := boundedClosedExitTime (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (ρ : ℝ))] with u hu hne
  have huNN : u.toNNReal ≤ ρ := Real.toNNReal_le_iff_le_coe.mpr hu.2
  have huρ : u.toNNReal < ρ := by
    apply lt_of_le_of_ne huNN
    intro he
    apply hne
    exact (Real.coe_toNNReal u hu.1.le).symm.trans (congrArg (fun q : ℝ≥0 => (q : ℝ)) he)
  obtain ⟨hg,ht⟩ := lt_min_iff.mp
    (boundedClosedExitTime_before (fun t ω => laguerreTraceGapSensor n R η (X t ω)) T ω u.toNNReal huρ)
  exact laguerre_compact_log_generator_nonneg n d θ ℓ R hθ hℓ _ (hX _)
    (by linarith only [ht]) (fun i j hij => hℓη.trans ((jacobiGapSensor_pos_iff n η _).mp hg i j hij).le)

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_symmetric_shifted_event_log_barrier
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P,∀ t i,0 ≤ Y t ω i)
    (hTest : ∀ ℓ R : ℝ,0 < ℓ →
      ∃ J : ℝ≥0 → Ω → ℝ,Martingale J ℱ P ∧
        (∀ᵐ ω ∂P,Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P,∀ S,laguerreCompactLogTest n ℓ R (Y S ω)-laguerreCompactLogTest n ℓ R (Y 0 ω)=J S ω+
          ∫ u in Ioc (0 : ℝ) (S : ℝ),symmetricLaguerreGeneratorExtension n d θ
            (laguerreCompactLogTest n ℓ R) (Y u.toNNReal ω))
    (r T : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ r] A)
    (ℓ η κ R : ℝ) (hθ : (1/2 : ℝ) ≤ θ)
    (hℓ : 0 < ℓ) (hℓη : ℓ ≤ η) (hηR : η < R) (hηκ : η ≤ κ)
    (hgap : ∀ᵐ ω ∂P,ω ∈ A → ∀ i j,i ≠ j → κ ≤ |Y r ω i-Y r ω j|)
    (htrace : ∀ᵐ ω ∂P,ω ∈ A → laguerreTrace n (Y r ω) ≤ R) :
    P.real (A ∩ (closedPrefixEvent (fun t ω => jacobiGapSensor n η (Y (r+t) ω)) T \
      closedPrefixEvent (fun t ω => R-laguerreTrace n (Y (r+t) ω)) T)) ≤
      ((1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*(Real.log R-Real.log κ))*P.real A/
        (Real.log R-Real.log η) := by
  let K := (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)
  let F := fun z => laguerreCompactLogTest n ℓ R z-K*Real.log R
  let X := fun t ω => Y (r+t) ω
  let f := fun t ω => laguerreTraceGapSensor n R η (X t ω)
  let ρ := boundedClosedExitTime f T
  let E := closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T \
    closedPrefixEvent (fun t ω => R-laguerreTrace n (X t ω)) T
  let c₀ := K*(Real.log κ-Real.log R)
  have hη : 0 < η := hℓ.trans_le hℓη
  have hR : 0 < R := hη.trans hηR
  have hκ : 0 < κ := hη.trans_le hηκ
  have hf : ContDiff ℝ 2 F := (laguerreCompactLogTest_contDiff n ℓ R hℓ).sub contDiff_const
  have hXa : StronglyAdapted (shiftedFiltration ℱ r) X := fun t => hYa (r+t)
  have hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω) := hYc.mono fun _ hc =>
    hc.comp (continuous_const.add continuous_id)
  have hX : ∀ᵐ ω ∂P,∀ t i,0 ≤ X t ω i := hY.mono fun _ hx t => hx (r+t)
  have hfa : StronglyAdapted (shiftedFiltration ℱ r) f := fun t =>
    (laguerreTraceGapSensor_continuous n R η).comp_stronglyMeasurable (hXa t)
  have hfc : ∀ᵐ ω ∂P,Continuous (fun t => f t ω) := hXc.mono fun _ hc =>
    (laguerreTraceGapSensor_continuous n R η).comp hc
  have hAm : MeasurableSet A := (ℱ.le r) _ hA
  have hEm : MeasurableSet E :=
    ((shiftedFiltration ℱ r |>.le T) _ (closedPrefixEvent_measurable _ _
      (fun t => (jacobiGapSensor_continuous n η).comp_stronglyMeasurable (hXa t)) T)).diff
    ((shiftedFiltration ℱ r |>.le T) _ (closedPrefixEvent_measurable _ _
      (fun t => stronglyMeasurable_const.sub ((laguerreTrace_continuous n).comp_stronglyMeasurable (hXa t))) T))
  obtain ⟨J,hJm,hJc,hpath⟩ := hTest ℓ R hℓ
  let N := A.indicator (fun ω => J (r+ρ ω) ω-J r ω)
  have hNs := shifted_weighted_martingale_closed_exit_mean ℱ J hJm hJc r A hA f hfa hfc T
  have hNi : Integrable N P := hNs.1
  have hNmean : (∫ ω,N ω ∂P)=0 := hNs.2
  let Z₀ := fun ω => F (X (ρ ω) ω)
  let Z := A.indicator Z₀
  have hmin (ω) : min T (ρ ω)=ρ ω := min_eq_right (boundedClosedExitTime_le f T ω)
  have hXm : AEStronglyMeasurable (fun ω => X (ρ ω) ω) P := by
    have hm := closed_exit_stopped_vector_aestronglyMeasurable (shiftedFiltration ℱ r)
      f hfa hfc n X hXa hXc T T
    change AEStronglyMeasurable (fun ω => X (min T (ρ ω)) ω) P at hm
    simpa only [hmin] using hm
  have hZm : AEStronglyMeasurable Z₀ P := hf.continuous.comp_aestronglyMeasurable hXm
  have hcap : ∀ᵐ ω ∂P,ω ∈ A → ∀ s ≤ ρ ω,
      (∀ i j,i ≠ j → η ≤ |X s ω i-X s ω j|) ∧ laguerreTrace n (X s ω) ≤ R := by
    filter_upwards [hXc,hgap,htrace] with ω hc hg ht hh s hs
    apply laguerre_trace_gap_exit_cap n R η X T ω hc _ _ s hs
    · intro i j hij
      exact hηκ.trans (by simpa only [X,add_zero] using hg hh i j hij)
    · simpa only [X,add_zero] using ht hh
  obtain ⟨CF,hCF⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) (fun _ => R))).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hZi : Integrable Z P := by
    apply (integrable_const |CF|).mono' (hZm.indicator hAm)
    filter_upwards [hcap,hX] with ω hc hx
    by_cases hh : ω ∈ A
    · rw [indicator_of_mem hh]
      exact (hCF _ ⟨hx _,fun i => (laguerreTrace_coordinate_le n _ (hx _) i).trans (hc hh _ le_rfl).2⟩).trans (le_abs_self CF)
    · rw [indicator_of_notMem hh,norm_zero]
      exact abs_nonneg CF
  have hLower : ∀ᵐ ω ∂P,A.indicator (fun _ => c₀) ω+N ω ≤ Z ω := by
    filter_upwards [hpath,hYc,hX,hgap,htrace] with ω hp hy hx hg ht
    by_cases hh : ω ∈ A
    · simp only [N,Z,indicator_of_mem hh]
      have hd := laguerre_compact_log_prefix_integral_nonneg n d θ ℓ R η hθ hℓ hℓη X T ω hx
      have hi := jacobiSmoothLogVandermonde_initial_lower n ℓ κ hℓ hκ (hℓη.trans hηκ) (Y r ω) (hg hh)
      have hinit := (laguerreCompactLogTest_eventually_eq n ℓ R (Y r ω) (by simpa only [X,add_zero] using hx 0) (ht hh)).eq_of_nhds
      have hs := continuous_time_integral_deterministic_shift
        (fun t => symmetricLaguerreGeneratorExtension n d θ (laguerreCompactLogTest n ℓ R) (Y t ω))
        ((symmetricLaguerreGeneratorExtension_continuous n d θ _
          (laguerreCompactLogTest_contDiff n ℓ R hℓ)).comp hy) r (ρ ω)
      have he := hp (r+ρ ω)
      have hr := hp r
      change K*Real.log κ ≤ jacobiSmoothLogVandermonde n ℓ (Y r ω) at hi
      change c₀+(J (r+ρ ω) ω-J r ω) ≤ F (Y (r+ρ ω) ω)
      dsimp only [X] at hd
      dsimp only [F,c₀]
      linarith only [hi,hd,hs,he,hr,hinit]
    · simp only [N,Z,indicator_of_notMem hh,zero_add,le_refl]
  have hIi : Integrable (A.indicator (fun _ => c₀)) P := (integrable_const _).indicator hAm
  have hl := integral_mono_ae (hIi.add hNi) hZi hLower
  simp only [Pi.add_apply] at hl
  rw [integral_add hIi hNi,hNmean,integral_indicator_const _ hAm,smul_eq_mul] at hl
  have hUi : Integrable ((A ∩ E).indicator (fun _ => Real.log η-Real.log R)) P :=
    (integrable_const _).indicator (hAm.inter hEm)
  have hUpper : ∀ᵐ ω ∂P,Z ω ≤ (A ∩ E).indicator (fun _ => Real.log η-Real.log R) ω := by
    filter_upwards [hXc,hX,hgap,htrace,hcap] with ω hc hx hg ht hcp
    by_cases hAω : ω ∈ A
    · rw [show Z ω=Z₀ ω from indicator_of_mem hAω _]
      have htc := (hcp hAω _ le_rfl).2
      have htest := (laguerreCompactLogTest_eventually_eq n ℓ R (X (ρ ω) ω) (hx _) htc).eq_of_nhds
      change laguerreCompactLogTest n ℓ R (X (ρ ω) ω)-K*Real.log R ≤ _
      rw [htest]
      by_cases hEω : ω ∈ E
      · rw [indicator_of_mem (show ω ∈ A ∩ E from ⟨hAω,hEω⟩)]
        obtain ⟨i,j,hij,hcontact⟩ := laguerre_trace_gap_exit_pair_contact n R η X T ω hc
          (fun i j hij => hηκ.trans (by simpa only [X,add_zero] using hg hAω i j hij))
          (by simpa only [X,add_zero] using ht hAω) hEω.1 hEω.2
        have hu := smoothLogV_trace_cap_centered_le_pair n ℓ R hℓ hR (hℓη.trans hηR.le) _ (hx _) htc i j hij
        have he := (jacobiSmoothLogGap_log_jets ℓ hℓ _ (show ℓ ≤ |X (ρ ω) ω i-X (ρ ω) ω j| by rw [hcontact];exact hℓη)).1
        exact hu.trans_eq (by rw [he,hcontact])
      · rw [indicator_of_notMem (show ω ∉ A ∩ E from fun hh => hEω hh.2)]
        exact smoothLogV_trace_cap_centered_nonpos n ℓ R hℓ hR (hℓη.trans hηR.le) _ (hx _) htc
    · simp only [Z,indicator_of_notMem hAω,
        indicator_of_notMem (show ω ∉ A ∩ E from fun hh => hAω hh.1),le_refl]
  have hu := integral_mono_ae hZi hUi hUpper
  rw [integral_indicator_const _ (hAm.inter hEm),smul_eq_mul] at hu
  change P.real (A ∩ E) ≤ (K*(Real.log R-Real.log κ))*P.real A/(Real.log R-Real.log η)
  apply (le_div_iff₀ (sub_pos.mpr (Real.log_lt_log hη hηR))).mpr
  dsimp only [c₀] at hl
  nlinarith only [hl,hu]

lemma laguerre_symmetric_shifted_event_collision_null
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P,∀ t i,0 ≤ Y t ω i)
    (hTest : ∀ ℓ R : ℝ,0 < ℓ →
      ∃ J : ℝ≥0 → Ω → ℝ,Martingale J ℱ P ∧
        (∀ᵐ ω ∂P,Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P,∀ S,laguerreCompactLogTest n ℓ R (Y S ω)-laguerreCompactLogTest n ℓ R (Y 0 ω)=J S ω+
          ∫ u in Ioc (0 : ℝ) (S : ℝ),symmetricLaguerreGeneratorExtension n d θ
            (laguerreCompactLogTest n ℓ R) (Y u.toNNReal ω))
    (r T : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ r] A)
    (κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R) (hθ : (1/2 : ℝ) ≤ θ)
    (hgap : ∀ᵐ ω ∂P,ω ∈ A → ∀ i j,i ≠ j → κ ≤ |Y r ω i-Y r ω j|)
    (htrace : ∀ᵐ ω ∂P,ω ∈ A → laguerreTrace n (Y r ω) ≤ R) :
    P (A ∩ (closedPrefixEvent (fun t ω => jacobiGapSensor n 0 (Y (r+t) ω)) T \
      closedPrefixEvent (fun t ω => R-laguerreTrace n (Y (r+t) ω)) T))=0 := by
  let E := fun η => closedPrefixEvent (fun t ω => jacobiGapSensor n η (Y (r+t) ω)) T \
    closedPrefixEvent (fun t ω => R-laguerreTrace n (Y (r+t) ω)) T
  let D := ((1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*(Real.log R-Real.log κ))*P.real A
  let η := fun k : ℕ => Real.exp (-((k : ℝ)+1))
  have hηlim : Tendsto η atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).atTop_add tendsto_const_nhds)
  have hηκ : ∀ᶠ k in atTop,η k ≤ κ := (hηlim.eventually (gt_mem_nhds hκ)).mono fun _ h => h.le
  have hηR : ∀ᶠ k in atTop,η k < R := hηlim.eventually (gt_mem_nhds hR)
  have hmono (q : ℝ) (hq : 0 ≤ q) : P.real (A ∩ E 0) ≤ P.real (A ∩ E q) := by
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [hYc] with ω hy
    intro hh
    have hc (u : ℝ) : Continuous (fun t : ℝ≥0 => jacobiGapSensor n u (Y (r+t) ω)) :=
      (jacobiGapSensor_continuous n u).comp (hy.comp (continuous_const.add continuous_id))
    obtain ⟨s,hs,hgap0⟩ := (closedPrefixEvent_iff _ T ω (hc 0)).mp hh.2.1
    obtain ⟨i,j,hij,hg⟩ := (jacobiGapSensor_nonpos_iff n 0 _).mp hgap0
    refine ⟨hh.1,?_,hh.2.2⟩
    exact (closedPrefixEvent_iff _ T ω (hc q)).mpr
      ⟨s,hs,(jacobiGapSensor_nonpos_iff n q _).mpr ⟨i,j,hij,hg.trans hq⟩⟩
  have hbounds : ∀ᶠ k : ℕ in atTop,P.real (A ∩ E 0) ≤ D/(Real.log R+((k : ℝ)+1)) := by
    filter_upwards [hηκ,hηR] with k hk hkr
    have hp : 0 < η k := Real.exp_pos _
    have hh := laguerre_symmetric_shifted_event_log_barrier n d θ ℱ Y hYa hYc hY hTest
      r T A hA (η k) (η k) κ R hθ hp le_rfl hkr hk hgap htrace
    have hlog : Real.log R-Real.log (η k)=Real.log R+((k : ℝ)+1) := by simp [η]; ring
    exact (hmono (η k) hp.le).trans (by simpa only [E,D,hlog] using hh)
  have hlim : Tendsto (fun k : ℕ => D/(Real.log R+((k : ℝ)+1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop
        ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).atTop_add tendsto_const_nhds))
  exact (measureReal_eq_zero_iff (μ := P) (s := A ∩ E 0)).mp
    (le_antisymm (ge_of_tendsto hlim hbounds) measureReal_nonneg)

end LaguerreGeneral.Internal
