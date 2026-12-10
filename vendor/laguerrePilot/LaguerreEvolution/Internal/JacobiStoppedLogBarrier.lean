module

public import LaguerreEvolution.Internal.JacobiClosedGapExit
public import LaguerreEvolution.Internal.JacobiCutoffLogRateControl
public import LaguerreEvolution.Internal.JacobiCutoffC2Ito
public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
import Mathlib.Tactic

/-! Actual stopped log-Vandermonde probability bound from actual cutoff SDE data. No given barrier, martingale mean or derivative-cap hypothesis. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_cutoff_stopped_log_barrier {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ)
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
    (hX : ∀ᵐ ω ∂P,∀ t,X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXI : ∀ i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (ℓ η κ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hℓ : 0 < ℓ) (hδη : δ ≤ η) (hℓη : ℓ ≤ η) (hη1 : η < 1) (hηκ : η ≤ κ)
    (hgap0 : ∀ᵐ ω ∂P,∀ i j,i ≠ j → κ ≤ |X 0 ω i-X 0 ω j|) (T : ℝ≥0) :
    P.real (closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T) ≤
      ((2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3)*(T : ℝ)-
        (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log κ)/(-Real.log η) := by
  let F := jacobiSmoothLogVandermonde n ℓ
  let f := fun t ω => jacobiGapSensor n η (X t ω)
  let ρ := boundedClosedExitTime f T
  let A := closedPrefixEvent f T
  let C := 2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3
  let c₀ := (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log κ
  have hf : ContDiff ℝ 2 F := jacobiSmoothLogVandermonde_contDiff n ℓ hℓ
  have hη : 0 < η := hδ.trans_le hδη
  have hκ : 0 < κ := hη.trans_le hηκ
  have hfa : StronglyAdapted ℱ f := fun t =>
    (jacobiGapSensor_continuous n η).comp_stronglyMeasurable (hXa t)
  have hfc : ∀ᵐ ω ∂P,Continuous (fun t => f t ω) :=
    hXc.mono fun _ hc => (jacobiGapSensor_continuous n η).comp hc
  have hAm : MeasurableSet A := (ℱ.le T) _ (closedPrefixEvent_measurable ℱ f hfa T)
  obtain ⟨I,_hI,hJm,hJc,_hJ2,hpath⟩ := jacobi_cutoff_C2_ito_martingale n a b θ δ hδ
    B hB ℱ hBa hind hcross hjoint X hXa hXc hX hXI F hf
  let J := finiteItoDriverSum I Finset.univ
  have hJ0 : J 0=ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [hpath] with ω hω
    have h := hω 0
    simpa only [sub_self,NNReal.coe_zero,Ioc_self,Measure.restrict_empty,integral_zero_measure,add_zero] using h.symm
  have hJs := continuous_martingale_closed_exit_mean ℱ f hfa hfc J hJm hJc T
  have hJmean : (∫ ω,J (ρ ω) ω ∂P)=0 :=
    hJs.2.2.trans ((integral_congr_ae hJ0).trans (integral_zero Ω ℝ))
  let Z := fun ω => F (X (ρ ω) ω)
  have hmin (ω) : min T (ρ ω)=ρ ω := min_eq_right (boundedClosedExitTime_le f T ω)
  have hXm : AEStronglyMeasurable (fun ω => X (ρ ω) ω) P := by
    have hm := closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc n X hXa hXc T T
    change AEStronglyMeasurable (fun ω => X (min T (ρ ω)) ω) P at hm
    simpa only [hmin] using hm
  have hZm : AEStronglyMeasurable Z P := hf.continuous.comp_aestronglyMeasurable hXm
  obtain ⟨CF,hCF⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1)).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hZi : Integrable Z P := by
    apply (integrable_const CF).mono' hZm
    filter_upwards [hX] with ω hx
    exact hCF _ (hx _)
  have hLower : ∀ᵐ ω ∂P,c₀-C*(T : ℝ)+J (ρ ω) ω ≤ Z ω := by
    filter_upwards [hpath,hXc,hX,hgap0] with ω hp hc hx hg
    have hd := jacobi_cutoff_log_prefix_rate_integral_lower n a b θ δ ℓ η ha hb hθ hδ hℓ hδη hℓη X T ω hc hx
    have hi := jacobiSmoothLogVandermonde_initial_lower n ℓ κ hℓ hκ (hℓη.trans hηκ) (X 0 ω) hg
    have he := hp (ρ ω)
    change c₀ ≤ F (X 0 ω) at hi
    change -C*(T : ℝ) ≤ _ at hd
    change Z ω-F (X 0 ω)=J (ρ ω) ω+_ at he
    linarith only [hi,hd,he]
  have hl := integral_mono_ae ((integrable_const (c₀-C*(T : ℝ))).add hJs.1) hZi hLower
  simp only [Pi.add_apply] at hl
  rw [integral_add (integrable_const _) hJs.1,hJmean] at hl
  simp only [integral_const,probReal_univ,one_smul,add_zero] at hl
  have hIi : Integrable (A.indicator (fun _ => Real.log η)) P := (integrable_const _).indicator hAm
  have hUpper : ∀ᵐ ω ∂P,Z ω ≤ A.indicator (fun _ => Real.log η) ω := by
    filter_upwards [hXc,hX,hgap0] with ω hc hx hg
    by_cases hh : ω ∈ A
    · rw [Set.indicator_of_mem hh]
      exact jacobi_gap_closed_exit_log_upper n ℓ η hℓ hℓη hη1.le X T ω hc hx
        (fun i j hij => hηκ.trans (hg i j hij)) hh
    · rw [Set.indicator_of_notMem hh]
      exact jacobiSmoothLogVandermonde_nonpos n ℓ hℓ (hℓη.trans hη1.le) _ (hx _)
  have hu := integral_mono_ae hZi hIi hUpper
  rw [integral_indicator_const _ hAm,smul_eq_mul] at hu
  change P.real A ≤ (C*(T : ℝ)-c₀)/(-Real.log η)
  apply (le_div_iff₀ (neg_pos.mpr (Real.log_neg hη hη1))).mpr
  linarith only [hl,hu]
end LaguerreGeneral.Internal
