module

public import LaguerreEvolution.Internal.JacobiSymmetricTestLimit
public import LaguerreEvolution.Internal.JacobiClosedGapExit
public import LaguerreEvolution.Internal.JacobiLogVandermondeGenerator
public import LaguerreEvolution.Internal.ShiftedMartingaleWeights
public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
import Mathlib.Tactic

/-! Actual logarithmic barriers after deterministic times, localized on original
filtration events. The test Itô identity comes from strict source approximants;
no coordinate equation for the weak limit is used. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal.ItoTimeShift

namespace LaguerreGeneral.Internal

lemma continuous_time_integral_deterministic_shift (g : ℝ≥0 → ℝ) (hg : Continuous g)
    (r s : ℝ≥0) :
    (∫ u in Ioc (0 : ℝ) ((r+s : ℝ≥0) : ℝ), g u.toNNReal) -
      (∫ u in Ioc (0 : ℝ) (r : ℝ), g u.toNNReal) =
        ∫ u in Ioc (0 : ℝ) (s : ℝ), g (r + u.toNNReal) := by
  have he := timeIntegralPrimitive_increment (fun u : ℝ => g u.toNNReal)
    (fun a b => (hg.comp continuous_real_toNNReal).intervalIntegrable a b) r (r+s)
    (le_add_of_nonneg_right (bot_le : (0 : ℝ≥0) ≤ s))
  dsimp only [timeIntegralPrimitive] at he
  rw [he]
  rw [← intervalIntegral.integral_of_le (show (r : ℝ) ≤ ((r+s : ℝ≥0) : ℝ) by exact_mod_cast le_add_of_nonneg_right s.coe_nonneg),
    ← intervalIntegral.integral_of_le s.coe_nonneg]
  rw [NNReal.coe_add]
  calc
    (∫ u in (r : ℝ)..(r : ℝ) + (s : ℝ), g u.toNNReal) =
        ∫ u in (0 : ℝ)..(s : ℝ), g ((r : ℝ) + u).toNNReal := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (s : ℝ))
          (fun u : ℝ => g u.toNNReal) (r : ℝ)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu0 : 0 ≤ u := (uIcc_of_le s.coe_nonneg ▸ hu).1
      change g ((r : ℝ) + u).toNNReal = g (r + u.toNNReal)
      apply congrArg g
      apply NNReal.eq
      simp [Real.coe_toNNReal u hu0, Real.coe_toNNReal _ (add_nonneg r.coe_nonneg hu0)]

lemma jacobi_symmetric_log_generator_lower (n : ℕ) (a b θ ℓ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (hℓ : 0 < ℓ)
    (z : Fin n → ℝ) (hz : z ∈ Icc (0 : Fin n → ℝ) 1)
    (hgap : ∀ i j,i ≠ j → ℓ ≤ |z i-z j|) :
    -(2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3) ≤
      symmetricJacobiGeneratorExtension n a b θ (jacobiSmoothLogVandermonde n ℓ) z := by
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hij
    have h := hgap i j hij
    rw [he,sub_self,abs_zero] at h
    exact (not_le_of_gt hℓ) h
  rw [symmetricJacobiGeneratorExtension_eq_source n a b θ _
    (jacobiSmoothLogVandermonde_contDiff n ℓ hℓ)
    (fun σ x => jacobiSmoothLogVandermonde_perm n ℓ x σ) z hinj]
  exact jacobiSmoothLogVandermonde_source_generator_lower n a b θ ℓ ha hb hθ hℓ z hz hgap

lemma jacobi_symmetric_log_prefix_integral_lower {Ω : Type*}
    (n : ℕ) (a b θ ℓ η : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hℓ : 0 < ℓ) (hℓη : ℓ ≤ η)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) (hX : ∀ s,X s ω ∈ Icc (0 : Fin n → ℝ) 1) :
    -(2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3)*(T : ℝ) ≤
      ∫ u in Ioc (0 : ℝ)
        ((boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω : ℝ≥0) : ℝ),
        symmetricJacobiGeneratorExtension n a b θ (jacobiSmoothLogVandermonde n ℓ) (X u.toNNReal ω) := by
  let C := 2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3
  let ρ := boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω
  let R := fun s => symmetricJacobiGeneratorExtension n a b θ (jacobiSmoothLogVandermonde n ℓ) (X s ω)
  have hRc : Continuous R :=
    (symmetricJacobiGeneratorExtension_continuous n a b θ _
      (jacobiSmoothLogVandermonde_contDiff n ℓ hℓ)).comp hc
  have hRi : IntegrableOn (fun u : ℝ => R u.toNNReal) (Ioc (0 : ℝ) (ρ : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ρ.coe_nonneg).mp
      ((hRc.comp continuous_real_toNNReal).intervalIntegrable 0 ρ)
  have hC : 0 ≤ C := by
    have hθ0 : 0 ≤ θ := by linarith only [hθ]
    dsimp only [C]
    positivity
  change -C*(T : ℝ) ≤ ∫ u in Ioc (0 : ℝ) (ρ : ℝ),R u.toNNReal
  calc
    _ ≤ -C*(ρ : ℝ) := mul_le_mul_of_nonpos_left
      (NNReal.coe_le_coe.mpr (boundedClosedExitTime_le _ T ω)) (neg_nonpos.mpr hC)
    _ = ∫ _u in Ioc (0 : ℝ) (ρ : ℝ),(-C) := by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le ρ.coe_nonneg,sub_zero,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) hRi
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (ρ : ℝ))] with u hu hne
      have huNN : u.toNNReal ≤ ρ := Real.toNNReal_le_iff_le_coe.mpr hu.2
      have huρ : u.toNNReal < ρ := by
        apply lt_of_le_of_ne huNN
        intro he
        apply hne
        exact (Real.coe_toNNReal u hu.1.le).symm.trans (congrArg (fun q : ℝ≥0 => (q : ℝ)) he)
      have hg := (jacobiGapSensor_pos_iff n η (X u.toNNReal ω)).mp
        (boundedClosedExitTime_before (fun t ω => jacobiGapSensor n η (X t ω)) T ω u.toNNReal huρ)
      exact jacobi_symmetric_log_generator_lower n a b θ ℓ ha hb hθ hℓ _ (hX _)
        (fun i j hij => hℓη.trans (hg i j hij).le)


set_option backward.isDefEq.respectTransparency false in
lemma jacobi_symmetric_shifted_event_log_barrier
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (a b θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hTest : ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 f →
      (∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ), f (z ∘ σ) = f z) →
      ∃ J : ℝ≥0 → Ω → ℝ, Martingale J ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P, ∀ S, f (Y S ω) - f (Y 0 ω) = J S ω +
          ∫ u in Ioc (0 : ℝ) (S : ℝ), symmetricJacobiGeneratorExtension n a b θ f (Y u.toNNReal ω))
    (r T : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ r] A)
    (ℓ η κ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hℓ : 0 < ℓ) (hℓη : ℓ ≤ η) (hη1 : η < 1) (hηκ : η ≤ κ)
    (hgap : ∀ᵐ ω ∂P, ω ∈ A → ∀ i j, i ≠ j → κ ≤ |Y r ω i - Y r ω j|) :
    P.real (A ∩ closedPrefixEvent (fun t ω => jacobiGapSensor n η (Y (r+t) ω)) T) ≤
      ((2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3)*(T : ℝ)-
        (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log κ) * P.real A / (-Real.log η) := by
  let F := jacobiSmoothLogVandermonde n ℓ
  let X := fun t ω => Y (r+t) ω
  let f := fun t ω => jacobiGapSensor n η (X t ω)
  let ρ := boundedClosedExitTime f T
  let E := closedPrefixEvent f T
  let C := 2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3
  let c₀ := (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log κ
  have hf : ContDiff ℝ 2 F := jacobiSmoothLogVandermonde_contDiff n ℓ hℓ
  have hη : 0 < η := hℓ.trans_le hℓη
  have hκ : 0 < κ := hη.trans_le hηκ
  have hXa : StronglyAdapted (shiftedFiltration ℱ r) X := fun t => hYa (r+t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hYc.mono fun _ hc => hc.comp (continuous_const.add continuous_id)
  have hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1 :=
    hY.mono fun _ h t => h (r+t)
  have hfa : StronglyAdapted (shiftedFiltration ℱ r) f := fun t =>
    (jacobiGapSensor_continuous n η).comp_stronglyMeasurable (hXa t)
  have hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω) :=
    hXc.mono fun _ hc => (jacobiGapSensor_continuous n η).comp hc
  have hAm : MeasurableSet A := (ℱ.le r) _ hA
  have hEm : MeasurableSet E := (shiftedFiltration ℱ r |>.le T) _
    (closedPrefixEvent_measurable (shiftedFiltration ℱ r) f hfa T)
  obtain ⟨J,hJm,hJc,hpath⟩ := hTest F hf (fun σ z => jacobiSmoothLogVandermonde_perm n ℓ z σ)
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
  obtain ⟨CF,hCF⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1)).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hZ₀i : Integrable Z₀ P := by
    apply (integrable_const CF).mono' hZm
    filter_upwards [hX] with ω hx
    exact hCF _ (hx _)
  have hZi : Integrable Z P := hZ₀i.indicator hAm
  have hLower : ∀ᵐ ω ∂P, A.indicator (fun _ => c₀-C*(T : ℝ)) ω + N ω ≤ Z ω := by
    filter_upwards [hpath,hYc,hXc,hX,hgap] with ω hp hy hc hx hg
    by_cases hh : ω ∈ A
    · simp only [N,Z,indicator_of_mem hh]
      have hd := jacobi_symmetric_log_prefix_integral_lower n a b θ ℓ η ha hb hθ hℓ hℓη X T ω hc hx
      have hgapX : ∀ i j,i ≠ j → κ ≤ |X 0 ω i-X 0 ω j| := by simpa only [X,add_zero] using hg hh
      have hi := jacobiSmoothLogVandermonde_initial_lower n ℓ κ hℓ hκ (hℓη.trans hηκ) (X 0 ω) hgapX
      have hs := continuous_time_integral_deterministic_shift
        (fun t => symmetricJacobiGeneratorExtension n a b θ F (Y t ω))
        ((symmetricJacobiGeneratorExtension_continuous n a b θ F hf).comp hy) r (ρ ω)
      have he := hp (r+ρ ω)
      have hr := hp r
      change c₀ ≤ F (X 0 ω) at hi
      change -C*(T : ℝ) ≤ _ at hd
      change c₀-C*(T : ℝ)+(J (r+ρ ω) ω-J r ω) ≤ F (Y (r+ρ ω) ω)
      dsimp only [X] at hi hd
      simp only [add_zero] at hi
      linarith only [hi,hd,hs,he,hr]
    · simp only [N,Z,indicator_of_notMem hh,zero_add,le_refl]
  have hIi : Integrable (A.indicator (fun _ => c₀-C*(T : ℝ))) P := (integrable_const _).indicator hAm
  have hl := integral_mono_ae (hIi.add hNi) hZi hLower
  simp only [Pi.add_apply] at hl
  rw [integral_add hIi hNi,hNmean,integral_indicator_const _ hAm,smul_eq_mul] at hl
  have hUi : Integrable ((A ∩ E).indicator (fun _ => Real.log η)) P :=
    (integrable_const _).indicator (hAm.inter hEm)
  have hUpper : ∀ᵐ ω ∂P, Z ω ≤ (A ∩ E).indicator (fun _ => Real.log η) ω := by
    filter_upwards [hXc,hX,hgap] with ω hc hx hg
    by_cases hAω : ω ∈ A
    · rw [show Z ω = Z₀ ω from indicator_of_mem hAω _]
      by_cases hEω : ω ∈ E
      · rw [indicator_of_mem (show ω ∈ A ∩ E from ⟨hAω,hEω⟩)]
        apply jacobi_gap_closed_exit_log_upper n ℓ η hℓ hℓη hη1.le X T ω hc hx _ hEω
        intro i j hij
        exact hηκ.trans (by simpa only [X,add_zero] using hg hAω i j hij)
      · rw [indicator_of_notMem (show ω ∉ A ∩ E from fun h => hEω h.2)]
        exact jacobiSmoothLogVandermonde_nonpos n ℓ hℓ (hℓη.trans hη1.le) _ (hx _)
    · simp only [Z,indicator_of_notMem hAω,
        indicator_of_notMem (show ω ∉ A ∩ E from fun h => hAω h.1),le_refl]
  have hu := integral_mono_ae hZi hUi hUpper
  rw [integral_indicator_const _ (hAm.inter hEm),smul_eq_mul] at hu
  change P.real (A ∩ E) ≤ (C*(T : ℝ)-c₀)*P.real A/(-Real.log η)
  apply (le_div_iff₀ (neg_pos.mpr (Real.log_neg hη hη1))).mpr
  nlinarith only [hl,hu]

end LaguerreGeneral.Internal
