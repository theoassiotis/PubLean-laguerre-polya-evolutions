module

public import GLNSpde.Stochastic.StoppedMartingale
public import GLNSpde.Stochastic.LocalItoMartingale
public import LaguerreEvolution.Internal.CountableStoppingApproximation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Optional density identities at bounded stopping times, in the original
filtration. These are used in local changes of probability measure. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open scoped BigOperators
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time mΩ} {D : Process Ω ℝ}

/-- A bounded stopping time permits all events from its stopped sigma
algebra as tests against the later martingale density. -/
theorem boundedStoppingDensity_setIntegral
    (hD : Martingale D F P) (hc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (u : Time)
    (hσu : ∀ ω, σ ω ≤ u) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    (∫ ω in A, stoppedValue D σ ω ∂P) = ∫ ω in A, D u ω ∂P := by
  classical
  let ρ : Ω → WithTop Time := A.piecewise σ (fun _ => u)
  have hρ : IsStoppingTime F ρ := by
    intro t
    by_cases hut : u ≤ t
    · have he : {ω | ρ ω ≤ t} = univ := by
        apply eq_univ_of_forall
        intro ω
        change ρ ω ≤ t
        by_cases hω : ω ∈ A
        · simpa only [ρ, Set.piecewise_eq_of_mem A σ (fun _ => ↑u) hω] using
            (hσu ω).trans (WithTop.coe_le_coe.mpr hut)
        · simpa only [ρ, Set.piecewise_eq_of_notMem A σ (fun _ => ↑u) hω] using
            (WithTop.coe_le_coe.mpr hut)
      rw [he]
      exact MeasurableSet.univ
    · have he : {ω | ρ ω ≤ t} = A ∩ {ω | σ ω ≤ t} := by
        ext ω
        change ρ ω ≤ t ↔ ω ∈ A ∧ σ ω ≤ t
        have hut' : ¬(u : WithTop Time) ≤ t := by exact_mod_cast hut
        by_cases hω : ω ∈ A
        · simp only [ρ, Set.piecewise_eq_of_mem A σ (fun _ => ↑u) hω, hω, true_and]
        · simp only [ρ, Set.piecewise_eq_of_notMem A σ (fun _ => ↑u) hω, hω, false_and, hut']
      rw [he]
      exact hA.2 t
  have hρu (ω : Ω) : ρ ω ≤ u := by
    by_cases hω : ω ∈ A
    · simpa only [ρ, Set.piecewise_eq_of_mem A σ (fun _ => ↑u) hω] using hσu ω
    · simp only [ρ, Set.piecewise_eq_of_notMem A σ (fun _ => ↑u) hω, le_refl]
  obtain ⟨hiρ, hmρ⟩ := continuous_martingale_bounded_stopped_mean F D hD hc ρ hρ u hρu
  have hAm : MeasurableSet A := hσ.measurableSpace_le _ hA
  have hAeq : (∫ ω in A, stoppedValue D ρ ω ∂P) = ∫ ω in A, stoppedValue D σ ω ∂P := by
    apply setIntegral_congr_fun hAm
    intro ω hω
    simp only [stoppedValue, ρ, Set.piecewise_eq_of_mem A σ (fun _ => ↑u) hω]
  have hAcompl : (∫ ω in Aᶜ, stoppedValue D ρ ω ∂P) = ∫ ω in Aᶜ, D u ω ∂P := by
    apply setIntegral_congr_fun hAm.compl
    intro ω hω
    simp only [stoppedValue, ρ, Set.piecewise_eq_of_notMem A σ (fun _ => ↑u) hω,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hmu := hD.setIntegral_eq (bot_le : (0 : Time) ≤ u)
    (s := univ) MeasurableSet.univ
  simp only [setIntegral_univ] at hmu
  change (∫ ω, D 0 ω ∂P) = ∫ ω, D u ω ∂P at hmu
  rw [← integral_add_compl hAm hiρ, hAeq, hAcompl] at hmρ
  rw [hmu, ← integral_add_compl hAm (hD.integrable u)] at hmρ
  exact add_right_cancel hmρ

/-- The stopped density is the conditional expectation of its later
value, provided its stopped measurability is available. -/
theorem boundedStoppingDensity_condExp
    (hD : Martingale D F P) (hc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (u : Time)
    (hσu : ∀ ω, σ ω ≤ u)
    (hDm : AEStronglyMeasurable[hσ.measurableSpace] (stoppedValue D σ) P) :
    stoppedValue D σ =ᵐ[P] P[D u | hσ.measurableSpace] := by
  have hi := (continuous_martingale_bounded_stopped_mean F D hD hc σ hσ u hσu).1
  exact ae_eq_condExp_of_forall_setIntegral_eq hσ.measurableSpace_le (hD.integrable u)
    (fun _ _ _ => hi.integrableOn)
    (fun _ hA _ => boundedStoppingDensity_setIntegral hD hc hσ u hσu hA) hDm

/-- Every bounded stopped-measurable payoff has the same expectation when
weighted by the stopped density or by its later terminal density. -/
theorem boundedStoppingDensity_integral_mul
    (hD : Martingale D F P) (hc : ∀ ω, Continuous (fun t => D t ω))
    {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (u : Time)
    (hσu : ∀ ω, σ ω ≤ u) (Y : Ω → ℝ)
    (hY : StronglyMeasurable[hσ.measurableSpace] Y) (C : ℝ)
    (hYC : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ C) :
    (∫ ω, Y ω * stoppedValue D σ ω ∂P) = ∫ ω, Y ω * D u ω ∂P := by
  have hc' := ae_of_all P hc
  have hDm : AEStronglyMeasurable[hσ.measurableSpace] (stoppedValue D σ) P := (measurable_stoppedValue
    (hD.stronglyAdapted.isStronglyProgressive_of_continuous hc) hσ).stronglyMeasurable.aestronglyMeasurable
  have hcond := boundedStoppingDensity_condExp hD hc' hσ u hσu hDm
  calc
    _ = ∫ ω, Y ω * P[D u | hσ.measurableSpace] ω ∂P :=
      integral_congr_ae (hcond.mono fun _ h => congrArg (Y _ * ·) h)
    _ = ∫ ω, P[Y * D u | hσ.measurableSpace] ω ∂P := by
      apply integral_congr_ae
      exact (condExp_stronglyMeasurable_mul_of_bound hσ.measurableSpace_le hY (hD.integrable u)
        C hYC).symm
    _ = _ := integral_condExp hσ.measurableSpace_le

omit [IsProbabilityMeasure P] in
/-- Integration against a finite real martingale density is actual
weighted integration on the original probability space. -/
theorem densityMeasure_integral (hD : Martingale D F P) (u : Time)
    (hDnonneg : ∀ᵐ ω ∂P, 0 ≤ D u ω) (Y : Ω → ℝ) :
    (∫ ω, Y ω ∂P.withDensity (fun ω => ENNReal.ofReal (D u ω))) =
      ∫ ω, D u ω * Y ω ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (((hD.stronglyAdapted u).mono (F.le u)).measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hDnonneg] with ω hω
  rw [ENNReal.toReal_ofReal hω, smul_eq_mul]

/-- A bounded stopped payoff integrates against the stopped density even
when the changed law is defined by a later deterministic density. -/
theorem boundedStoppingDensity_integral_withDensity
    (hD : Martingale D F P) (hc : ∀ ω, Continuous (fun t => D t ω))
    {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ) (u : Time)
    (hσu : ∀ ω, σ ω ≤ u) (hDnonneg : ∀ᵐ ω ∂P, 0 ≤ D u ω)
    (Y : Ω → ℝ) (hY : StronglyMeasurable[hσ.measurableSpace] Y) (C : ℝ)
    (hYC : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ C) :
    (∫ ω, Y ω ∂P.withDensity (fun ω => ENNReal.ofReal (D u ω))) =
      ∫ ω, stoppedValue D σ ω * Y ω ∂P := by
  rw [densityMeasure_integral hD u hDnonneg]
  calc
    _ = ∫ ω, Y ω * D u ω ∂P := by simp only [mul_comm]
    _ = ∫ ω, Y ω * stoppedValue D σ ω ∂P :=
      (boundedStoppingDensity_integral_mul hD hc hσ u hσu Y hY C hYC).symm
    _ = _ := by simp only [mul_comm]

private theorem stoppedPastEvent_measurable {σ : Ω → WithTop Time}
    (hσ : IsStoppingTime F σ) {s t : Time} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[F s] A) :
    MeasurableSet[((isStoppingTime_const F t).min hσ).measurableSpace]
      (A ∩ {ω | (s : WithTop Time) < σ ω}) := by
  let E := A ∩ {ω | (s : WithTop Time) < σ ω}
  have hE : MeasurableSet[F s] E := hA.inter (hσ.measurableSet_gt s)
  refine ⟨le_iSup F s _ hE, fun v => ?_⟩
  change MeasurableSet[F v] (E ∩ {ω | min (t : WithTop Time) (σ ω) ≤ v})
  by_cases hsv : s ≤ v
  · exact ((F.mono hsv) _ hE).inter (((isStoppingTime_const F t).min hσ) v)
  · have hvs : (v : WithTop Time) < s := WithTop.coe_lt_coe.mpr (lt_of_not_ge hsv)
    have hvt : (v : WithTop Time) < t := hvs.trans_le (WithTop.coe_le_coe.mpr hst)
    have he : E ∩ {ω | min (t : WithTop Time) (σ ω) ≤ v} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨hωE, hωσ⟩
      change min (t : WithTop Time) (σ ω) ≤ v at hωσ
      change ω ∈ A ∧ (s : WithTop Time) < σ ω at hωE
      rcases min_le_iff.mp hωσ with hbad | hbad
      · exact hvt.not_ge hbad
      · exact (hvs.trans hωE.2).not_ge hbad
    rw [he]
    exact @MeasurableSet.empty Ω (F v)

/-- On a past event whose stopping time lies after the current time, the
later stopped payoff is measurable at that later stopped time. -/
theorem stoppedPayoff_pastEvent_measurable
    {σ : Ω → WithTop Time} (hσ : IsStoppingTime F σ)
    (Y : Process Ω ℝ) (hYa : StronglyAdapted F Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) {s t : Time} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    StronglyMeasurable[((isStoppingTime_const F t).min hσ).measurableSpace]
      ((A ∩ {ω | (s : WithTop Time) < σ ω}).indicator (stoppedProcess Y σ t)) := by
  have hstop := measurable_stoppedValue (hYa.isStronglyProgressive_of_continuous hYc)
    ((isStoppingTime_const F t).min hσ)
  change Measurable[((isStoppingTime_const F t).min hσ).measurableSpace]
    (stoppedProcess Y σ t) at hstop
  exact (hstop.indicator (stoppedPastEvent_measurable hσ hst hA)).stronglyMeasurable

/-- A bounded stopped process is a martingale under the later density law
when its product with the original density, stopped at the same time, is
a martingale under the original law. -/
theorem martingale_stopped_of_density
    (hD : Martingale D F P) (hDc : ∀ ω, Continuous (fun t => D t ω))
    (T : Time) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hQ : Q = P.withDensity (fun ω => ENNReal.ofReal (D T ω)))
    (hDnonneg : ∀ᵐ ω ∂P, 0 ≤ D T ω)
    (Y : Process Ω ℝ) (hYa : StronglyAdapted F Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (σ : Ω → WithTop Time) (hσ : IsStoppingTime F σ)
    (hDY : Martingale (stoppedProcess (fun t ω => D t ω * Y t ω) σ) F P)
    (C : ℝ) (hC : 0 ≤ C)
    (hYbound : ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess Y σ t ω‖ ≤ C) :
    ∀ s t : Time, s ≤ t → t ≤ T → ∀ A : Set Ω, MeasurableSet[F s] A →
      (∫ ω in A, stoppedProcess Y σ s ω ∂Q) =
        ∫ ω in A, stoppedProcess Y σ t ω ∂Q := by
  let Z := stoppedProcess Y σ
  let M := stoppedProcess (fun t ω => D t ω * Y t ω) σ
  have hZa : StronglyAdapted F Z := hYa.stoppedProcess hYc hσ
  have hQac : Q ≪ P := hQ ▸ withDensity_absolutelyContinuous _ _
  have hZi (v : Time) : Integrable (Z v) Q :=
    (integrable_const C).mono' ((hZa v).mono (F.le v)).aestronglyMeasurable
      (hQac.ae_le (hYbound.mono fun _ hω => hω v))
  intro s t hst htT A hA
  let E := A ∩ {ω | (s : WithTop Time) < σ ω}
  have hEf : MeasurableSet[F s] E := hA.inter (hσ.measurableSet_gt s)
  have hEm : MeasurableSet E := F.le s _ hEf
  have hAm : MeasurableSet A := F.le s _ hA
  have hsub : E ⊆ A := inter_subset_left
  have hweighted (v : Time) (hsv : s ≤ v) (hvT : v ≤ T) :
      (∫ ω in E, Z v ω ∂Q) = ∫ ω in E, M v ω ∂P := by
    let ρ : Ω → WithTop Time := fun ω => min (v : WithTop Time) (σ ω)
    have hρ : IsStoppingTime F ρ := (isStoppingTime_const F v).min hσ
    have hρT : ∀ ω, ρ ω ≤ T := fun _ =>
      (min_le_left _ _).trans (WithTop.coe_le_coe.mpr hvT)
    have hpay : StronglyMeasurable[hρ.measurableSpace] (E.indicator (Z v)) :=
      stoppedPayoff_pastEvent_measurable hσ Y hYa hYc hsv hA
    have hpayBound : ∀ᵐ ω ∂P, ‖E.indicator (Z v) ω‖ ≤ C := by
      filter_upwards [hYbound] with ω hω
      by_cases he : ω ∈ E
      · simpa only [indicator_of_mem he] using hω v
      · simpa only [indicator_of_notMem he, norm_zero] using hC
    have h := boundedStoppingDensity_integral_withDensity hD hDc hρ T hρT hDnonneg
      (E.indicator (Z v)) hpay C hpayBound
    rw [← hQ, integral_indicator hEm] at h
    have he : (fun ω => stoppedValue D ρ ω * E.indicator (Z v) ω) = E.indicator (M v) := by
      funext ω
      by_cases hω : ω ∈ E
      · simp only [indicator_of_mem hω]
        rfl
      · simp only [indicator_of_notMem hω, mul_zero]
    rw [he, integral_indicator hEm] at h
    exact h
  have hearly : (∫ ω in A \ E, Z s ω ∂Q) = ∫ ω in A \ E, Z t ω ∂Q := by
    apply setIntegral_congr_fun (hAm.diff hEm)
    intro ω hω
    have hσs : σ ω ≤ s := by
      apply le_of_not_gt
      intro hgt
      exact hω.2 ⟨hω.1, hgt⟩
    exact (stoppedProcess_eq_of_ge hσs).trans
      (stoppedProcess_eq_of_ge (hσs.trans (WithTop.coe_le_coe.mpr hst))).symm
  have hsplit (v : Time) : (∫ ω in A, Z v ω ∂Q) =
      (∫ ω in E, Z v ω ∂Q) + ∫ ω in A \ E, Z v ω ∂Q := by
    have h := integral_inter_add_sdiff (s := A) hEm (hZi v).integrableOn
    rw [inter_eq_right.mpr hsub] at h
    exact h.symm
  rw [hsplit s, hsplit t, hearly, hweighted s le_rfl (hst.trans htT), hweighted t hst htT]
  congr 1
  exact hDY.setIntegral_eq hst hEf

/-- If the localization ends before the horizon of the density law, its
stopped process is a true martingale for all deterministic times under
that law. -/
theorem martingale_stopped_of_density_of_le_horizon
    (hD : Martingale D F P) (hDc : ∀ ω, Continuous (fun t => D t ω))
    (T : Time) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hQ : Q = P.withDensity (fun ω => ENNReal.ofReal (D T ω)))
    (hDnonneg : ∀ᵐ ω ∂P, 0 ≤ D T ω)
    (Y : Process Ω ℝ) (hYa : StronglyAdapted F Y)
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (σ : Ω → WithTop Time) (hσ : IsStoppingTime F σ) (hσT : ∀ ω, σ ω ≤ T)
    (hDY : Martingale (stoppedProcess (fun t ω => D t ω * Y t ω) σ) F P)
    (C : ℝ) (hC : 0 ≤ C)
    (hYbound : ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess Y σ t ω‖ ≤ C) :
    Martingale (stoppedProcess Y σ) F Q := by
  let Z := stoppedProcess Y σ
  have hZa : StronglyAdapted F Z := hYa.stoppedProcess hYc hσ
  have hQac : Q ≪ P := hQ ▸ withDensity_absolutelyContinuous _ _
  have hZi (v : Time) : Integrable (Z v) Q :=
    (integrable_const C).mono' ((hZa v).mono (F.le v)).aestronglyMeasurable
      (hQac.ae_le (hYbound.mono fun _ hω => hω v))
  have hbefore := martingale_stopped_of_density hD hDc T Q hQ hDnonneg Y hYa hYc σ hσ hDY C hC hYbound
  refine ⟨hZa, fun s t hst => (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hZi t)
    (fun _ _ _ => (hZi s).integrableOn) ?_ (hZa s).aestronglyMeasurable).symm⟩
  intro A hA _
  by_cases htT : t ≤ T
  · exact hbefore s t hst htT A hA
  have hTt : T ≤ t := le_of_not_ge htT
  have hlate (v : Time) (hTv : T ≤ v) (ω : Ω) : Z v ω = Z T ω := by
    exact (stoppedProcess_eq_of_ge ((hσT ω).trans (WithTop.coe_le_coe.mpr hTv))).trans
      (stoppedProcess_eq_of_ge (hσT ω)).symm
  by_cases hsT : s ≤ T
  · calc
      _ = ∫ ω in A, Z T ω ∂Q := hbefore s T hsT le_rfl A hA
      _ = _ := setIntegral_congr_fun (F.le s _ hA) fun ω _ => (hlate t hTt ω).symm
  · apply setIntegral_congr_fun (F.le s _ hA)
    intro ω _
    exact (hlate s (le_of_not_ge hsT) ω).trans (hlate t hTt ω).symm

/-- A fixed actual local-integral representation gives a true martingale
after any stopping time on whose positive stopped prefixes its noise
amplitudes share a deterministic bound. -/
theorem martingale_stopped_of_finite_ito
    {n : ℕ} {B : Fin n → Ω → Path ℝ} (hB : isBrownianFamily P F B)
    (H : Process Ω ℝ) (hHa : StronglyAdapted F H)
    (hHc : ∀ ω, Continuous (fun t => H t ω)) (hH0 : ∀ ω, H 0 ω = 0)
    (K : Fin n → Process Ω ℝ) (hKa : ∀ j, StronglyAdapted F (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hEq : ∀ t, H t =ᵐ[P] fun ω => ∑ j, driverIto hB j (K j) (hKa j) (hKc j) t ω)
    (τ : Ω → Time) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop Time))) (N : ℕ)
    (hbound : ∀ᵐ ω ∂P, 0 < τ ω → ∀ j t, t ≤ τ ω → ‖K j t ω‖ ≤ (N : ℝ)) :
    Martingale (stoppedProcess H (fun ω => (τ ω : WithTop Time))) F P := by
  classical
  have hspec (j : Fin n) := continuousLocalIto_spec (hB.2.2.1 j) F
    (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
    (K j) (hKa j) (hKc j)
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => ∑ j,
      driverIto hB j (K j) (hKa j) (hKc j) t ω) := by
    filter_upwards [ae_all_iff.mpr fun j => (hspec j).2.1] with ω hω
    exact continuous_finsetSum _ fun j _ => hω j
  have heq := ae_eq_all_times_of_continuous (ae_of_all _ hHc) hJc hEq
  choose I hI hprefix using fun j => (hspec j).2.2
  let M : Process Ω ℝ := fun t ω => ∑ j, I j N t ω
  have hMm : Martingale M F P := by
    have h (s : Finset (Fin n)) : Martingale (fun t ω => ∑ j ∈ s, I j N t ω) F P := by
      induction s using Finset.induction_on with
      | empty =>
        convert martingale_zero ℝ F P using 1
        funext t ω
        simp only [Finset.sum_empty, Pi.zero_apply]
      | insert i s hi ih =>
        convert ((hI i N).2.1).add ih using 1
        funext t ω
        simp only [Finset.sum_insert hi, Pi.add_apply]
    exact h Finset.univ
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [ae_all_iff.mpr fun j => (hI j N).2.2.1] with ω hc
    exact continuous_finsetSum _ fun j _ => hc j
  have hI0 (j : Fin n) : ∀ᵐ ω ∂P, I j N 0 ω = 0 := by
    obtain ⟨V, hV, hIV⟩ := (hI j N).2.2.2.2 0
    exact hIV.trans (ito_terminal_cutoff_zero (hB.2.2.1 j).toIsPreBrownianReal F
      (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j) _ V hV)
  have hStop (t : Time) : stoppedProcess M (fun ω => (τ ω : WithTop Time)) t =ᵐ[P]
      stoppedProcess H (fun ω => (τ ω : WithTop Time)) t := by
    filter_upwards [hbound, heq, ae_all_iff.mpr hprefix, ae_all_iff.mpr hI0]
      with ω hb he hp hz
    have hmin : (min (t : WithTop Time) (τ ω : WithTop Time)).untopA = min t (τ ω) := by
      simp only [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe]
    simp only [stoppedProcess, hmin]
    by_cases hzero : τ ω = 0
    · simp only [hzero, min_zero, M, hz, Finset.sum_const_zero, hH0]
    have hpos : 0 < τ ω := pos_iff_ne_zero.mpr hzero
    rw [he (min t (τ ω))]
    apply Finset.sum_congr rfl
    intro j _
    exact (hp j (τ ω) N (hb hpos j) _ (min_le_right _ _)).symm
  exact martingale_stoppedProcess_of_ae_eq hHa hHc hMm hMc hτ hStop

end GLNSpde
