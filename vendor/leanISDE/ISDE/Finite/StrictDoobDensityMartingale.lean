import ISDE.Finite.StrictDoobHorizonConsistency
import ISDE.Finite.LogVandermondeBarrier
import Mathlib.Probability.Martingale.Basic

/-! The actual density process of the finite-horizon Doob change of measure. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The terminal Vandermonde weight multiplied by survival through the same
time, on the original product space. -/
noncomputable def strictDoobDensityProcess (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (t : ℝ≥0) (w : Fin N → Ω) : ℝ≥0∞ :=
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  (collisionObservationEvent X t)ᶜ.indicator
    (fun v => ENNReal.ofReal (strictDoobTerminalWeight η x t (X t v))) w

theorem measurable_strictDoobDensityProcess (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (t : ℝ≥0) :
    Measurable[independentAffineDriverFiltration D N t] (strictDoobDensityProcess D η x t) := by
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  have hX (u : ℝ≥0) : Measurable[independentAffineDriverFiltration D N u] (X u) :=
    measurable_independentAffineProcess_natural D _ x.val u
  exact ((measurable_strictDoobTerminalWeight η x t).ennreal_ofReal.comp (hX t)).indicator
    (measurableSet_collisionObservationEvent X (independentAffineDriverFiltration D N) hX t).compl

theorem strictDoobDensityProcess_lt_top (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (t : ℝ≥0) (w : Fin N → Ω) :
    strictDoobDensityProcess D η x t w < ∞ := by
  classical
  unfold strictDoobDensityProcess
  by_cases hw : w ∈ (collisionObservationEvent
      (independentAffineProcess D (1-η/2-(N:ℝ)) x.val) t)ᶜ <;> simp [hw, ENNReal.ofReal_lt_top]

/-- The horizon law is the original product measure with this exact density. -/
theorem strictDoobHorizonLaw_eq_withDensity (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (t : ℝ≥0) :
    strictDoobHorizonLaw D η x t =
      (Measure.pi fun _ : Fin N => P).withDensity (strictDoobDensityProcess D η x t) := by
  ext A hA
  rw [strictDoobHorizonLaw_apply_indicator D η x t hA, withDensity_apply _ hA,
    ← lintegral_indicator hA]
  apply lintegral_congr
  intro w
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  let S := (collisionObservationEvent X t)ᶜ
  let q w := ENNReal.ofReal (strictDoobTerminalWeight η x t (X t w))
  change (A ∩ S).indicator q w = A.indicator (S.indicator q) w
  by_cases hw : w ∈ A
  · rw [indicator_of_mem hw]
    by_cases hv : w ∈ S
    · rw [indicator_of_mem (show w ∈ A ∩ S from ⟨hw,hv⟩), indicator_of_mem hv]
    · rw [indicator_of_notMem (fun hup : w ∈ A ∩ S => hv hup.2), indicator_of_notMem hv]
  · rw [indicator_of_notMem (fun hup : w ∈ A ∩ S => hw hup.1), indicator_of_notMem hw]

/-- The surviving law and the transformed law have the same null events. -/
theorem survivingIndependentLaw_absolutelyContinuous_strictDoobHorizonLaw
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (x : strictPositiveFiniteChamber N) (t : ℝ≥0) :
    let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
    (Measure.pi fun _ : Fin N => P).restrict (collisionObservationEvent X t)ᶜ ≪
      strictDoobHorizonLaw D η x t := by
  dsimp only
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  let μ := (Measure.pi fun _ : Fin N => P).restrict (collisionObservationEvent X t)ᶜ
  let q w := ENNReal.ofReal (strictDoobTerminalWeight η x t (X t w))
  change μ ≪ μ.withDensity q
  have hq : Measurable q := (measurable_strictDoobTerminalWeight η x t).ennreal_ofReal.comp
    (measurable_independentAffineProcess D _ x.val t)
  apply withDensity_absolutelyContinuous' hq.aemeasurable
  filter_upwards [independentAffineSurvival_ae_strict_paths D η x t] with w hw
  have hy := hw.2.2 t le_rfl
  exact (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _)
    (div_pos (descendingVandermonde_pos hy.1) (descendingVandermonde_pos x.property.1)))).ne'

theorem ae_strictDoobDensityProcess_zero (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) :
    strictDoobDensityProcess D η x 0 =ᵐ[Measure.pi (fun _ : Fin N => P)] fun _ => 1 := by
  let b := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  filter_upwards [ae_independentAffineProcess_zero D b x.val,
    ae_continuous_independentAffineProcess D b x.val] with w h0 hc
  change X 0 w = x.val at h0
  have hs : w ∈ (collisionObservationEvent X 0)ᶜ := by
    intro h
    obtain ⟨t,ht,i,j,hij,he⟩ := (mem_collisionObservationEvent_iff X 0 w hc).mp h
    rw [nonpos_iff_eq_zero.mp ht,h0] at he
    exact hij (x.property.1.injective he)
  change ((collisionObservationEvent X 0)ᶜ.indicator
    (fun v => ENNReal.ofReal (strictDoobTerminalWeight η x 0 (X 0 v))) w) = 1
  rw [indicator_of_mem hs,h0]
  simp [strictDoobTerminalWeight, (descendingVandermonde_pos x.property.1).ne']

/-- Under the original Brownian law, the real density process is a
martingale for the original joint driver filtration. -/
theorem strictDoobDensityProcess_martingale (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) :
    Martingale (fun t w => (strictDoobDensityProcess D η x t w).toReal)
      (independentAffineDriverFiltration D N) (Measure.pi fun _ : Fin N => P) := by
  let μ := Measure.pi (fun _ : Fin N => P)
  let ℱ := independentAffineDriverFiltration D N
  let q := strictDoobDensityProcess D η x
  let f t w := (q t w).toReal
  have hq (t : ℝ≥0) : Measurable[ℱ t] (q t) := measurable_strictDoobDensityProcess D η x t
  have hmeas (t : ℝ≥0) : Measurable (q t) := (hq t).mono (ℱ.le t) le_rfl
  have hadapted : StronglyAdapted ℱ f := fun t => (hq t).ennreal_toReal.stronglyMeasurable
  have hMass (t : ℝ≥0) : strictDoobHorizonLaw D η x t univ = 1 := by
    rcases eq_zero_or_pos t with rfl | ht
    · let := isProbabilityMeasure_strictDoobHorizonLaw D η x 1 (by simp)
      simpa only [zero_add, measure_univ] using
        (strictDoobHorizonLaw_consistent D η x 0 1 univ MeasurableSet.univ).symm
    · let := isProbabilityMeasure_strictDoobHorizonLaw D η x t ht
      exact measure_univ
  have hIntegral (t : ℝ≥0) {A : Set (Fin N → Ω)} (hA : MeasurableSet A) :
      (∫ w in A, f t w ∂μ) = (strictDoobHorizonLaw D η x t A).toReal := by
    rw [strictDoobHorizonLaw_eq_withDensity, withDensity_apply _ hA]
    exact integral_toReal (hmeas t).aemeasurable
      (ae_of_all _ (strictDoobDensityProcess_lt_top D η x t))
  have hIntegrable (t : ℝ≥0) : Integrable (f t) μ := by
    apply integrable_toReal_of_lintegral_ne_top (hmeas t).aemeasurable
    have h := hMass t
    rw [strictDoobHorizonLaw_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h.trans_ne ENNReal.one_ne_top
  have hPast (s t : ℝ≥0) (hst : s ≤ t) (A : Set (Fin N → Ω)) (hA : MeasurableSet[ℱ s] A) :
      (∫ w in A, f s w ∂μ) = ∫ w in A, f t w ∂μ := by
    rw [hIntegral s (ℱ.le s A hA), hIntegral t (ℱ.le s A hA)]
    have he := strictDoobHorizonLaw_consistent D η x s (t-s) A hA
    rw [add_tsub_cancel_of_le hst] at he
    rw [he]
  refine ⟨hadapted, fun s t hst => ?_⟩
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hIntegrable t)
    (fun A _ _ => (hIntegrable s).integrableOn)
    (fun A hA _ => hPast s t hst A hA) (hadapted s).aestronglyMeasurable

/-- The density has continuous real paths, including when it vanishes at
the first collision. -/
theorem ae_continuous_strictDoobDensityProcess (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin N => P),
      Continuous (fun t => (strictDoobDensityProcess D η x t w).toReal) := by
  classical
  let b := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  filter_upwards [ae_continuous_independentAffineProcess D b x.val] with w hw
  have hc : Continuous (fun t => X t w) := hw
  let a (t : ℝ≥0) := strictDoobTerminalWeight η x t (X t w)
  let f (t : ℝ≥0) := max (a t) 0
  have ha : Continuous a := (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
    ((contDiff_descendingVandermonde.continuous.comp hc).div_const _)
  have hf : Continuous f := ha.max continuous_const
  by_cases h : ∃ T : ℝ≥0, w ∈ collisionObservationEvent X T
  · obtain ⟨T,hT⟩ := h
    obtain ⟨τ,hτ,hHit,hfirst⟩ := exists_earliestCollision X T w hc hT
    have hall (t : ℝ≥0) : w ∈ collisionObservationEvent X t ↔ τ ≤ t := by
      constructor
      · intro ht
        by_contra! hlt
        obtain ⟨u,hu,hcol⟩ := (mem_collisionObservationEvent_iff X t w hc).mp ht
        exact (not_le_of_gt hlt) ((hfirst u (hu.trans (hlt.le.trans hτ)) hcol).trans hu)
      · intro ht
        exact (mem_collisionObservationEvent_iff X t w hc).mpr ⟨τ,ht,hHit⟩
    have hZero : f τ = 0 := by
      obtain ⟨i,j,hij,he⟩ := hHit
      have hV : descendingVandermonde (X τ w) = 0 :=
        descendingVandermonde_eq_zero_of_not_injective _ fun hInj => hij (hInj he)
      simp [f, a, strictDoobTerminalWeight, hV]
    have hFrontier (t : ℝ≥0) (ht : t ∈ frontier (Ici τ)) : t = τ := by
      rcases eq_zero_or_pos τ with rfl | hτpos
      · have he : Ici (0 : ℝ≥0) = univ := eq_univ_of_forall fun _ => mem_Ici.mpr zero_le
        simp [he] at ht
      · have hn : (Iio τ).Nonempty := ⟨0,mem_Iio.mpr hτpos⟩
        rw [frontier_Ici' hn] at ht
        exact ht
    have hg : Continuous (fun t : ℝ≥0 => if t ∈ Ici τ then 0 else f t) :=
      continuous_if (fun t ht => (hFrontier t ht).symm ▸ hZero.symm)
        continuous_const.continuousOn hf.continuousOn
    convert hg using 1
    funext t
    change ((collisionObservationEvent X t)ᶜ.indicator
      (fun v => ENNReal.ofReal (strictDoobTerminalWeight η x t (X t v))) w).toReal = _
    by_cases ht : τ ≤ t
    · have hn : w ∉ (collisionObservationEvent X t)ᶜ := by
        intro hv
        change w ∉ collisionObservationEvent X t at hv
        exact hv ((hall t).mpr ht)
      rw [indicator_of_notMem hn]
      simp [ht]
    · rw [indicator_of_mem (show w ∈ (collisionObservationEvent X t)ᶜ from fun hv => ht ((hall t).mp hv))]
      simp [ht, f, a, ENNReal.toReal_ofReal']
  · push Not at h
    convert hf using 1
    funext t
    change ((collisionObservationEvent X t)ᶜ.indicator
      (fun v => ENNReal.ofReal (strictDoobTerminalWeight η x t (X t v))) w).toReal = f t
    rw [indicator_of_mem (show w ∈ (collisionObservationEvent X t)ᶜ from h t)]
    exact ENNReal.toReal_ofReal'

/-- On an earlier Brownian history, testing under the transformed horizon
law is equivalent to testing against the density at that earlier time. -/
theorem setIntegral_strictDoobHorizonLaw_eq_density (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) {u T : ℝ≥0} (hu : u ≤ T)
    {A : Set (Fin N → Ω)} (hA : MeasurableSet[independentAffineDriverFiltration D N u] A)
    {f : (Fin N → Ω) → ℝ} (hf : StronglyMeasurable[independentAffineDriverFiltration D N u] f) :
    (∫ w in A, f w ∂strictDoobHorizonLaw D η x T) =
      ∫ w in A, (strictDoobDensityProcess D η x u w).toReal * f w ∂Measure.pi (fun _ : Fin N => P) := by
  let m := (independentAffineDriverFiltration D N).le u
  let QT := strictDoobHorizonLaw D η x T
  let Qu := strictDoobHorizonLaw D η x u
  have htrim : QT.trim m = Qu.trim m := by
    refine @Measure.ext (Fin N → Ω) (independentAffineDriverFiltration D N u) _ _ fun B hB => ?_
    have h := strictDoobHorizonLaw_consistent D η x u (T-u) B hB
    rw [add_tsub_cancel_of_le hu] at h
    simpa only [trim_measurableSet_eq m hB] using h
  have hT := setIntegral_trim (μ := QT) m hf hA
  have hu' := setIntegral_trim (μ := Qu) m hf hA
  rw [htrim] at hT
  have hRes := hT.trans hu'.symm
  change (∫ w in A, f w ∂QT) = _
  rw [hRes]
  change (∫ w in A, f w ∂strictDoobHorizonLaw D η x u) = _
  rw [strictDoobHorizonLaw_eq_withDensity]
  exact setIntegral_withDensity_eq_setIntegral_toReal_smul
    ((measurable_strictDoobDensityProcess D η x u).mono m le_rfl)
    (ae_of_all _ (strictDoobDensityProcess_lt_top D η x u)) f (m A hA)

end ISDE.Finite
