import ISDE.Finite.StrictDoobHorizonLaw
import ISDE.Finite.IndependentAffineRestart

/-! The finite-horizon Doob path laws are Markov and agree on the Brownian past. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem survival_add_iff {A B : Type*} {X : ℝ≥0 → A → Fin N → ℝ}
    {Y : ℝ≥0 → B → Fin N → ℝ} {w : A} {v : B} {s t : ℝ≥0}
    (hX : Continuous (fun r => X r w)) (hY : ∀ r, X (s+r) w = Y r v) :
    w ∈ (collisionObservationEvent X (s+t))ᶜ ↔
      w ∈ (collisionObservationEvent X s)ᶜ ∧ v ∈ (collisionObservationEvent Y t)ᶜ := by
  have hYc : Continuous (fun r => Y r v) := by
    simp only [← hY]
    exact hX.comp (continuous_const.add continuous_id)
  simp only [Set.mem_compl_iff, mem_collisionObservationEvent_iff X _ w hX,
    mem_collisionObservationEvent_iff Y _ v hYc]
  constructor
  · intro h
    constructor
    · rintro ⟨r, hr, i, j, hij, he⟩
      exact h ⟨r, hr.trans le_self_add, i, j, hij, he⟩
    · rintro ⟨r, hr, i, j, hij, he⟩
      rw [← hY r] at he
      exact h ⟨s+r, add_le_add_right hr s, i, j, hij, he⟩
  · rintro ⟨hp, hf⟩ ⟨r, hr, i, j, hij, he⟩
    by_cases hrs : r ≤ s
    · exact hp ⟨r, hrs, i, j, hij, he⟩
    · have hrt : r-s ≤ t := tsub_le_iff_left.mpr hr
      have heq : s+(r-s) = r := add_tsub_cancel_of_le (le_of_not_ge hrs)
      apply hf
      refine ⟨r-s, hrt, i, j, hij, ?_⟩
      rwa [← hY (r-s), heq]

private noncomputable def strictDoobFutureWeight (η : ℝ) (t : ℝ≥0) (B : Set (Fin N → ℝ))
    (p : (Fin N → ℝ) × (Fin N → ℝ≥0 → ℝ)) : ℝ≥0∞ :=
  let b := 1-η/2-(N:ℝ)
  let Y := fun r => independentAffinePathMap b r (N := N)
  ((collisionObservationEvent Y t)ᶜ ∩ Y t ⁻¹' B).indicator
    (fun a => ENNReal.ofReal (Real.exp (-vandermondeEigenvalue η N * (t:ℝ)) *
      (descendingVandermonde (Y t a) / descendingVandermonde a.1))) p

private theorem measurable_strictDoobFutureWeight (η : ℝ) (t : ℝ≥0)
    {B : Set (Fin N → ℝ)} (hB : MeasurableSet B) :
    Measurable (strictDoobFutureWeight (N := N) η t B) := by
  let b := 1-η/2-(N:ℝ)
  let Y := fun r => independentAffinePathMap b r (N := N)
  have hY (r : ℝ≥0) : Measurable (Y r) := measurable_independentAffinePathMap b r N
  have hA : MeasurableSet (collisionObservationEvent Y t) :=
    measurableSet_collisionObservationEvent Y ⊤ hY t
  exact (measurable_const.mul
    ((contDiff_descendingVandermonde.continuous.measurable.comp (hY t)).div
      (contDiff_descendingVandermonde.continuous.measurable.comp measurable_fst))).ennreal_ofReal.indicator (hA.compl.inter (hY t hB))

private theorem lintegral_strictDoobFutureWeight (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : strictPositiveFiniteChamber N)
    {B : Set (Fin N → ℝ)} (hB : MeasurableSet B) :
    (∫⁻ w, strictDoobFutureWeight η t B (x.val, fun i r => D.B 0 r (w i))
      ∂Measure.pi (fun _ : Fin N => P)) =
      (strictDoobSemigroup D η N).kernel t x (Subtype.val ⁻¹' B) := by
  let b := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  let Y := fun r => independentAffinePathMap b r (N := N)
  let R (w : Fin N → Ω) := (x.val, fun i r => D.B 0 r (w i))
  have hX : Measurable (X t) := measurable_independentAffineProcess D b x.val t
  have h := strictDoobHorizonLaw_apply_indicator D η x t (hX hB)
  have hm := congrArg (fun ν : Measure (Fin N → ℝ) => ν B) (map_strictDoobHorizonLaw D η x t ht)
  change ((strictDoobHorizonLaw D η x t).map (X t)) B = _ at hm
  rw [Measure.map_apply hX hB, Measure.map_apply measurable_subtype_coe hB] at hm
  rw [← hm, h]
  apply lintegral_congr_ae
  filter_upwards [ae_independentAffineProcess_from_raw D b x.val] with w hw
  have hY : ∀ r, Y r (R w) = X r w := hw
  have he : (R w ∈ ((collisionObservationEvent Y t)ᶜ ∩ Y t ⁻¹' B)) ↔
      (w ∈ ((X t) ⁻¹' B ∩ (collisionObservationEvent X t)ᶜ)) := by
    simp only [mem_inter_iff, mem_preimage, Set.mem_compl_iff, collisionObservationEvent,
      Set.mem_ofPred_eq, hY, and_comm]
  change ((collisionObservationEvent Y t)ᶜ ∩ Y t ⁻¹' B).indicator
      (fun a => ENNReal.ofReal (Real.exp (-vandermondeEigenvalue η N * (t:ℝ)) *
        (descendingVandermonde (Y t a) / descendingVandermonde a.1))) (R w) =
    ((X t) ⁻¹' B ∩ (collisionObservationEvent X t)ᶜ).indicator
      (fun a => ENNReal.ofReal (strictDoobTerminalWeight η x t (X t a))) w
  by_cases hsurv : w ∈ ((X t) ⁻¹' B ∩ (collisionObservationEvent X t)ᶜ)
  · rw [indicator_of_mem (he.mpr hsurv), indicator_of_mem hsurv, hY]
    rfl
  · rw [indicator_of_notMem (fun hy => hsurv (he.mp hy)), indicator_of_notMem hsurv]

private theorem strictDoobTerminalWeight_add (η : ℝ) (s t : ℝ≥0)
    (x y : strictPositiveFiniteChamber N) (z : Fin N → ℝ) :
    ENNReal.ofReal (strictDoobTerminalWeight η x (s+t) z) =
      ENNReal.ofReal (strictDoobTerminalWeight η x s y.val) *
      ENNReal.ofReal (strictDoobTerminalWeight η y t z) := by
  have hx := descendingVandermonde_pos x.property.1
  have hy := descendingVandermonde_pos y.property.1
  have hp : 0 ≤ strictDoobTerminalWeight η x s y.val :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg hy.le hx.le)
  rw [← ENNReal.ofReal_mul hp]
  congr 1
  simp only [strictDoobTerminalWeight, NNReal.coe_add, mul_add, Real.exp_add]
  field_simp

/-- A measurable strict row selector, equal to its input on the open strict
chamber. The default is used only off that chamber. -/
noncomputable def strictDoobPathRow (x : strictPositiveFiniteChamber N) (y : Fin N → ℝ) :
    strictPositiveFiniteChamber N := by
  classical
  exact if hy : y ∈ strictPositiveFiniteChamber N then ⟨y,hy⟩ else x

theorem strictDoobPathRow_eq (x : strictPositiveFiniteChamber N) {y : Fin N → ℝ}
    (hy : y ∈ strictPositiveFiniteChamber N) :
    strictDoobPathRow x y = ⟨y, hy⟩ := by simp [strictDoobPathRow, hy]

theorem measurable_strictDoobPathRow (x : strictPositiveFiniteChamber N) :
    Measurable (strictDoobPathRow x) := by
  classical
  let d : DecidablePred (· ∈ strictPositiveFiniteChamber N) := Classical.decPred _
  let u : (Fin N → ℝ) → (Fin N → ℝ) :=
    @Set.piecewise _ _ (strictPositiveFiniteChamber N) id (fun _ => x.val) d
  apply (MeasurableEmbedding.subtype_coe (isOpen_strictPositiveFiniteChamber N).measurableSet).measurable_comp_iff.mp
  have hm : Measurable u := measurable_id.piecewise
    (isOpen_strictPositiveFiniteChamber N).measurableSet measurable_const
  have he : Subtype.val ∘ strictDoobPathRow x = u := by
    funext y
    by_cases hy : y ∈ strictPositiveFiniteChamber N <;>
      simp [u, strictDoobPathRow, hy, Set.piecewise]
  rwa [he]

/-- The exact strict Doob path law at horizon s+t has its advertised
transition kernel on every event of the original joint driver past at s. -/
theorem strictDoobHorizonLaw_markov (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (s t : ℝ≥0) (ht : 0 < t)
    (A : Set (Fin N → Ω)) (hA : MeasurableSet[independentAffineDriverFiltration D N s] A)
    (B : Set (Fin N → ℝ)) (hB : MeasurableSet B) :
    let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
    strictDoobHorizonLaw D η x (s+t) (A ∩ X (s+t) ⁻¹' B) =
      ∫⁻ w in A, (strictDoobSemigroup D η N).kernel t (strictDoobPathRow x (X s w))
        (Subtype.val ⁻¹' B) ∂strictDoobHorizonLaw D η x s := by
  dsimp only
  let b := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  let μ := Measure.pi (fun _ : Fin N => P)
  let Y := fun r => independentAffinePathMap b r (N := N)
  let Past := (collisionObservationEvent X s)ᶜ
  let Future := (collisionObservationEvent Y t)ᶜ ∩ Y t ⁻¹' B
  let V (w : Fin N → Ω) (i : Fin N) (r : ℝ≥0) := D.B 0 (s + r) (w i) - D.B 0 s (w i)
  let F := strictDoobFutureWeight (N := N) η t B
  let q (p : (Fin N → ℝ) × (Fin N → ℝ≥0 → ℝ)) := ENNReal.ofReal
    (Real.exp (-vandermondeEigenvalue η N * (t:ℝ)) *
      (descendingVandermonde (Y t p) / descendingVandermonde p.1))
  let qs w := ENNReal.ofReal (strictDoobTerminalWeight η x s (X s w))
  let g := (A ∩ Past).indicator qs
  let k w := (strictDoobSemigroup D η N).kernel t (strictDoobPathRow x (X s w))
    (Subtype.val ⁻¹' B)
  have hk : Measurable k :=
    (((strictDoobSemigroup D η N).kernel t).measurable_coe (measurable_subtype_coe hB)).comp
      ((measurable_strictDoobPathRow x).comp (measurable_independentAffineProcess D b x.val s))
  have hA' : MeasurableSet A := (independentAffineDriverFiltration D N).le s A hA
  have hPast : MeasurableSet[independentAffineDriverFiltration D N s] Past :=
    (measurableSet_collisionObservationEvent X (independentAffineDriverFiltration D N)
      (measurable_independentAffineProcess_natural D b x.val) s).compl
  have hPast' : MeasurableSet Past := (independentAffineDriverFiltration D N).le s Past hPast
  have hqs : Measurable[independentAffineDriverFiltration D N s] qs :=
    (measurable_strictDoobTerminalWeight η x s).ennreal_ofReal.comp
      (measurable_independentAffineProcess_natural D b x.val s)
  have hqs' : Measurable qs := hqs.mono ((independentAffineDriverFiltration D N).le s) le_rfl
  have hg : Measurable[independentAffineDriverFiltration D N s] g := hqs.indicator (hA.inter hPast)
  have hMem : ∀ᵐ w ∂μ, w ∈ Past → X s w ∈ strictPositiveFiniteChamber N :=
    (ae_restrict_iff' hPast').mp
      ((independentAffineSurvival_ae_strict_paths D η x s).mono fun _ hw => hw.2.2 s le_rfl)
  change strictDoobHorizonLaw D η x (s+t) (A ∩ X (s+t) ⁻¹' B) =
    ∫⁻ w in A, k w ∂strictDoobHorizonLaw D η x s
  calc
    strictDoobHorizonLaw D η x (s+t) (A ∩ X (s+t) ⁻¹' B) =
        ∫⁻ w, g w * F (X s w,V w) ∂μ := by
      rw [strictDoobHorizonLaw_apply_indicator D η x (s+t)
        (hA'.inter (measurable_independentAffineProcess D b x.val (s+t) hB))]
      apply lintegral_congr_ae
      filter_upwards [ae_independentAffineProcess_restart D b x.val s,
        ae_continuous_independentAffineProcess D b x.val, hMem] with w hw hc hm
      have he := survival_add_iff (Y := Y) (t := t) hc hw
      have hEnd : X (s+t) w = Y t (X s w,V w) := hw t
      have hEvent : w ∈ ((A ∩ X (s+t) ⁻¹' B) ∩ (collisionObservationEvent X (s+t))ᶜ) ↔
          w ∈ A ∩ Past ∧ (X s w,V w) ∈ Future := by
        change (_ ∧ X (s+t) w ∈ B) ∧ w ∈ (collisionObservationEvent X (s+t))ᶜ ↔
          (_ ∧ w ∈ (collisionObservationEvent X s)ᶜ) ∧
            (X s w,V w) ∈ (collisionObservationEvent Y t)ᶜ ∧ Y t (X s w,V w) ∈ B
        rw [hEnd, he]
        tauto
      by_cases hgood : w ∈ ((A ∩ X (s+t) ⁻¹' B) ∩ (collisionObservationEvent X (s+t))ᶜ)
      · obtain ⟨hAP,hf⟩ := hEvent.mp hgood
        let y : strictPositiveFiniteChamber N := ⟨X s w,hm hAP.2⟩
        rw [indicator_of_mem hgood]
        change ENNReal.ofReal (strictDoobTerminalWeight η x (s+t) (X (s+t) w)) =
          g w * Future.indicator q (X s w,V w)
        dsimp only [g]
        rw [indicator_of_mem hAP, indicator_of_mem hf, hEnd]
        exact strictDoobTerminalWeight_add η s t x y (Y t (X s w,V w))
      · rw [indicator_of_notMem hgood]
        change (0 : ℝ≥0∞) = g w * Future.indicator q (X s w,V w)
        by_cases hAP : w ∈ A ∩ Past
        · have hf : (X s w,V w) ∉ Future := fun h => hgood (hEvent.mpr ⟨hAP,h⟩)
          rw [indicator_of_notMem hf, mul_zero]
        · have hz : g w = 0 := indicator_of_notMem hAP _
          rw [hz, zero_mul]
    _ = ∫⁻ w, g w * (∫⁻ w', F (X s w,fun i r => D.B 0 r (w' i)) ∂μ) ∂μ :=
      lintegral_independentAffineFuture D b x.val s hg (measurable_strictDoobFutureWeight η t hB)
    _ = ∫⁻ w, g w * k w ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hMem] with w hw
      by_cases hAP : w ∈ A ∩ Past
      · let y : strictPositiveFiniteChamber N := ⟨X s w,hw hAP.2⟩
        have hf := lintegral_strictDoobFutureWeight D η t ht y hB
        change (∫⁻ w', F (X s w,fun i r => D.B 0 r (w' i)) ∂μ) =
          (strictDoobSemigroup D η N).kernel t y (Subtype.val ⁻¹' B) at hf
        change _ = g w * (strictDoobSemigroup D η N).kernel t (strictDoobPathRow x (X s w))
          (Subtype.val ⁻¹' B)
        rw [hf, strictDoobPathRow_eq x (hw hAP.2)]
      · have hz : g w = 0 := indicator_of_notMem hAP _
        rw [hz, zero_mul, zero_mul]
    _ = ∫⁻ w in A, k w ∂strictDoobHorizonLaw D η x s := by
      change _ = ∫⁻ w in A, k w ∂(μ.restrict Past).withDensity qs
      rw [setLIntegral_withDensity_eq_setLIntegral_mul (μ.restrict Past) hqs' hk hA',
        Measure.restrict_restrict hA', ← lintegral_indicator (hA'.inter hPast')]
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ A ∩ Past <;> simp [g, hw]

/-- The transformed law at horizon s+t agrees with the transformed law at s
on every event in the original joint Brownian past at s. -/
theorem strictDoobHorizonLaw_consistent (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (s t : ℝ≥0)
    (A : Set (Fin N → Ω)) (hA : MeasurableSet[independentAffineDriverFiltration D N s] A) :
    strictDoobHorizonLaw D η x (s+t) A = strictDoobHorizonLaw D η x s A := by
  by_cases ht : 0 < t
  · have h := strictDoobHorizonLaw_markov D η x s t ht A hA univ MeasurableSet.univ
    dsimp only at h
    let := (strictDoobSemigroup D η N).markov t
    have hprob (y : strictPositiveFiniteChamber N) :
        (strictDoobSemigroup D η N).kernel t y univ = 1 := measure_univ
    simpa only [preimage_univ, inter_univ, hprob, lintegral_one,
      Measure.restrict_apply_univ] using h
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
    simp [ht0]

end ISDE.Finite
