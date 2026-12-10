import ISDE.Finite.FiniteParticleLawUniqueness
import ISDE.Finite.ScalarAffineFlow
import ISDE.Finite.StrictDoobLogCoordinates

/-! The logarithmic coordinate equation and drift bound of §4.1 at an
arbitrary finite rank. -/

open Filter Finset MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : strictPositiveFiniteChamber N}

private theorem ae_particleOneIto_eq_B_sub (i : Fin N) :
    ∀ᵐ w ∂P, ∀ t, particleOneIto D i t w = D.B i t w - D.B i 0 w := by
  let a (q : ℚ) := (q : ℝ).toNNReal
  have hd : DenseRange a :=
    (show Function.Surjective Real.toNNReal from fun r => ⟨(r : ℝ), Real.toNNReal_coe⟩).denseRange.comp
      Rat.denseRange_cast continuous_real_toNNReal
  have hQ (q : ℚ) : ∀ᵐ w ∂P, particleOneIto D i (a q) w = D.B i (a q) w - D.B i 0 w :=
    continuousLocalIto_one_eq_B_sub D i (a q)
  have hC : ∀ᵐ w ∂P, Continuous (fun t => particleOneIto D i t w) :=
    (continuousLocalIto_spec (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const)).2.1
  filter_upwards [hC, (D.brownian i).cont, ae_all_iff.mpr hQ] with w hI hB hq t
  exact hd.induction_on t (isClosed_eq hI (hB.sub continuous_const)) hq

private theorem exists_coordinate_buffer_strictCompact (i : Fin N) (n : ℕ) :
    ∃ δ > 0, ∀ z ∈ strictCompact N n, 2 * δ < z i := by
  by_cases h : (strictCompact N n).Nonempty
  · obtain ⟨z, hz, hmin⟩ := (isCompact_strictCompact N n).exists_isMinOn h
      (continuous_apply i).continuousOn
    have hzi := (strictCompact_subset N n hz).2 i
    refine ⟨z i / 4, by positivity, fun y hy => ?_⟩
    have hle : z i ≤ y i := hmin hy
    linarith
  · exact ⟨1, zero_lt_one, fun z hz => (h ⟨z, hz⟩).elim⟩

/-- Equation (111), in the unscaled row. The same original Brownian driver
and one event for every time are retained. -/
theorem StrictParticleSolution.ae_log_equation (S : StrictParticleSolution D η x) (i : Fin N) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, Real.log (S.X t w i) - Real.log (x.val i) =
      D.B i t w + ∫ r in Ioc (0 : ℝ) (t : ℝ), unscaledParticleLogDrift η (S.X r.toNNReal w) i := by
  have hEq (n : ℕ) : ∀ᵐ w ∂P, ∀ T : ℝ≥0, (∀ s ≤ T, S.X s w ∈ strictCompact N n) →
      Real.log (S.X T w i) - Real.log (S.X 0 w i) = particleOneIto D i T w +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), unscaledInteractingDrift η (S.X r.toNNReal w) i /
          S.X r.toNNReal w i) - (T : ℝ) / 2 := by
    obtain ⟨δ, hδ, hbuf⟩ := exists_coordinate_buffer_strictCompact i n
    obtain ⟨b, L, hL, hb⟩ := exists_unscaledInteractingDrift_cutoff η
      (isCompact_strictCompact N n) (strictCompact_subset N n)
    have hS : ∀ᵐ w ∂P, ∀ T : ℝ≥0, (T : WithTop ℝ≥0) ≤ ⊤ →
        (∀ s ≤ T, S.X s w ∈ strictCompact N n) →
        S.X T w i - S.X 0 w i - (∫ r in Ioc (0 : ℝ) (T : ℝ),
          unscaledInteractingDrift η (S.X r.toNNReal w) i) =
          unscaledParticleLocalIto D S.X S.adapted S.continuous i T w := by
      filter_upwards [S.initial, S.equation] with w h0 he T _ _
      change S.X 0 w = x.val at h0
      rw [h0, he T i]
      ring
    exact (particle_log_equation_on_prefix D η ⊤ b hL.continuous hb S.X S.adapted
      S.continuous i hS hδ hbuf).mono fun _ h T hT => h T le_top hT T le_rfl
  filter_upwards [ae_all_iff.mpr hEq, S.continuous, S.strict, S.initial,
    ae_particleOneIto_eq_B_sub (D := D) i, (D.brownian i).toIsPreBrownianReal.eval_zero_ae_eq_zero]
    with w hE hC hstrict h0 hB hB0 T
  let K := (fun t => S.X t w) '' Icc (0 : ℝ≥0) T
  have hK : IsCompact K := isCompact_Icc.image hC
  have hKU : K ⊆ strictPositiveFiniteChamber N := by
    rintro _ ⟨t, _, rfl⟩
    exact hstrict t
  obtain ⟨n, hn⟩ := (eventually_subset_strictInterior hK hKU).exists
  have htemp := hE n T fun s hs => strictInterior_subset N n (hn (mem_image_of_mem _ ⟨bot_le, hs⟩))
  have hc : Continuous (fun r : ℝ => unscaledParticleLogDrift η (S.X r.toNNReal w) i) :=
    (continuousOn_unscaledParticleLogDrift (N := N) η i).comp_continuous
      (hC.comp continuous_real_toNNReal) (fun r => hstrict r.toNNReal)
  have hc' : Continuous (fun r : ℝ => unscaledInteractingDrift η (S.X r.toNNReal w) i /
      S.X r.toNNReal w i) := by
    convert hc.add (continuous_const (y := (1/2 : ℝ))) using 1
    funext r
    simp [unscaledParticleLogDrift]
  have hi := hc'.intervalIntegrable (μ := volume) 0 (T : ℝ)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg] at hi
  change S.X 0 w = x.val at h0
  change D.B i 0 w = 0 at hB0
  rw [h0, hB T, hB0, sub_zero] at htemp
  rw [htemp]
  unfold unscaledParticleLogDrift
  rw [integral_sub hi (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
  simp [Real.volume_Ioc, measureReal_def]
  ring

/-- The algebraic form of the finite logarithmic drift in (111). -/
theorem unscaledParticleLogDrift_eq (η : ℝ) {z : Fin N → ℝ}
    (hz : z ∈ strictPositiveFiniteChamber N) (i : Fin N) :
    unscaledParticleLogDrift η z i = -(1 + η) / 2 + 1 / (2 * z i) +
      ∑ j, if j = i then 0 else z j / (z i - z j) := by
  have hi := (hz.2 i).ne'
  unfold unscaledParticleLogDrift unscaledInteractingDrift
  rw [add_div, add_div, Finset.sum_div]
  have hterm (j : Fin N) : interaction z i j / z i = if j = i then 0 else z j / (z i - z j) := by
    by_cases hj : j = i
    · simp [interaction, hj]
    · simp only [interaction, ite_eq_right hj]
      rw [mul_div_assoc, mul_div_cancel_left₀ _ hi]
  simp_rw [hterm]
  field_simp [hi]
  ring

/-- Each upper particle contributes at least `-1/δ` while the lower
particles contribute nonnegative drift. The threshold is a relative gap. -/
theorem unscaledParticleLogDrift_lower_of_relative_gap (η : ℝ) {z : Fin N → ℝ}
    (hz : z ∈ strictPositiveFiniteChamber N) (i : Fin N) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j < i, δ ≤ 1 - z i / z j) :
    -|(1 + η) / 2| - (i.val : ℝ) / δ ≤ unscaledParticleLogDrift η z i := by
  rw [unscaledParticleLogDrift_eq η hz i]
  have hsum (j : Fin N) : (if j < i then -δ⁻¹ else 0) ≤
      (if j = i then 0 else z j / (z i - z j)) := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · rw [if_pos hj, if_neg hj.ne]
      have hd : 0 < 1 - z i / z j := hδ.trans_le (hgap j hj)
      rw [show z j / (z i - z j) = -(1 - z i / z j)⁻¹ by
        rw [show 1 - z i / z j = (z j - z i) / z j by field_simp [(hz.2 j).ne'],
          inv_div, ← div_neg, neg_sub]]
      exact neg_le_neg (inv_anti₀ hδ (hgap j hj))
    · simp
    · rw [if_neg hj.not_gt, if_neg hj.ne']
      exact div_nonneg (hz.2 j).le (sub_nonneg.mpr (hz.1 hj).le)
  have hsum' := Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun j _ => hsum j)
  rw [← Finset.sum_filter, show univ.filter (· < i) = Finset.Iio i from by ext j; simp,
    sum_const, Fin.card_Iio, nsmul_eq_mul] at hsum'
  have hnonneg : 0 ≤ 1 / (2 * z i) := by positivity [hz.2 i]
  have habs := le_abs_self ((1 + η) / 2)
  rw [show (i.val : ℝ) / δ = (i.val : ℝ) * δ⁻¹ from div_eq_mul_inv _ _]
  nlinarith only [hsum', hnonneg, habs]

end ISDE.Finite
