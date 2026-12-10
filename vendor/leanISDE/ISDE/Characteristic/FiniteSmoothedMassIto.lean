import ISDE.Finite.ScaledParticleSourceEquation
import LaguerreEvolution.Internal.JacobiSmoothLogGap
import LaguerreEvolution.Internal.ScalarItoFormula

/-! A smooth logarithmic finite-mass observable and its exact finite SDE.
The coefficients follow the scaled equation (10), including closed starts. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

/-- Bounded multiplicative-noise coefficient for one smoothed mass coordinate. -/
noncomputable def finiteSmoothedMassCoefficient (ε : ℝ) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  ε * z i / (ε + z i)

/-- The finite regularized tail mass in the drift of the logarithmic observable. -/
noncomputable def finiteSmoothedMassTail (ε : ℝ) (z : Fin N → ℝ) : ℝ :=
  ∑ i, finiteSmoothedMassCoefficient ε z i

/-- The finite logarithmic mass observable on a nonnegative row. -/
noncomputable def finiteSmoothedMass (ε : ℝ) (z : Fin N → ℝ) : ℝ :=
  ∑ i, ε * Real.log (1 + z i / ε)

/-- The closed finite drift after pair cancellation. -/
noncomputable def finiteSmoothedMassDrift (η ε : ℝ) (N : ℕ) (A : ℝ) : ℝ :=
  1 / 2 - (η / 2) * A - A^2 / (2 * ε) - A / (2 * (N : ℝ) * ε)

theorem finiteSmoothedMassCoefficient_nonneg {ε : ℝ} (hε : 0 < ε)
    {z : Fin N → ℝ} (hz : ∀ i, 0 ≤ z i) (i : Fin N) :
    0 ≤ finiteSmoothedMassCoefficient ε z i :=
  div_nonneg (mul_nonneg hε.le (hz i)) (add_nonneg hε.le (hz i))

theorem finiteSmoothedMassCoefficient_le {ε : ℝ} (hε : 0 < ε)
    {z : Fin N → ℝ} (hz : ∀ i, 0 ≤ z i) (i : Fin N) :
    finiteSmoothedMassCoefficient ε z i ≤ ε := by
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hε (hz i))).mpr
  nlinarith [sq_nonneg ε]

theorem finiteSmoothedMassCoefficient_le_coordinate {ε : ℝ} (hε : 0 < ε)
    {z : Fin N → ℝ} (hz : ∀ i, 0 ≤ z i) (i : Fin N) :
    finiteSmoothedMassCoefficient ε z i ≤ z i := by
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hε (hz i))).mpr
  nlinarith [sq_nonneg (z i)]

theorem sum_sq_finiteSmoothedMassCoefficient_le {ε : ℝ} (hε : 0 < ε)
    {z : Fin N → ℝ} (hz : ∀ i, 0 ≤ z i) :
    (∑ i, (finiteSmoothedMassCoefficient ε z i)^2) ≤ ε * ∑ i, z i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h0 := finiteSmoothedMassCoefficient_nonneg hε hz i
  have h1 := finiteSmoothedMassCoefficient_le hε hz i
  have h2 := finiteSmoothedMassCoefficient_le_coordinate hε hz i
  calc
    _ ≤ ε * finiteSmoothedMassCoefficient ε z i := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hε.le

private theorem smoothedPair (ε : ℝ) (hε : 0 < ε) (z : Fin N → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hDistinct : Function.Injective z) (i j : Fin N) :
    ε / (ε + z i) * interaction z i j + ε / (ε + z j) * interaction z j i =
      if j = i then 0 else -(finiteSmoothedMassCoefficient ε z i *
        finiteSmoothedMassCoefficient ε z j) / ε := by
  by_cases hji : j = i
  · subst j
    simp [interaction]
  · rw [interaction, interaction, ite_eq_right hji, ite_eq_right (Ne.symm hji), ite_eq_right hji]
    unfold finiteSmoothedMassCoefficient
    field_simp [hε.ne', (add_pos_of_pos_of_nonneg hε (hz i)).ne',
      (add_pos_of_pos_of_nonneg hε (hz j)).ne', sub_ne_zero.mpr (hDistinct.ne (Ne.symm hji)),
      sub_ne_zero.mpr (hDistinct.ne hji)]
    ring

private theorem sum_weighted_interaction (ε : ℝ) (hε : 0 < ε) (z : Fin N → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hDistinct : Function.Injective z) :
    (∑ i, ε / (ε + z i) * ∑ j, interaction z i j) =
      -(finiteSmoothedMassTail ε z ^ 2 - ∑ i, finiteSmoothedMassCoefficient ε z i ^ 2) /
        (2 * ε) := by
  let K := finiteSmoothedMassCoefficient ε z
  let S := ∑ i, ε / (ε + z i) * ∑ j, interaction z i j
  have hSwap : S = ∑ i, ∑ j, ε / (ε + z j) * interaction z j i := by
    dsimp [S]
    simp_rw [mul_sum]
    exact sum_comm
  have hDouble : 2 * S = ∑ i, ∑ j,
      if j = i then 0 else -(K i * K j) / ε := by
    calc
      _ = S + S := by ring
      _ = ∑ i, ∑ j, (ε / (ε + z i) * interaction z i j +
          ε / (ε + z j) * interaction z j i) := by
        conv_lhs => rhs; rw [hSwap]
        dsimp [S]
        simp only [mul_sum, sum_add_distrib]
      _ = _ := by apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; exact smoothedPair ε hε z hz hDistinct i j
  have hRow (i : Fin N) : (∑ j, if j = i then 0 else -(K i * K j) / ε) =
      -(K i * ∑ j, K j - K i ^ 2) / ε := by
    have hE := sum_erase_add univ (fun j => K i * K j) (mem_univ i)
    have hErase : (∑ j, if j = i then 0 else -(K i * K j) / ε) =
        ∑ j ∈ univ.erase i, -(K i * K j) / ε := by
      rw [← sum_erase_add univ (fun j => if j = i then 0 else -(K i * K j) / ε) (mem_univ i)]
      simp only [ite_true, add_zero]
      apply sum_congr rfl
      intro j hj
      rw [ite_eq_right (ne_of_mem_erase hj)]
    rw [hErase, ← sum_div, sum_neg_distrib]
    congr 2
    conv_rhs at hE => rw [← mul_sum]
    nlinarith only [hE]
  simp_rw [hRow] at hDouble
  rw [← sum_div, sum_neg_distrib, sum_sub_distrib, ← sum_mul] at hDouble
  rw [← pow_two (∑ i, K i)] at hDouble
  change 2 * S = -(finiteSmoothedMassTail ε z ^ 2 - ∑ i, K i ^ 2) / ε at hDouble
  change S = _
  field_simp [hε.ne'] at hDouble ⊢
  linarith

/-- The interaction cancels exactly in the smoothed logarithmic drift,
including the finite immigration correction. -/
theorem sum_finiteSmoothedMass_ito_drift (η : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hN : 0 < N) (z : WFin N) (hDistinct : Function.Injective z.val) :
    (∑ i, (ε / (ε + z.val i) * finiteDrift η i z -
      ε * z.val i ^ 2 / (2 * (ε + z.val i)^2))) =
      finiteSmoothedMassDrift η ε N (finiteSmoothedMassTail ε z.val) := by
  let K := finiteSmoothedMassCoefficient ε z.val
  let A := finiteSmoothedMassTail ε z.val
  let Q := ∑ i, (K i)^2
  let S := ∑ i, ε / (ε + z.val i) * ∑ j, interaction z.val i j
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hTerm (i : Fin N) :
      ε / (ε + z.val i) * finiteDrift η i z - ε * z.val i ^ 2 / (2 * (ε + z.val i)^2) =
        -(η/2) * K i + (1 / (2*(N:ℝ))) * (1 - K i / ε) +
          ε / (ε + z.val i) * ∑ j, interaction z.val i j - (K i)^2 / (2*ε) := by
    dsimp [K, finiteSmoothedMassCoefficient, finiteDrift]
    field_simp [hε.ne', (add_pos_of_pos_of_nonneg hε (z.property.2 i)).ne', hNR]
    ring
  have hSum : (∑ i, (ε / (ε + z.val i) * finiteDrift η i z -
      ε * z.val i ^ 2 / (2 * (ε + z.val i)^2))) =
      -(η/2)*A + 1/2 - A/(2*(N:ℝ)*ε) + S - Q/(2*ε) := by
    have hs := sum_congr (s₁ := (univ : Finset (Fin N))) rfl (fun i _ => hTerm i)
    rw [hs]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change -(η/2) * A + (1 / (2*(N:ℝ))) * ((N:ℝ) * 1 - A/ε) + S - Q/(2*ε) = _
    field_simp [hNR, hε.ne']
    ring
  have hS : S = -(A^2 - Q)/(2*ε) := sum_weighted_interaction ε hε z.val z.property.2 hDistinct
  rw [hSum, hS]
  unfold finiteSmoothedMassDrift
  field_simp [hε.ne']
  ring

/-- A global C² representative of the nonnegative logarithmic profile. -/
noncomputable def finiteSmoothedMassProfile (ε z : ℝ) : ℝ :=
  ε * (-Real.log ε + jacobiSmoothLogGap (ε / 2) (ε + z))

theorem contDiff_finiteSmoothedMassProfile {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (finiteSmoothedMassProfile ε) :=
  contDiff_const.mul (contDiff_const.add
    ((jacobiSmoothLogGap_contDiff _ (half_pos hε)).comp (contDiff_const.add contDiff_id)))

/-- All source jets of the logarithmic profile, including the zero endpoint. -/
theorem finiteSmoothedMassProfile_jets {ε z : ℝ} (hε : 0 < ε) (hz : 0 ≤ z) :
    finiteSmoothedMassProfile ε z = ε * Real.log (1 + z / ε) ∧
      deriv (finiteSmoothedMassProfile ε) z = ε / (ε + z) ∧
      iteratedDeriv 2 (finiteSmoothedMassProfile ε) z = -ε / (ε + z)^2 := by
  have h := jacobiSmoothLogGap_log_jets (ε/2) (half_pos hε) (ε+z)
    (by rw [abs_of_pos (add_pos_of_pos_of_nonneg hε hz)]; linarith)
  constructor
  · rw [finiteSmoothedMassProfile, h.1, abs_of_pos (add_pos_of_pos_of_nonneg hε hz)]
    have he : 1 + z / ε = (ε + z) / ε := by field_simp
    rw [he, Real.log_div (add_pos_of_pos_of_nonneg hε hz).ne' hε.ne']
    ring
  constructor
  · unfold finiteSmoothedMassProfile
    rw [deriv_const_mul_field, deriv_const_add,
      deriv_comp_const_add, h.2.1]
    ring
  · unfold finiteSmoothedMassProfile
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_const_add (by norm_num), iteratedDeriv_comp_const_add]
    dsimp only
    rw [h.2.2]
    ring

section Source

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : WFin N}

/-- The source row in the scale of equation (10). -/
noncomputable def finiteSmoothedMassSourceRow (S : ClosedParticleSolution D η x)
    (t : Time) (w : Ω) (i : Fin N) : ℝ := S.X t w i / (N : ℝ)

private theorem sourceCoordinate_adapted (S : ClosedParticleSolution D η x) (i : Fin N) :
    StronglyAdapted D.filtration (fun t w => finiteSmoothedMassSourceRow S t w i) :=
  fun t => by
    simpa only [finiteSmoothedMassSourceRow, div_eq_inv_mul] using
      ((continuous_apply i).comp_stronglyMeasurable (S.adapted t)).const_mul ((N:ℝ)⁻¹)

private theorem sourceCoordinate_continuous (S : ClosedParticleSolution D η x) (i : Fin N) :
    ∀ᵐ w ∂P, Continuous (fun t => finiteSmoothedMassSourceRow S t w i) :=
  S.continuous.mono fun _ hc => ((continuous_apply i).comp hc).div_const _

/-- A globally continuous adapted representative of the bounded physical
coefficient. On the nonnegative source paths it is εbᵢ/(ε+bᵢ). -/
noncomputable def finiteSmoothedMassSourceNoise (S : ClosedParticleSolution D η x)
    (ε : ℝ) (i : Fin N) (t : Time) (w : Ω) : ℝ :=
  deriv (finiteSmoothedMassProfile ε) (finiteSmoothedMassSourceRow S t w i) *
    finiteSmoothedMassSourceRow S t w i

theorem finiteSmoothedMassSourceNoise_adapted (S : ClosedParticleSolution D η x)
    {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    StronglyAdapted D.filtration (finiteSmoothedMassSourceNoise S ε i) := by
  have hc : Continuous (deriv (finiteSmoothedMassProfile ε)) :=
    ((contDiff_finiteSmoothedMassProfile hε).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv_one
  exact fun t => (hc.comp_stronglyMeasurable (sourceCoordinate_adapted S i t)).mul
    (sourceCoordinate_adapted S i t)

theorem finiteSmoothedMassSourceNoise_continuous (S : ClosedParticleSolution D η x)
    {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    ∀ᵐ w ∂P, Continuous (fun t => finiteSmoothedMassSourceNoise S ε i t w) := by
  have hc : Continuous (deriv (finiteSmoothedMassProfile ε)) :=
    ((contDiff_finiteSmoothedMassProfile hε).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv_one
  exact (sourceCoordinate_continuous S i).mono fun _ h => (hc.comp h).mul h

/-- The actual sum of canonical Itô integrals in the smoothed mass equation. -/
noncomputable def finiteSmoothedMassSourceMartingale (S : ClosedParticleSolution D η x)
    {ε : ℝ} (hε : 0 < ε) (t : Time) (w : Ω) : ℝ :=
  ∑ i, continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    (finiteSmoothedMassSourceNoise S ε i) (finiteSmoothedMassSourceNoise_adapted S hε i)
      (finiteSmoothedMassSourceNoise_continuous S hε i) t w

private theorem ae_sourceRow_nonnegative (S : ClosedParticleSolution D η x) :
    ∀ᵐ w ∂P, ∀ t i, 0 ≤ finiteSmoothedMassSourceRow S t w i := by
  filter_upwards [S.initial, S.strict] with w h0 hs t i
  unfold finiteSmoothedMassSourceRow
  apply div_nonneg _ (Nat.cast_nonneg N)
  rcases eq_zero_or_pos t with rfl | ht
  · rw [h0]
    exact x.property.2 i
  · exact ((hs t ht).2 i).le

theorem ae_finiteSmoothedMassSourceNoise_eq (S : ClosedParticleSolution D η x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ w ∂P, ∀ t i, finiteSmoothedMassSourceNoise S ε i t w =
      finiteSmoothedMassCoefficient ε (finiteSmoothedMassSourceRow S t w) i := by
  filter_upwards [ae_sourceRow_nonnegative S] with w hw t i
  rw [finiteSmoothedMassSourceNoise, (finiteSmoothedMassProfile_jets hε (hw t i)).2.1]
  unfold finiteSmoothedMassCoefficient
  ring

/-- Uniform boundedness of every source noise coefficient. -/
theorem ae_finiteSmoothedMassSourceNoise_bounds (S : ClosedParticleSolution D η x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ w ∂P, ∀ t i, 0 ≤ finiteSmoothedMassSourceNoise S ε i t w ∧
      finiteSmoothedMassSourceNoise S ε i t w ≤ ε := by
  filter_upwards [ae_sourceRow_nonnegative S, ae_finiteSmoothedMassSourceNoise_eq S hε]
    with w hw he t i
  rw [he]
  exact ⟨finiteSmoothedMassCoefficient_nonneg hε (hw t) i,
    finiteSmoothedMassCoefficient_le hε (hw t) i⟩

/-- The bracket density is bounded by ε times the scaled trace. -/
theorem ae_finiteSmoothedMassSourceNoise_sq_le_trace (S : ClosedParticleSolution D η x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ w ∂P, ∀ t,
      (∑ i, (finiteSmoothedMassSourceNoise S ε i t w)^2) ≤
        ε * ∑ i, finiteSmoothedMassSourceRow S t w i := by
  filter_upwards [ae_sourceRow_nonnegative S, ae_finiteSmoothedMassSourceNoise_eq S hε]
    with w hw he t
  simp_rw [he]
  exact sum_sq_finiteSmoothedMassCoefficient_le hε (hw t)

set_option backward.isDefEq.respectTransparency false in
private theorem scalar_canonical_smoothed_ito (S : ClosedParticleSolution D η x)
    {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    ∀ᵐ w ∂P, ∀ T,
      finiteSmoothedMassProfile ε (finiteSmoothedMassSourceRow S T w i) -
        finiteSmoothedMassProfile ε (finiteSmoothedMassSourceRow S 0 w i) =
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
        (finiteSmoothedMassSourceNoise S ε i) (finiteSmoothedMassSourceNoise_adapted S hε i)
          (finiteSmoothedMassSourceNoise_continuous S hε i) T w +
      (∫ r in Ioc (0:ℝ) (T:ℝ), deriv (finiteSmoothedMassProfile ε)
          (finiteSmoothedMassSourceRow S r.toNNReal w i) *
            ((N:ℝ)⁻¹ * unscaledInteractingDrift η (S.X r.toNNReal w) i)) +
      (1/2:ℝ) * ∫ r in Ioc (0:ℝ) (T:ℝ), iteratedDeriv 2 (finiteSmoothedMassProfile ε)
        (finiteSmoothedMassSourceRow S r.toNNReal w i) *
          (finiteSmoothedMassSourceRow S r.toNNReal w i)^2 := by
  let U := fun t w => finiteSmoothedMassSourceRow S t w i
  let a := fun t w => (N:ℝ)⁻¹ * unscaledInteractingDrift η (S.X t w) i
  have hUa := sourceCoordinate_adapted S i
  have hUc := sourceCoordinate_continuous S i
  have ha : ∀ᵐ w ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal w) volume s t :=
    S.drift_integrable.mono fun _ h s t => (h i s t).const_mul _
  have hEq (T : Time) : (fun w => U T w - U 0 w -
      ∫ r in Ioc (0:ℝ) (T:ℝ), a r.toNNReal w) =ᵐ[P]
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i) U hUa hUc T := by
    let V := fun t w => S.X t w i
    have hVa : StronglyAdapted D.filtration V :=
      fun t => (continuous_apply i).comp_stronglyMeasurable (S.adapted t)
    have hVc := S.continuous.mono fun _ h => (continuous_apply i).comp h
    have hI := MatrixBougerol.MultiplicativeAdjointDynamics.continuousLocalIto_const_mul
      (D.brownian i) D.filtration (D.adapted i) (D.independent i) (N:ℝ)⁻¹ V hVa hVc
    filter_upwards [S.equation,hI] with w hE hIto
    have he := hE T i
    have hIn : continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
        U hUa hUc T w = (N:ℝ)⁻¹ * unscaledParticleLocalIto D S.X S.adapted S.continuous i T w := by
      simpa only [U, finiteSmoothedMassSourceRow, div_eq_inv_mul, V, unscaledParticleLocalIto] using hIto T
    rw [hIn]
    dsimp [U, a, finiteSmoothedMassSourceRow]
    rw [integral_const_mul]
    simp only [div_eq_inv_mul]
    linear_combination (N:ℝ)⁻¹ * he
  let f := finiteSmoothedMassProfile ε
  have hf := contDiff_finiteSmoothedMassProfile hε
  obtain ⟨J,_,_,⟨G,hG,hJG⟩,hFormula⟩ :=
    scalar_ito_C2_continuous (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      U a U hUa hUc ha hUa hUc hEq f hf
  let K := finiteSmoothedMassSourceNoise S ε i
  let I := continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    K (finiteSmoothedMassSourceNoise_adapted S hε i) (finiteSmoothedMassSourceNoise_continuous S hε i)
  obtain ⟨_,_,G',hG',hIG'⟩ := continuousLocalIto_spec
    (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    K (finiteSmoothedMassSourceNoise_adapted S hε i) (finiteSmoothedMassSourceNoise_continuous S hε i)
  have hJG₁ : ∀ᵐ w ∂P, ∀ T (k : ℕ), (∀ s ≤ T, ‖K s w‖ ≤ (k:ℝ)) →
      ∀ t ≤ T, J t w = G k t w := hJG
  have hG₁ k : ∀ T, ∃ H : predictableL2Closure D.filtration P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t w => realAmplitudeClip k (K t w)) T ∧
      G k T =ᵐ[P] itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration
        (D.adapted i) (D.independent i) H := (hG k).2.2.2.2
  have hJI := continuous_local_ito_unique (D.brownian i).toIsPreBrownianReal D.filtration
    (D.adapted i) (D.independent i) K (finiteSmoothedMassSourceNoise_continuous S hε i)
    J I G G' (fun k => (hG k).2.2.1) (fun k => (hG' k).2.2.1) hG₁
    (fun k => (hG' k).2.2.2.2) hJG₁ hIG'
  filter_upwards [hFormula,hJI] with w hF hJ T
  simpa only [hJ T] using hF T

set_option maxHeartbeats 1200000 in
/-- The finite smoothed mass satisfies the exact SDE for every closed
initial row on the supplied Brownian basis, on one event at all times. -/
theorem ClosedParticleSolution.ae_finiteSmoothedMass_equation
    (S : ClosedParticleSolution D η x) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ w ∂P, ∀ T : Time,
      finiteSmoothedMass ε (finiteSmoothedMassSourceRow S T w) =
        finiteSmoothedMass ε (finiteSmoothedMassSourceRow S 0 w) +
          finiteSmoothedMassSourceMartingale S hε T w +
          ∫ r in Ioc (0:ℝ) (T:ℝ), finiteSmoothedMassDrift η ε N
            (finiteSmoothedMassTail ε (finiteSmoothedMassSourceRow S r.toNNReal w)) := by
  have hf := contDiff_finiteSmoothedMassProfile hε
  have hF (i : Fin N) := scalar_canonical_smoothed_ito S hε i
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  filter_upwards [ae_all_iff.mpr hF, ae_sourceRow_nonnegative S, S.continuous,
    S.drift_integrable, S.strict, S.initial] with w hEq hNon hCont hInt hStrict hZero T
  let U (t : Time) := finiteSmoothedMassSourceRow S t w
  have hUc (i : Fin N) : Continuous (fun t => U t i) :=
    ((continuous_apply i).comp hCont).div_const _
  let a (r : ℝ) (i : Fin N) := (N:ℝ)⁻¹ * unscaledInteractingDrift η (S.X r.toNNReal w) i
  let q (r : ℝ) (i : Fin N) :=
    deriv (finiteSmoothedMassProfile ε) (U r.toNNReal i) * a r i
  let v (r : ℝ) (i : Fin N) :=
    iteratedDeriv 2 (finiteSmoothedMassProfile ε) (U r.toNNReal i) * (U r.toNNReal i)^2
  have hqi (i : Fin N) : IntegrableOn (fun r => q r i) (Ioc 0 (T:ℝ)) := by
    have hC : Continuous (fun r : ℝ => deriv (finiteSmoothedMassProfile ε) (U r.toNNReal i)) :=
      ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv_one).comp
        ((hUc i).comp continuous_real_toNNReal)
    exact (((hInt i 0 T).const_mul ((N:ℝ)⁻¹)).continuousOn_mul hC.continuousOn).1
  have hvi (i : Fin N) : IntegrableOn (fun r => v r i) (Ioc 0 (T:ℝ)) := by
    have hC : Continuous (fun r : ℝ => v r i) :=
      ((hf.continuous_iteratedDeriv 2 le_rfl).comp
        ((hUc i).comp continuous_real_toNNReal)).mul (((hUc i).comp continuous_real_toNNReal).pow 2)
    exact hC.integrableOn_Ioc
  have hrow (t : Time) : Antitone (S.X t w) ∧ ∀ i, 0 ≤ S.X t w i := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [hZero]
      exact x.property
    · exact ⟨(hStrict t ht).1.antitone, fun i => ((hStrict t ht).2 i).le⟩
  let b (t : Time) : WFin N :=
    ⟨U t, fun i j hij => div_le_div_of_nonneg_right ((hrow t).1 hij) hNR.le,
      fun i => hNon t i⟩
  have hbd (t : Time) (i : Fin N) : finiteDrift η i (b t) =
      (N:ℝ)⁻¹ * unscaledInteractingDrift η (S.X t w) i := by
    let z : WFin N := ⟨S.X t w,hrow t⟩
    have he : b t = scaleFiniteRow z := rfl
    rw [he, finiteDrift_scaleFiniteRow, div_eq_inv_mul]
  have hrate (r : ℝ) (hr : r ∈ Ioc (0:ℝ) (T:ℝ)) :
      (∑ i, (q r i + (1/2:ℝ) * v r i)) =
      finiteSmoothedMassDrift η ε N (finiteSmoothedMassTail ε (U r.toNNReal)) := by
    have ht : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr.1
    have hinj : Function.Injective (b r.toNNReal).val := by
      apply StrictAnti.injective
      intro i j hij
      exact div_lt_div_of_pos_right ((hStrict _ ht).1 hij) hNR
    rw [← sum_finiteSmoothedMass_ito_drift η hε hN (b r.toNNReal) hinj]
    apply sum_congr rfl
    intro i _
    have hjet := finiteSmoothedMassProfile_jets hε (hNon r.toNNReal i)
    dsimp [q,v,a]
    rw [hjet.2.1,hjet.2.2, hbd]
    change _ = ε / (ε + U r.toNNReal i) *
      ((N:ℝ)⁻¹ * unscaledInteractingDrift η (S.X r.toNNReal w) i) -
        ε * (U r.toNNReal i)^2 / (2 * (ε + U r.toNNReal i)^2)
    dsimp only [U]
    field_simp [(add_pos_of_pos_of_nonneg hε (hNon r.toNNReal i)).ne']
    ring
  have hsum := sum_congr (s₁ := (univ : Finset (Fin N))) rfl (fun i _ => hEq i T)
  change (∑ i, (finiteSmoothedMassProfile ε (U T i) - finiteSmoothedMassProfile ε (U 0 i))) =
    (∑ i, (continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      (finiteSmoothedMassSourceNoise S ε i) (finiteSmoothedMassSourceNoise_adapted S hε i)
        (finiteSmoothedMassSourceNoise_continuous S hε i) T w +
      (∫ r in Ioc (0:ℝ) (T:ℝ), q r i) + (1/2:ℝ) * ∫ r in Ioc (0:ℝ) (T:ℝ), v r i)) at hsum
  have hvalue (t : Time) : (∑ i, finiteSmoothedMassProfile ε (U t i)) = finiteSmoothedMass ε (U t) :=
    sum_congr rfl fun i _ => (finiteSmoothedMassProfile_jets hε (hNon t i)).1
  rw [sum_sub_distrib,hvalue T,hvalue 0,sum_add_distrib,sum_add_distrib,← mul_sum] at hsum
  rw [← integral_finsetSum _ (fun i _ => hqi i), ← integral_finsetSum _ (fun i _ => hvi i),
    ← integral_const_mul] at hsum
  have hQ : IntegrableOn (fun r => ∑ i, q r i) (Ioc 0 (T:ℝ)) := integrable_finsetSum _ fun i _ => hqi i
  have hV : IntegrableOn (fun r => (1/2:ℝ) * ∑ i, v r i) (Ioc 0 (T:ℝ)) :=
    (integrable_finsetSum _ fun i _ => hvi i).const_mul _
  rw [add_assoc, ← integral_add hQ hV] at hsum
  have hR : (∫ r in Ioc (0:ℝ) (T:ℝ), (∑ i, q r i) + (1/2:ℝ) * ∑ i, v r i) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), finiteSmoothedMassDrift η ε N
        (finiteSmoothedMassTail ε (U r.toNNReal)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    change (∑ i, q r i) + (1/2:ℝ) * (∑ i, v r i) = _
    rw [mul_sum, ← sum_add_distrib]
    exact hrate r hr
  rw [hR] at hsum
  change _ = _ + finiteSmoothedMassSourceMartingale S hε T w + _
  dsimp only [finiteSmoothedMassSourceMartingale] at *
  linarith only [hsum]

end Source

end ISDE.Finite
