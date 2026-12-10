module

public import GLNSpde.Stochastic.CanonicalIto
import MatrixBougerol.ExponentiallyDecayingItoEnergy
import MatrixBougerol.ContinuousLocalItoLocality

/-! Convergence to zero of actual local Itô integrals when their amplitudes
are dominated by a shrinking multiple of a continuous random envelope. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.ContinuousPredictableL2 MatrixBougerol.ExponentiallyDecayingItoEnergy

namespace GLNSpde

open Draft

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Process Ω ℝ}

private theorem bounded_canonicalIto_tendstoInMeasure_zero
    (hB : IsBrownianReal B P) (F : Filtration Time mΩ) (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) (borel ℝ)) (F s) P)
    (K : ℕ → Process Ω ℝ) (hKa : ∀ n, StronglyAdapted F (K n))
    (hKc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => K n t ω))
    (c : ℕ → ℝ≥0) (hc : Tendsto c atTop (𝓝 0))
    (hb : ∀ n, ∀ᵐ ω ∂P, ∀ t, ‖K n t ω‖ ≤ (c n : ℝ)) (T : Time) :
    TendstoInMeasure P (fun n => continuousLocalIto hB F hBa hind (K n) (hKa n) (hKc n) T)
      atTop (fun _ => 0) := by
  let J (n : ℕ) := continuousLocalIto hB F hBa hind (K n) (hKa n) (hKc n) T
  have hs (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, K n t ω ^ 2 ≤ (c n : ℝ) ^ 2 := by
    filter_upwards [hb n] with ω hω t
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hω t) 2
  have hL (n : ℕ) : Integrable (fun ω => J n ω ^ 2) P :=
    (continuousLocalIto_memLp_of_memLp hB F hBa hind (K n) (hKa n) (hKc n) T
      (horizonIntegrand_memLp_two F (K n) (hKa n) (hKc n) (c n) T (hb n))).integrable_sq
  have hE (n : ℕ) : (∫ ω, J n ω ^ 2 ∂P) ≤ (c n : ℝ) ^ 2 * (T : ℝ) := by
    have hprofile (t : Time) : (∫ ω, K n t ω ^ 2 ∂P) ≤ (c n : ℝ) ^ 2 := by
      have hi : Integrable (fun ω => K n t ω ^ 2) P := by
        apply (integrable_const ((c n : ℝ) ^ 2)).mono'
          (((hKa n t).mono (F.le t)).aestronglyMeasurable.pow 2)
        filter_upwards [hs n] with ω hω
        change ‖K n t ω ^ 2‖ ≤ (c n : ℝ) ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (K n t ω))]
        exact hω t
      simpa using integral_mono_ae hi (integrable_const ((c n : ℝ) ^ 2)) ((hs n).mono fun _ h => h t)
    have he := bounded_canonical_energy_le_profile hB F hBa hind (K n) (hKa n) (hKc n)
      (c n) (hb n) (fun _ => (c n : ℝ) ^ 2) continuous_const hprofile T
    rw [← intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm] at he
    exact he
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hcoef : Tendsto (fun n => ((c n : ℝ) ^ 2 * (T : ℝ)) / ε ^ 2) atTop (𝓝 0) := by
    have h' : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp hc
    simpa using ((h'.pow 2).mul_const (T : ℝ)).div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcoef
    (fun _ => measureReal_nonneg) (fun n => ?_)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg (J n ω)) (hL n) (ε ^ 2)
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg ε)) (hm.trans (hE n))
  intro ω hw
  change ε ≤ dist (J n ω) 0 at hw
  rw [dist_zero_right] at hw
  change ε ^ 2 ≤ J n ω ^ 2
  simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ hε.le hw 2

private def clipAt (c : ℝ≥0) (x : ℝ) : ℝ := max (-(c : ℝ)) (min (c : ℝ) x)

private theorem clipAt_continuous (c : ℝ≥0) : Continuous (clipAt c) :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clipAt_bound (c : ℝ≥0) (x : ℝ) : ‖clipAt c x‖ ≤ (c : ℝ) := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [c.coe_nonneg]) (min_le_left _ _)⟩

private theorem clipAt_eq (c : ℝ≥0) (x : ℝ) (h : ‖x‖ ≤ (c : ℝ)) : clipAt c x = x := by
  have hh := abs_le.mp (by simpa only [Real.norm_eq_abs] using h)
  simp only [clipAt, min_eq_right hh.2, max_eq_right hh.1]

/-- A shrinking random envelope suffices for in-measure convergence of the
same canonical integrals, without an expected moment of the envelope. -/
theorem canonicalIto_tendstoInMeasure_zero_of_envelope
    (hB : IsBrownianReal B P) (F : Filtration Time mΩ) (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) (borel ℝ)) (F s) P)
    (K : ℕ → Process Ω ℝ) (hKa : ∀ n, StronglyAdapted F (K n))
    (hKc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => K n t ω))
    (A : Process Ω ℝ) (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (c : ℕ → ℝ≥0) (hc : Tendsto c atTop (𝓝 0))
    (hK : ∀ n, ∀ᵐ ω ∂P, ∀ t, ‖K n t ω‖ ≤ (c n : ℝ) * ‖A t ω‖) (T : Time) :
    TendstoInMeasure P (fun n => continuousLocalIto hB F hBa hind (K n) (hKa n) (hKc n) T)
      atTop (fun _ => 0) := by
  let C (r n : ℕ) : ℝ≥0 := c n * (r : ℝ≥0)
  let H (r n : ℕ) : Process Ω ℝ := fun t ω => clipAt (C r n) (K n t ω)
  have hHa (r n : ℕ) : StronglyAdapted F (H r n) := fun t =>
    (clipAt_continuous _).comp_stronglyMeasurable (hKa n t)
  have hHc (r n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => H r n t ω) :=
    (hKc n).mono fun _ h => (clipAt_continuous _).comp h
  let J (n : ℕ) := continuousLocalIto hB F hBa hind (K n) (hKa n) (hKc n)
  let I (r n : ℕ) := continuousLocalIto hB F hBa hind (H r n) (hHa r n) (hHc r n)
  let E (r : ℕ) := {ω | ∀ n, J n T ω = I r n T ω}
  have hEm (r : ℕ) : MeasurableSet (E r) := by
    have hmeas (K : Process Ω ℝ) (ha : StronglyAdapted F K)
        (hc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
        Measurable (continuousLocalIto hB F hBa hind K ha hc T) :=
      (((continuousLocalIto_spec hB F hBa hind K ha hc).1 T).mono (F.le T)).measurable
    simpa only [E, Set.ofPred_forall] using
      MeasurableSet.iInter (fun n => measurableSet_eq_fun
        (hmeas _ (hKa n) (hKc n)) (hmeas _ (hHa r n) (hHc r n)))
  have hloc (r n : ℕ) := continuousLocalIto_prefix_locality hB F hBa hind
    (K n) (H r n) (hKa n) (hHa r n) (hKc n) (hHc r n)
  have hE : ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∈ E r := by
    filter_upwards [hAc, ae_all_iff.mpr hK, ae_all_iff.mpr fun r => ae_all_iff.mpr (hloc r)]
      with ω ha hb hl
    obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) T)).exists_bound_of_continuousOn
      ha.continuousOn
    refine eventually_atTop.mpr ⟨⌈D⌉₊, fun r hr n => ?_⟩
    apply hl r n T _ T le_rfl
    intro s hs
    refine (clipAt_eq _ _ ((hb n s).trans ?_)).symm
    apply mul_le_mul_of_nonneg_left _ (c n).coe_nonneg
    exact (hD s ⟨bot_le, hs⟩).trans ((Nat.le_ceil D).trans (Nat.cast_le.mpr hr))
  refine tendstoInMeasure_of_agreement_events (fun n => J n T) (fun _ => 0)
    (fun r n => I r n T) (fun _ _ => 0) E hEm hE (fun _ _ h => ⟨rfl, h⟩) ?_
  intro r
  exact bounded_canonicalIto_tendstoInMeasure_zero hB F hBa hind (H r) (hHa r) (hHc r) (C r)
    (by simpa [C] using hc.mul_const (r : ℝ≥0))
    (fun n => Eventually.of_forall fun ω t => clipAt_bound (C r n) (K n t ω)) T

end GLNSpde
