module

public import LaguerrePolyaEvolutions.ContinuousMartingaleL2Maximal

/-! The stopped Volterra inequality for the signed size process from its
continuous L² maximal estimate and the drift and bracket energies. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

noncomputable def signedSizeDriftIntegralPath (a b : ℝ) (p : Path E) : Path ℝ := by
  have hd : Continuous (fun t => signedSizeDrift a b (p t)) :=
    (continuous_const.add (continuous_const.mul (continuous_signedGamma.comp p.continuous))).add
      (continuous_const.mul (continuous_signedSize.comp p.continuous))
  refine ⟨fun t => timeIntegral (fun r => signedSizeDrift a b (p r)) t, ?_⟩
  exact (intervalIntegral.differentiable_integral_of_continuous
    (hd.comp continuous_real_toNNReal)).continuous.comp NNReal.continuous_coe

noncomputable def signedSizeResidualPath (a b : ℝ) (p : Path E) : Path ℝ :=
  ⟨fun t => signedSize (p t)-signedSize (p 0)-signedSizeDriftIntegralPath a b p t,
    ((continuous_signedSize.comp p.continuous).sub continuous_const).sub
      (signedSizeDriftIntegralPath a b p).continuous⟩

noncomputable def signedSizeExit {Ω : Type} (X : Ω → Path E) (n : ℕ) (ω : Ω) : Time :=
  GLNSpde.amplitudeExit (signedSizePath (X ω)) n

private theorem prefixNorm_nonneg (p : Path ℝ) (T : Time) : 0 ≤ GLNSpde.prefixNorm T p := by
  unfold GLNSpde.prefixNorm
  exact norm_nonneg _

private theorem prefixNorm_three_term_square (p q r : Path ℝ) (c : ℝ) (T : Time)
    (he : ∀ t, p t = c+q t+r t) :
    (GLNSpde.prefixNorm T p)^2 ≤ 3*(c^2+(GLNSpde.prefixNorm T q)^2+(GLNSpde.prefixNorm T r)^2) := by
  let : CompactSpace (Icc (0 : Time) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let window : C(Icc (0 : Time) T, Time) := ⟨Subtype.val, continuous_subtype_val⟩
  have hq (t : Icc (0 : Time) T) : ‖q t.1‖ ≤ GLNSpde.prefixNorm T q :=
    (q.comp window).norm_coe_le_norm t
  have hr (t : Icc (0 : Time) T) : ‖r t.1‖ ≤ GLNSpde.prefixNorm T r :=
    (r.comp window).norm_coe_le_norm t
  have hq0 := prefixNorm_nonneg q T
  have hr0 := prefixNorm_nonneg r T
  have hp : GLNSpde.prefixNorm T p ≤ |c|+GLNSpde.prefixNorm T q+GLNSpde.prefixNorm T r := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖p t.1‖ ≤ _
    rw [he]
    have h₁ := norm_add_le (c+q t.1) (r t.1)
    have h₂ := norm_add_le c (q t.1)
    have hqt := hq t
    have hrt := hr t
    simp only [Real.norm_eq_abs] at h₁ h₂ hqt hrt ⊢
    linarith
  have hs := (sq_le_sq₀ (prefixNorm_nonneg p T) (by positivity)).mpr hp
  nlinarith [sq_nonneg (|c|-GLNSpde.prefixNorm T q),
    sq_nonneg (|c|-GLNSpde.prefixNorm T r),
    sq_nonneg (GLNSpde.prefixNorm T q-GLNSpde.prefixNorm T r), sq_abs c]

private theorem signedSize_stopped_square_le (a b : ℝ) (p : Path E) (σ T : Time) :
    (GLNSpde.prefixNorm T (stoppedRealPath (shiftedSignedSizePath p) σ))^2 ≤
      3*((1+signedSize (p 0))^2+
        (GLNSpde.prefixNorm T (stoppedRealPath (signedSizeResidualPath a b p) σ))^2+
        (GLNSpde.prefixNorm T (stoppedRealPath (signedSizeDriftIntegralPath a b p) σ))^2) := by
  apply prefixNorm_three_term_square
  intro t
  change 1+signedSize (p (min t σ)) = (1+signedSize (p 0))+
    (signedSize (p (min t σ))-signedSize (p 0)-signedSizeDriftIntegralPath a b p (min t σ))+
      signedSizeDriftIntegralPath a b p (min t σ)
  ring

/-- Stopped data used to prove the Volterra inequality. The quadratic energy
comes from the stopped bracket expectation and its deterministic variance
bound after Fubini. The drift energy uses Cauchy–Schwarz and Fubini. -/
structure SignedStoppedEnergyData {Ω : Type} [m : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Filtration Time m) (a b : ℝ)
    (X : Ω → Path E) (A : Set Ω) (n : ℕ) (T : Time) : Prop where
  characteristics : SignedSizeCharacteristics P F a b X
  cutoff_at_zero : MeasurableSet[F 0] A
  initial_integrable : Integrable (fun ω => (1+signedSize (X ω 0))^2) ((P : Measure Ω).restrict A)
  stopped_integrable : ∀ t : Time, Integrable (signedSizeStoppedSupSquare X n t) ((P : Measure Ω).restrict A)
  moment_continuous : Continuous (fun t : ℝ => signedSizeStoppedSecondMoment (P : Measure Ω) A X n t.toNNReal)
  residual_stopped_martingale : Martingale
    (fun t ω => stoppedRealPath (signedSizeResidualPath a b (X ω)) (signedSizeExit X n ω) t) F (P : Measure Ω)
  residual_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω t, t ≤ T →
    ‖stoppedRealPath (signedSizeResidualPath a b (X ω)) (signedSizeExit X n ω) t‖ ≤ C
  drift_integrable : ∀ t : Time, t ≤ T → Integrable (fun ω =>
    (GLNSpde.prefixNorm t (stoppedRealPath (signedSizeDriftIntegralPath a b (X ω))
      (signedSizeExit X n ω)))^2) ((P : Measure Ω).restrict A)
  quadratic_energy : ∀ t : Time, t ≤ T →
    (∫ ω in A, (signedSizeResidualPath a b (X ω) (min t (signedSizeExit X n ω)))^2 ∂(P : Measure Ω)) ≤
      16*timeIntegral (signedSizeStoppedSecondMoment (P : Measure Ω) A X n) t
  drift_energy : ∀ t : Time, t ≤ T →
    (∫ ω in A, (GLNSpde.prefixNorm t (stoppedRealPath (signedSizeDriftIntegralPath a b (X ω))
      (signedSizeExit X n ω)))^2 ∂(P : Measure Ω)) ≤
      (T : ℝ)*(signedSizeGrowthConstant a b)^2*
        timeIntegral (signedSizeStoppedSecondMoment (P : Measure Ω) A X n) t

/-- Checked Doob-plus-decomposition derivation of the stopped Volterra inequality.
The input names the remaining expectation and continuity obligations explicitly. -/
theorem SignedStoppedEnergyData.toMomentControl {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    {A : Set Ω} {n : ℕ} {T : Time} (h : SignedStoppedEnergyData P F a b X A n T) :
    SignedStoppedSecondMomentControl P F a b X A n T := by
  refine ⟨h.characteristics, h.cutoff_at_zero, h.initial_integrable, h.stopped_integrable,
    h.moment_continuous, ?_⟩
  intro t ht
  let N : Ω → Path ℝ := fun ω => stoppedRealPath (signedSizeResidualPath a b (X ω)) (signedSizeExit X n ω)
  let D : Ω → Path ℝ := fun ω => stoppedRealPath (signedSizeDriftIntegralPath a b (X ω)) (signedSizeExit X n ω)
  obtain ⟨C,hC,hbound⟩ := h.residual_bound
  have hN : Integrable (fun ω => (GLNSpde.prefixNorm t (N ω))^2) ((P : Measure Ω).restrict A) :=
    bounded_continuous_martingale_sup_square_integrable ((P : Measure Ω).restrict A) F N
      (martingale_restrict_initial_event h.residual_stopped_martingale h.cutoff_at_zero) t C hC
      (fun ω s hs => hbound ω s (hs.trans ht))
  have hDoob := bounded_continuous_martingale_L2_maximal_initial_event (P : Measure Ω) F N
    h.residual_stopped_martingale h.cutoff_at_zero t C hC (fun ω s hs => hbound ω s (hs.trans ht))
  have hM := integral_mono (h.stopped_integrable t)
    (((h.initial_integrable.add hN).add (h.drift_integrable t ht)).const_mul 3)
    (fun ω => signedSize_stopped_square_le a b (X ω) (signedSizeExit X n ω) t)
  simp only [Pi.add_apply] at hM
  rw [integral_const_mul] at hM
  have hsum1 := integral_add (h.initial_integrable.add hN) (h.drift_integrable t ht)
  have hsum2 := integral_add h.initial_integrable hN
  simp only [Pi.add_apply] at hsum1 hsum2
  rw [hsum1, hsum2] at hM
  have hQ := h.quadratic_energy t ht
  have hD := h.drift_energy t ht
  change signedSizeStoppedSecondMoment (P : Measure Ω) A X n t ≤ _ at hM
  change (∫ ω in A, (GLNSpde.prefixNorm t (N ω))^2 ∂(P : Measure Ω)) ≤ _ at hDoob
  change (∫ ω in A, (N ω t)^2 ∂(P : Measure Ω)) ≤ _ at hQ
  change (∫ ω in A, (GLNSpde.prefixNorm t (D ω))^2 ∂(P : Measure Ω)) ≤ _ at hD
  dsimp [signedSizeVolterraConstant, signedSizeInitialSecondMoment]
  linarith

/-- The exact initial-event square/compensator expectation identity supplied by
a true stopped bracket martingale. The event remains in the original `F₀`. -/
theorem initial_event_square_eq_compensator {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration Time m}
    (N V : Time → Ω → ℝ) (hM : Martingale (fun t ω => (N t ω)^2-V t ω) F μ)
    (hzero : ∀ ω, (N 0 ω)^2-V 0 ω = 0)
    {A : Set Ω} (hA : MeasurableSet[F 0] A) (t : Time)
    (hN : Integrable (fun ω => (N t ω)^2) (μ.restrict A))
    (hV : Integrable (V t) (μ.restrict A)) :
    (∫ ω in A, (N t ω)^2 ∂μ) = ∫ ω in A, V t ω ∂μ := by
  have hh := hM.setIntegral_eq (show (0 : Time) ≤ t from bot_le) hA
  have hz : (∫ ω in A, ((N 0 ω)^2-V 0 ω) ∂μ) = 0 := by
    simp only [hzero, integral_zero]
  rw [hz, integral_sub hN hV] at hh
  linarith

/-- End-to-end exponent-two estimate from the stopped energy data. -/
theorem signed_second_moment_bound_of_stopped_energy {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    {A : Set Ω} {T : Time} (h : ∀ n : ℕ, SignedStoppedEnergyData P F a b X A n T) :
    (∫⁻ ω in A, ENNReal.ofReal ((GLNSpde.prefixNorm T (shiftedSignedSizePath (X ω)))^2)
      ∂(P : Measure Ω)) ≤
      ENNReal.ofReal ((3*Real.exp (signedSizeVolterraConstant a b T*(T : ℝ))) *
        signedSizeInitialSecondMoment (P : Measure Ω) A X) :=
  signed_second_moment_lintegral_bound (fun n => (h n).toMomentControl)

end LaguerrePolyaEvolutions
