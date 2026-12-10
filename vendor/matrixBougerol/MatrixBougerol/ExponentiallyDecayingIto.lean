module

public import MatrixBougerol.ExponentiallyDecayingItoEnergy
public import MatrixBougerol.MartingaleTailConvergence

/-! Continuous-time almost-sure limits of genuine canonical Ito integrals
under deterministic or samplewise finite exponential envelopes. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2 MatrixBougerol.ExponentiallyDecayingItoEnergy
open MatrixBougerol.MartingaleTailConvergence MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.DeterministicExponentialIto

namespace MatrixBougerol.ExponentiallyDecayingIto

noncomputable def tailGrid (a : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (Real.log 4/(2*a))*(n : ℝ≥0)

theorem tailGrid_exp (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Real.exp (-2*a*(tailGrid a n : ℝ))=(1/4 : ℝ)^n := by
  have hnonneg : 0 ≤ Real.log 4/(2*a) := div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  have hcancel : -2*a*(Real.log 4/(2*a)) = -Real.log 4 := by
    field_simp
  rw [tailGrid,NNReal.coe_mul,Real.coe_toNNReal _ hnonneg,NNReal.coe_natCast,
    ← mul_assoc,hcancel,mul_comm (-Real.log 4) (n : ℝ),Real.exp_nat_mul,
    Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ)<4)]
  norm_num

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

theorem deterministic_envelope_converges (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hK : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)*Real.exp (-a*(t : ℝ))) :
    ∃ L : Ω → ℝ, Measurable L ∧ ∀ᵐ ω ∂P,
      Tendsto (fun t => continuousLocalIto hB ℱ hBa hind K hKa hKc t ω) atTop (nhds (L ω)) := by
  have hKb := norm_le_of_exp_envelope K C a ha.le hK
  have hKp T := horizonIntegrand_memLp_two ℱ K hKa hKc C T hKb
  have hM := continuousLocalIto_martingale_of_memLp hB ℱ hBa hind K hKa hKc hKp
  have hMc := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  have hM2 T := continuousLocalIto_memLp_of_memLp hB ℱ hBa hind K hKa hKc T (hKp T)
  apply continuous_martingale_converges_of_geometric_tail_energy ℱ _ hM hMc hM2 (tailGrid a)
    ((C : ℝ)^2/(2*a)) (by positivity)
  intro n t
  have h := canonical_tail_energy_le hB ℱ hBa hind K hKa hKc C a ha hK (tailGrid a n) t
  simpa only [tailGrid_exp a ha n] using h

/-- Actual continuous adapted exponential-amplitude clip. -/
noncomputable def envelopeClip {Ω : Type*} (a : ℝ) (K : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  expScale (-a) (fun t ω => realAmplitudeClip n (expScale a K t ω))

theorem envelopeClip_adapted (ℱ : Filtration ℝ≥0 mΩ) (a : ℝ) (K : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (n : ℕ) : StronglyAdapted ℱ (envelopeClip a K n) :=
  expScale_adapted ℱ (-a) _ (fun t => (realAmplitudeClip_continuous n).comp_stronglyMeasurable
    (expScale_adapted ℱ a K hKa t))

omit [IsProbabilityMeasure P] in
theorem envelopeClip_continuous (a : ℝ) (K : ℝ≥0 → Ω → ℝ)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (n : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t => envelopeClip a K n t ω) :=
  expScale_continuous (-a) _ ((expScale_continuous a K hKc).mono fun _ hc => (realAmplitudeClip_continuous n).comp hc)

theorem envelopeClip_bound (a : ℝ) (K : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    ‖envelopeClip a K n t ω‖ ≤ (n : ℝ)*Real.exp (-a*(t : ℝ)) := by
  change ‖Real.exp (-a*(t : ℝ))*realAmplitudeClip n (expScale a K t ω)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (realAmplitudeClip_bound n _) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

theorem envelopeClip_eq (a : ℝ) (K : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hK : ∀ t, ‖K t ω‖ ≤ (n : ℝ)*Real.exp (-a*(t : ℝ))) :
    ∀ t, envelopeClip a K n t ω=K t ω := by
  intro t
  have hb : ‖expScale a K t ω‖ ≤ (n : ℝ) := by
    change ‖Real.exp (a*(t : ℝ))*K t ω‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (a*(t : ℝ))*((n : ℝ)*Real.exp (-a*(t : ℝ))) :=
        mul_le_mul_of_nonneg_left (hK t) (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm,← Real.exp_add]; simp
  change Real.exp (-a*(t : ℝ))*realAmplitudeClip n (expScale a K t ω)=_
  rw [realAmplitudeClip_eq_of_bound n _ hb]
  dsimp only [expScale]
  rw [← mul_assoc,← Real.exp_add]
  simp

/-- A samplewise finite global exponential coefficient envelope suffices.
The envelope constant need not be measurable or have any finite moment. -/
theorem samplewise_envelope_converges (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (a : ℝ) (ha : 0 < a)
    (hK : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖K t ω‖ ≤ C*Real.exp (-a*(t : ℝ))) :
    ∃ L : Ω → ℝ, Measurable L ∧ ∀ᵐ ω ∂P,
      Tendsto (fun t => continuousLocalIto hB ℱ hBa hind K hKa hKc t ω) atTop (nhds (L ω)) := by
  classical
  let J := envelopeClip a K
  have hJa n := envelopeClip_adapted ℱ a K hKa n
  have hJc n := envelopeClip_continuous a K hKc n
  have hJb n : ∀ᵐ ω ∂P, ∀ t, ‖J n t ω‖ ≤ ((n : ℝ≥0) : ℝ)*Real.exp (-a*(t : ℝ)) :=
    Eventually.of_forall fun ω t => envelopeClip_bound a K n t ω
  choose L hLm hLc using fun n => deterministic_envelope_converges hB ℱ hBa hind (J n) (hJa n) (hJc n) n a ha (hJb n)
  have hl n := continuousLocalIto_prefix_locality hB ℱ hBa hind K (J n) hKa (hJa n) hKc (hJc n)
  let I := continuousLocalIto hB ℱ hBa hind K hKa hKc
  let V := fun ω => limsup (fun n : ℕ => I (n : ℝ≥0) ω) atTop
  have hVm : Measurable V := Measurable.limsup fun n =>
    (((continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1 (n : ℝ≥0)).mono (ℱ.le _)).measurable
  refine ⟨V,hVm,?_⟩
  filter_upwards [hK,ae_all_iff.mpr hLc,ae_all_iff.mpr hl] with ω hb hlim hloc
  obtain ⟨C,_hC,hC⟩ := hb
  let n : ℕ := ⌈C⌉₊
  have hbound t : ‖K t ω‖ ≤ (n : ℝ)*Real.exp (-a*(t : ℝ)) :=
    (hC t).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Real.exp_nonneg _))
  have he := envelopeClip_eq a K n ω hbound
  have hIeq t : I t ω=continuousLocalIto hB ℱ hBa hind (J n) (hJa n) (hJc n) t ω :=
    hloc n t (fun u _ => (he u).symm) t le_rfl
  have hc : Tendsto (fun t => I t ω) atTop (nhds (L n ω)) :=
    (hlim n).congr' (Eventually.of_forall fun t => (hIeq t).symm)
  have hv : V ω=L n ω := (hc.comp tendsto_natCast_atTop_atTop).limsup_eq
  simpa only [hv] using hc

end MatrixBougerol.ExponentiallyDecayingIto
