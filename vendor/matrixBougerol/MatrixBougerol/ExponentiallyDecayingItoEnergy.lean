module

public import MatrixBougerol.ContinuousPredictableL2
public import MatrixBougerol.CanonicalItoTimeShift
public import MatrixBougerol.DeterministicExponentialIto
public import LaguerreEvolution.Internal.ItoCutoffEnergy
public import LaguerreEvolution.Internal.BoundedProcessExpectation

/-! Actual canonical Ito tail second moments for deterministic exponential
integrand envelopes. All martingale and integrability facts are produced
from the genuine filtered Brownian model and the coefficient envelope. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2 MatrixBougerol.CanonicalItoTimeShift
open MatrixBougerol.DeterministicExponentialIto

namespace MatrixBougerol.ExponentiallyDecayingItoEnergy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem norm_le_of_exp_envelope (K : ℝ≥0 → Ω → ℝ) (C : ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    (hK : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)*Real.exp (-a*(t : ℝ))) :
    ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ) := by
  filter_upwards [hK] with ω h t
  exact (h t).trans (by
    have he : Real.exp (-a*(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he C.coe_nonneg)

theorem square_le_of_exp_envelope (x C a t : ℝ) (_hC : 0 ≤ C)
    (h : ‖x‖ ≤ C*Real.exp (-a*t)) : x^2 ≤ C^2*Real.exp (-2*a*t) := by
  have hh := pow_le_pow_left₀ (norm_nonneg x) h 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at hh
  have he : Real.exp (-a*t)^2=Real.exp (-2*a*t) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  simpa only [he] using hh

theorem bounded_canonical_energy_time (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc T ω^2 ∂P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, K r.toNNReal ω^2 ∂P := by
  have hKp := horizonIntegrand_memLp_two ℱ K hKa hKc C T hKb
  let G := continuousPredictableL2Input ℱ K hKa hKc T hKp
  calc
    _ = ∫ ω, itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind G ω^2 ∂P :=
      integral_congr_ae ((continuousLocalIto_terminal_of_memLp hB ℱ hBa hind K hKa hKc T hKp).mono
        fun _ h => congrArg (fun x : ℝ => x^2) h)
    _ = _ := ito_terminal_cutoff_energy_time hB.toIsPreBrownianReal ℱ hBa hind K T G
      (continuousPredictableL2Input_coeFn ℱ K hKa hKc T hKp)

theorem bounded_canonical_energy_le_profile (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (g : ℝ≥0 → ℝ) (hg : Continuous g) (hprofile : ∀ t, (∫ ω, K t ω^2 ∂P) ≤ g t)
    (T : ℝ≥0) :
    (∫ ω, continuousLocalIto hB ℱ hBa hind K hKa hKc T ω^2 ∂P) ≤
      ∫ r in Ioc (0 : ℝ) (T : ℝ), g r.toNNReal := by
  have hsqb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω^2‖ ≤ ((C^2 : ℝ≥0) : ℝ) := by
    filter_upwards [hKb] with ω hb t
    simpa only [norm_pow,NNReal.coe_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
  have hm := bounded_process_expectation_continuous (fun t ω => K t ω^2)
    (fun t => (((hKa t).mono (ℱ.le t)).aestronglyMeasurable).pow 2)
    (hKc.mono fun _ hc => hc.pow 2) (C^2) hsqb
  rw [bounded_canonical_energy_time hB ℱ hBa hind K hKa hKc C hKb T]
  apply integral_mono
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hm.comp continuous_real_toNNReal).intervalIntegrable 0 T))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hg.comp continuous_real_toNNReal).intervalIntegrable 0 T))
  exact fun r => hprofile r.toNNReal

theorem integral_exp_tail_le (C : ℝ≥0) (a : ℝ) (ha : 0 < a) (s T : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), (C : ℝ)^2*Real.exp (-2*a*((s+r.toNNReal : ℝ≥0) : ℝ))) ≤
      ((C : ℝ)^2/(2*a))*Real.exp (-2*a*(s : ℝ)) := by
  have hfactor : (fun r : ℝ => (C : ℝ)^2*Real.exp (-2*a*((s+r.toNNReal : ℝ≥0) : ℝ))) =
      fun r => ((C : ℝ)^2*Real.exp (-2*a*(s : ℝ)))*Real.exp ((-2*a)*(r.toNNReal : ℝ)) := by
    funext r
    rw [NNReal.coe_add,show -2*a*((s : ℝ)+(r.toNNReal : ℝ)) =
      -2*a*(s : ℝ)+(-2*a)*(r.toNNReal : ℝ) from by ring,Real.exp_add]
    ring
  rw [hfactor,integral_const_mul]
  have hi : (∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp ((-2*a)*(r.toNNReal : ℝ))) ≤ 1/(2*a) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*a)).mpr
    have he := integral_exp_drift (-2*a) T
    rw [integral_const_mul] at he
    nlinarith only [he,Real.exp_pos ((-2*a)*(T : ℝ))]
  calc
    _ ≤ ((C : ℝ)^2*Real.exp (-2*a*(s : ℝ)))*(1/(2*a)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

theorem canonical_tail_energy_le (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hK : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)*Real.exp (-a*(t : ℝ))) (s T : ℝ≥0) :
    (∫ ω, (continuousLocalIto hB ℱ hBa hind K hKa hKc (s+T) ω-
      continuousLocalIto hB ℱ hBa hind K hKa hKc s ω)^2 ∂P) ≤
      ((C : ℝ)^2/(2*a))*Real.exp (-2*a*(s : ℝ)) := by
  let J := shiftedIntegrand K s
  have hJa := shiftedIntegrand_adapted ℱ K hKa s
  have hJc := shiftedIntegrand_continuous K hKc s
  have hKb := norm_le_of_exp_envelope K C a ha.le hK
  have hJb : ∀ᵐ ω ∂P, ∀ t, ‖J t ω‖ ≤ (C : ℝ) := hKb.mono fun _ h t => h (s+t)
  have hJ2 t : MemLp (J t) 2 P := boundedAdapted_memLp_two (shiftedFiltration ℱ s) J hJa C hJb t
  have hp t : (∫ ω, J t ω^2 ∂P) ≤ (C : ℝ)^2*Real.exp (-2*a*((s+t : ℝ≥0) : ℝ)) := by
    have he : ∀ᵐ ω ∂P, J t ω^2 ≤ (C : ℝ)^2*Real.exp (-2*a*((s+t : ℝ≥0) : ℝ)) :=
      hK.mono fun _ h => square_le_of_exp_envelope _ _ _ _ C.coe_nonneg (h (s+t))
    simpa using integral_mono_ae (hJ2 t).integrable_sq (integrable_const _) he
  have henergy := bounded_canonical_energy_le_profile (shiftedBrownian_isBrownian hB s)
    (shiftedFiltration ℱ s) (shiftedBrownian_adapted ℱ B hBa s)
    (shiftedBrownian_increment_indep ℱ B hind s) J hJa hJc C hJb
    (fun t => (C : ℝ)^2*Real.exp (-2*a*((s+t : ℝ≥0) : ℝ))) (by fun_prop) hp T
  have heq := continuousLocalIto_timeShift hB ℱ hBa hind K hKa hKc s
  have he : (∫ ω, (continuousLocalIto hB ℱ hBa hind K hKa hKc (s+T) ω-
      continuousLocalIto hB ℱ hBa hind K hKa hKc s ω)^2 ∂P) =
      ∫ ω, continuousLocalIto (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
        (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hind s) J hJa hJc T ω^2 ∂P :=
    integral_congr_ae (heq.mono fun _ h => congrArg (fun x : ℝ => x^2) (h T))
  exact he.le.trans (henergy.trans (integral_exp_tail_le C a ha s T))

end MatrixBougerol.ExponentiallyDecayingItoEnergy
