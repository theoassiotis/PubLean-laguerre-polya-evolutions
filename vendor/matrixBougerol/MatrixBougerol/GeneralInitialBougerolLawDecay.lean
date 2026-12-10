module

public import MatrixBougerol.GeneralInitialBougerolLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Decay of the initial conjugation and its consequence for terminal laws.
The probability bridge is conditional on genuine fixed-time law identities
and an actual forcing limit; it supplies no invariance premise. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology Matrix.Norms.L2Operator

namespace MatrixBougerol.GeneralInitialBougerolLawDecay

/-- A deterministic exponential norm envelope forces the actual path to zero. -/
theorem tendsto_zero_of_exp_envelope {E : Type*} [NormedAddCommGroup E]
    (f : ℝ≥0 → E) (a : ℝ) (ha : 0 < a) (C : ℝ)
    (hf : ∀ t, ‖f t‖ ≤ C * Real.exp (-a * (t : ℝ))) :
    Tendsto f atTop (nhds 0) := by
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have he : Tendsto (fun t : ℝ≥0 => Real.exp (-a * (t : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos ha) ht)
  exact squeeze_zero_norm hf (by simpa only [mul_zero] using tendsto_const_nhds.mul he)

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- There is no commutativity requirement on the initial matrix. -/
theorem initial_conjugation_tendsto_zero (M : ℝ≥0 → Matrix n n ℂ)
    (hM : Tendsto M atTop (nhds 0)) (X₀ : Matrix n n ℂ) :
    Tendsto (fun t => M t * X₀ * (M t)ᴴ) atTop (nhds 0) := by
  have hh := (JointSourceMatrices.continuous_adjoint.tendsto (0 : Matrix n n ℂ)).comp hM
  simpa only [Function.comp_def, Matrix.zero_mul, Matrix.conjTranspose_zero] using
    (hM.mul tendsto_const_nhds).mul hh

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A single envelope event gives simultaneous decay for every deterministic
initial matrix. The norm bound has no integrability requirement. -/
theorem ae_initial_conjugation_tendsto_zero
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (a : ℝ) (ha : 0 < a)
    (hM : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖M t ω‖ ≤ C * Real.exp (-a * (t : ℝ))) :
    ∀ᵐ ω ∂P, ∀ X₀ : Matrix n n ℂ,
      Tendsto (fun t => M t ω * X₀ * (M t ω)ᴴ) atTop (nhds 0) := by
  filter_upwards [hM] with ω h
  obtain ⟨C, _hC, hb⟩ := h
  exact fun X₀ => initial_conjugation_tendsto_zero (fun t => M t ω)
    (tendsto_zero_of_exp_envelope _ a ha C hb) X₀

/-- The limiting forcing variable is the same for all deterministic starts. -/
theorem ae_initial_plus_forcing_tendsto
    (M F : ℝ≥0 → Ω → Matrix n n ℂ) (Z : Ω → Matrix n n ℂ)
    (a : ℝ) (ha : 0 < a)
    (hM : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖M t ω‖ ≤ C * Real.exp (-a * (t : ℝ)))
    (hF : ∀ᵐ ω ∂P, Tendsto (fun t => F t ω) atTop (nhds (Z ω))) :
    ∀ᵐ ω ∂P, ∀ X₀ : Matrix n n ℂ,
      Tendsto (fun t => M t ω * X₀ * (M t ω)ᴴ + F t ω) atTop (nhds (Z ω)) := by
  filter_upwards [ae_initial_conjugation_tendsto_zero M a ha hM, hF] with ω hm hf X₀
  simpa only [zero_add] using (hm X₀).add hf

/-- Genuine fixed-time Bougerol laws transport the actual almost-sure
forcing limit to weak convergence, with continuous time tending to infinity. -/
theorem terminal_law_converges_of_decaying_initial [IsProbabilityMeasure P]
    (X M F : ℝ≥0 → Ω → Matrix n n ℂ) (Z : Ω → Matrix n n ℂ)
    (X₀ : Matrix n n ℂ) (a : ℝ) (ha : 0 < a)
    (hM : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖M t ω‖ ≤ C * Real.exp (-a * (t : ℝ)))
    (hF : ∀ᵐ ω ∂P, Tendsto (fun t => F t ω) atTop (nhds (Z ω)))
    (hZ : Measurable Z)
    (hlaw : ∀ t, IdentDistrib (X t) (fun ω => M t ω * X₀ * (M t ω)ᴴ + F t ω) P P) :
    TendstoInDistribution X atTop Z (fun _ => P) P := by
  have hlim := (ae_initial_plus_forcing_tendsto M F Z a ha hM hF).mono fun _ h => h X₀
  have hd := tendstoInDistribution_of_ae_tendsto
    (fun t => (hlaw t).aemeasurable_snd) hZ.aemeasurable hlim
  refine ⟨fun t => (hlaw t).aemeasurable_fst, hZ.aemeasurable, ?_⟩
  apply hd.tendsto.congr'
  exact Eventually.of_forall fun t => Subtype.ext (hlaw t).map_eq.symm

end MatrixBougerol.GeneralInitialBougerolLawDecay
