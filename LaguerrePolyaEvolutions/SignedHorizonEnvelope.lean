module

public import LaguerrePolyaEvolutions.SignedChamberProof
public import LaguerrePolyaEvolutions.SignedMomentEstimate

/-! The signed moment bound of Lemma 2.4 gives the integrable horizon envelope
used in the original-event calculation (48)–(49). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open GLNSpde GLNSpde.Draft

namespace LaguerrePolyaEvolutions

/-- The initial-size cutoff is measurable at time zero in the original filtration. -/
theorem signedInitialSizeCutoff_measurable {Ω : Type} [m : MeasurableSpace Ω]
    {F : Filtration Time m} {X : Ω → Path E}
    (hX₀ : @Measurable Ω E (F 0) (borel E) (fun ω => X ω 0)) (K : ℕ) :
    MeasurableSet[F 0] (signedInitialSizeCutoff X K) := by
  have hX₀' : Measurable[F 0] (fun ω => X ω 0) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX₀
  exact measurableSet_le (measurable_signedSize.comp hX₀') measurable_const

/-- The shifted initial square is integrable on each initial-size cutoff. -/
theorem signedInitialSizeCutoff_initialSquare_integrable
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {F : Filtration Time m} {X : Ω → Path E}
    (hX₀ : @Measurable Ω E (F 0) (borel E) (fun ω => X ω 0)) (K : ℕ) :
    Integrable (fun ω => (1 + signedSize (X ω 0)) ^ 2)
      (P.restrict (signedInitialSizeCutoff X K)) := by
  have hX₀' : Measurable (fun ω => X ω 0) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX₀.mono (F.le 0) le_rfl
  have hf : Measurable (fun ω => (1 + signedSize (X ω 0)) ^ 2) :=
    (measurable_const.add (measurable_signedSize.comp hX₀')).pow_const 2
  have hB : MeasurableSet (signedInitialSizeCutoff X K) :=
    F.le 0 _ (signedInitialSizeCutoff_measurable hX₀ K)
  refine (integrable_const ((1 + (K : ℝ)) ^ 2)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hB (μ := P)] with ω hω
  change signedSize (X ω 0) ≤ (K : ℝ) at hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (signedSize_nonneg (X ω 0)))
    (add_le_add le_rfl hω) 2

/-- The cutoff supremum L² estimate supplies the exact shifted-size envelope
needed for averaging on the same original initial event. -/
def signedHorizonSizeEnvelope_of_stoppedSecondMomentControl
    {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {a b : ℝ} {X : Ω → Path E}
    {A : Set Ω} {H : Time}
    (h : ∀ n : ℕ, SignedStoppedSecondMomentControl P F a b X A n H) :
    SignedHorizonSizeEnvelope (P : Measure Ω) A X H := by
  let f (ω : Ω) := (prefixNorm H (shiftedSignedSizePath (X ω))) ^ 2
  have hshift : Continuous shiftedSignedSizePath :=
    ContinuousMap.continuous_postcomp (⟨fun g : E => 1 + signedSize g,
      continuous_const.add continuous_signedSize⟩ : C(E, ℝ))
  have hf : Measurable f := (((continuous_prefixNorm H).comp hshift).pow 2).measurable.comp
    (h 0).characteristics.measurable
  have hfn : 0 ≤ᵐ[(P : Measure Ω).restrict A] f :=
    Eventually.of_forall fun ω => sq_nonneg _
  have hfi : Integrable f ((P : Measure Ω).restrict A) := by
    refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hfn).mpr ?_⟩
    exact (signed_second_moment_lintegral_bound h).trans_lt ENNReal.ofReal_lt_top
  refine ⟨fun ω => 1 + f ω, (integrable_const 1).add hfi, Eventually.of_forall ?_⟩
  intro ω s hs
  let p := shiftedSignedSizePath (X ω)
  have hp : ‖p s‖ ≤ prefixNorm H p := by
    apply le_of_not_gt
    intro hn
    exact (lt_irrefl _) ((prefixNorm_lt_iff.mp hn) s hs)
  calc
    1 + signedSize (X ω s) = p s := rfl
    _ ≤ ‖p s‖ := Real.le_norm_self _
    _ ≤ prefixNorm H p := hp
    _ ≤ 1 + f ω := by
      change prefixNorm H p ≤ 1 + (prefixNorm H p) ^ 2
      nlinarith [sq_nonneg (prefixNorm H p - 1)]

/-- The stopped second-moment controls on the original initial-size cutoffs. -/
def SignedProductStoppedSecondMomentControls (a b : ℝ) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E), WeakSolution Subtype.val (signedDrift a b) QHP P F X →
    ∀ (H : Time) (K n : ℕ),
      SignedStoppedSecondMomentControl P F a b X (signedInitialSizeCutoff X K) n H

/-- The finite-horizon envelopes for the signed chamber proof follow from the
stopped second-moment controls at all cutoff levels. -/
theorem SignedProductStoppedSecondMomentControls.horizonEnvelopes {a b : ℝ}
    (h : SignedProductStoppedSecondMomentControls a b) : SignedProductHorizonEnvelopes a b := by
  intro Ω m P F X hX H K
  exact ⟨signedHorizonSizeEnvelope_of_stoppedSecondMomentControl (h P F X hX H K)⟩

end LaguerrePolyaEvolutions
