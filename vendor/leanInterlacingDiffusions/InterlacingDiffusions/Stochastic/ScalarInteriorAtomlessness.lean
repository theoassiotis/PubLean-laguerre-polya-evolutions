module

public import InterlacingDiffusions.Stochastic.ScalarPrefixAtomlessness
public import InterlacingDiffusions.Stochastic.CompactPrefixLampertiIncrement
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeLaw

/-! Fixed positive-time marginals of actual compact and exhausted scalar
diffusions, killed at strict survival, have no atoms under (R). -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}

namespace ScalarStoppedPrefixSDE

/-- An actual compact stopped scalar SDE under exact (R) assigns zero
strict-survival mass to every prescribed terminal point at positive time. -/
theorem killedLaw_singleton_of_regular
    {l u x : ℝ} {T : ℝ≥0}
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)
    {t : ℝ≥0} (ht : 0 < t) (y : ℝ) : S.killedLaw t {y} = 0 := by
  have hx : x ∈ I := hI ⟨hlx.le,hxu.le⟩
  obtain ⟨g,hg,_,K,hRep⟩ := S.exists_lamperti_increment_test C hC hT hlx hxu R hI x hx
  refine S.killedLaw_singleton_of_unit_noise g hg.continuous.measurable K.coe_nonneg ?_ ht y
  filter_upwards [hRep] with ω hω s v hsv hv
  exact hω s v hsv hv.le

end ScalarStoppedPrefixSDE

namespace ScalarInteriorFamily

/-- The actual open-interval lifetime killed law is atomless at every
positive time. The exact increasing compact-law limit preserves the zero. -/
theorem killedLaw_singleton_of_regular
    {x : ℝ} {E : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (R : ScalarDiffusionRegularOn a b I) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    F.killedLaw t {y} = 0 := by
  rw [F.killedLaw_apply_eq_iSup t (measurableSet_singleton y)]
  simp only [(F.prefix_data _).killedLaw_singleton_of_regular
    (F.noise_cap _) (F.noise_bound _) (scalarInteriorHorizon_pos _)
    (E.lower_initial _) (E.upper_initial _) R (E.inside _) ht y, iSup_const]

end ScalarInteriorFamily
end InterlacingDiffusions.Stochastic
