module

public import InterlacingDiffusions.Stochastic.CompactKilledResolventDensity
public import InterlacingDiffusions.Stochastic.DiscountedLifetimeMeasureExhaustion
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeTrace
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic

/-! The actual killed resolvent of an open-interval scalar lifetime is
absolutely continuous. Every pre-lifetime observation is covered by a
compact stopped diffusion with its proved Green density. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- Exact (R) gives absolute continuity of the genuine killed lifetime
resolvent with respect to Lebesgue measure. No pointwise transition density
or strong Markov assumption is used. -/
theorem lifetime_resolvent_absolutelyContinuous
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {rate : ℝ} (hRate : 0 < rate) :
    scalarDiscountedLifetimeMeasure P F.path F.lifetime rate ≪ volume := by
  have hCover (n : ℕ) : ∃ (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0),
      Measurable (uncurry Y) ∧ scalarDiscountedLifetimeMeasure P Y τ rate ≪ volume ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < F.clock n ω →
        (t : WithTop ℝ≥0) < τ ω ∧ F.path t ω = Y t ω := by
    let l := E.lower n
    let u := E.upper n
    have hlx : l < x := E.lower_initial n
    have hxu : x < u := E.upper_initial n
    have hlocal : Icc l u ⊆ I := E.inside n
    obtain ⟨A,C,hAl,huC,hseg⟩ := E.outer_margin R.isOpen R.ordConnected n
    obtain ⟨H⟩ := exists_scalar_compact_horizon_family_of_regular hB ℱ hBa hind hnull R
      A l x u C hAl hlx hxu huC hseg
    obtain ⟨G,Y,hYm,hY,_,hD⟩ := H.exists_discounted_killed_resolvent_density R hAl hlx hxu huC hseg hRate
    have hU := ScalarStoppedPrefixSDE.pathwise_unique_of_regular hB ℱ hBa hind R
      hlx hxu hlocal (scalarInteriorHorizon_pos n) (F.prefix_data n) (H.prefix_data n)
      (F.noise_cap n) (H.noise_cap n) (F.noise_bound n) (H.noise_bound n)
    refine ⟨Y,H.exitTime,hYm,?_,?_⟩
    · rw [hD]
      exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
    · filter_upwards [hU,F.path_prefix,H.path_original_prefix R hlx hxu hlocal,hY] with ω hu hf hh hy t ht
      have he : F.clock n ω = H.clock n ω := hu.1
      have hht : t < H.clock n ω := ht.trans_eq he
      refine ⟨(WithTop.coe_lt_coe.mpr hht).trans_le (le_iSup (fun k => (H.clock k ω : WithTop ℝ≥0)) n),?_⟩
      exact ((hf n t ht.le).trans (hu.2 t ht.le)).trans ((hh n t hht.le).trans (hy t).symm)
  choose Y ρ hYm hD hMap using hCover
  apply scalarDiscountedLifetimeMeasure_ac_of_cover F.path F.path_joint_measurable F.lifetime
    Y hYm ρ _ rate hRate volume hD
  filter_upwards [ae_all_iff.mpr hMap] with ω hω t ht
  obtain ⟨n,hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
  exact ⟨n,hω n t hn⟩

/-- The actual positive-discount killed lifetime law has a nonnegative
integrable Lebesgue density. This describes a time-averaged measure. -/
theorem exists_lifetime_resolvent_density
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {rate : ℝ} (hRate : 0 < rate) :
    ∃ d : ℝ → ℝ, Measurable d ∧ Integrable d volume ∧ (∀ x, 0 ≤ d x) ∧
      scalarDiscountedLifetimeMeasure P F.path F.lifetime rate =
        volume.withDensity (fun x => ENNReal.ofReal (d x)) := by
  let ν := scalarDiscountedLifetimeMeasure P F.path F.lifetime rate
  let : IsFiniteMeasure ν := scalarDiscountedLifetimeMeasure_isFinite P F.path F.lifetime hRate
  let d := fun x => (ν.rnDeriv volume x).toReal
  have hAC := F.lifetime_resolvent_absolutelyContinuous R hnull hRate
  refine ⟨d,(Measure.measurable_rnDeriv _ _).ennreal_toReal,
    Measure.integrable_toReal_rnDeriv,fun _ => ENNReal.toReal_nonneg,?_⟩
  change ν = volume.withDensity (fun x => ENNReal.ofReal (d x))
  calc
    ν = volume.withDensity (ν.rnDeriv volume) := (Measure.withDensity_rnDeriv_eq ν volume hAC).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top ν volume] with x hx
      exact (ENNReal.ofReal_toReal hx.ne).symm

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
