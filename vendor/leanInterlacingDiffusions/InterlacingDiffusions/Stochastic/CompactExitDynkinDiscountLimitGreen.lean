module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitLocation
import Mathlib.Tactic

/-! Actual undiscounted occupation at the true finite compact exit equals
the literal source scale/speed Green potential. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

private theorem compact_occupation_norm_le (Y : ℝ≥0 → ℝ) (q : ℝ≥0)
    (f : ℝ → ℝ) (D : ℝ) (hD : ∀ t ≤ q, ‖f (Y t)‖ ≤ D) :
    ‖∫ r in Ioc (0 : ℝ) (q : ℝ), f (Y r.toNNReal)‖ ≤ D*(q : ℝ) := by
  have hh := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun r : ℝ => f (Y r.toNNReal)) (s := Ioc (0 : ℝ) (q : ℝ))
    (by simp [Real.volume_Ioc]) (fun r hr => hD _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))
  simpa only [measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal q.coe_nonneg] using hh

namespace ScalarCompactHorizonFamily
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- The actual undiscounted occupation until the almost-surely finite
physical exit. The null infinite-clock event uses the same zero convention. -/
def occupation (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (F.exitReal ω), f (F.path r.toNNReal ω)

/-- The zero-discount occupation has the literal finite-time integral form. -/
theorem finite_zero_discount_occupation (f : ℝ → ℝ) (ω : Ω) :
    scalarDiscountOccupation (fun t => F.path t ω) (F.exitNNReal ω) 0 f = F.occupation f ω := by
  rw [scalarDiscountOccupation_finite]
  simp only [zero_mul,neg_zero,Real.exp_zero,one_mul]
  rfl

/-- The actual finite-clock occupation eventually agrees exactly with each
sufficiently late supplied SDE occupation. -/
theorem occupation_eventually_capped
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) (f : ℝ → ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, F.cappedDiscountOccupation n 0 f ω = F.occupation f ω := by
  filter_upwards [F.eventually_clock_eq_exitNNReal R hlx hxu hc hk hl hu,
    F.cappedDiscountOccupation_eq R hlx hxu (R.ordConnected.out hl hu) 0 f] with ω he hp
  filter_upwards [he] with n hn
  rw [hp n,hn,F.finite_zero_discount_occupation]

/-- The finite-clock definition is the actual strict killed occupation up
to the literal uncapped physical exit, with no cap residual. -/
theorem occupation_eq_strict_physical
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) (f : ℝ → ℝ) :
    ∀ᵐ ω ∂P, F.occupation f ω =
      ∫ r in Ioi (0 : ℝ), if (r.toNNReal : WithTop ℝ≥0) < F.physicalExitTime ω
        then f (F.path r.toNNReal ω) else 0 := by
  filter_upwards [F.exitTime_lt_top_ae R hlx hxu hc hk hl hu,
    F.exitTime_eq_physical R hlx hxu (R.ordConnected.out hl hu)] with ω hfin hp
  rw [← F.finite_zero_discount_occupation f ω]
  have heq : (F.exitNNReal ω : WithTop ℝ≥0) = F.exitTime ω := ENNReal.coe_toNNReal hfin.ne
  rw [heq,scalarDiscountOccupation_eq_strict,hp]
  simp only [zero_mul,neg_zero,Real.exp_zero,one_mul]

/-- The capped occupations are dominated by a constant times the true
integrable physical clock, so expectation passes to undiscounted occupation. -/
theorem occupation_integrable_tendsto
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I)
    (f : ℝ → ℝ) (D : ℝ≥0) (hD : ∀ z ∈ Icc l u, ‖f z‖ ≤ (D : ℝ))
    (hcap : ∀ n, Integrable (F.cappedDiscountOccupation n 0 f) P) :
    Integrable (F.occupation f) P ∧
      Tendsto (fun n => ∫ ω, F.cappedDiscountOccupation n 0 f ω ∂P) atTop
        (𝓝 (∫ ω, F.occupation f ω ∂P)) := by
  have hcapped (n : ℕ) (ω : Ω) : ‖F.cappedDiscountOccupation n 0 f ω‖ ≤ (D : ℝ)*(F.clock n ω : ℝ) := by
    change ‖∫ r in Ioc (0 : ℝ) (F.clock n ω : ℝ),
      Real.exp (-0*r)*f ((F.prefix_data n).path r.toNNReal ω)‖ ≤ _
    simp only [zero_mul,neg_zero,Real.exp_zero,one_mul]
    exact compact_occupation_norm_le _ _ f D (fun t ht => hD _
      ((F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n) hlx hxu ω ht))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F.cappedDiscountOccupation n 0 f ω) atTop
      (𝓝 (F.occupation f ω)) := by
    filter_upwards [F.occupation_eventually_capped R hlx hxu hc hk hl hu f] with ω he
    exact tendsto_const_nhds.congr' (he.mono fun _ hn => hn.symm)
  have hbound : ∀ᵐ ω ∂P, ‖F.occupation f ω‖ ≤ (D : ℝ)*F.exitReal ω ∧
      ∀ n, ‖F.cappedDiscountOccupation n 0 f ω‖ ≤ (D : ℝ)*F.exitReal ω := by
    filter_upwards [F.clock_monotone R hlx hxu (R.ordConnected.out hl hu),
      F.eventually_clock_eq_exitNNReal R hlx hxu hc hk hl hu,
      F.occupation_eventually_capped R hlx hxu hc hk hl hu f] with ω hm he ho
    have hclock (n) : F.clock n ω ≤ F.exitNNReal ω := by
      obtain ⟨m,heq,hmn⟩ := (he.and (eventually_ge_atTop n)).exists
      exact (hm hmn).trans_eq heq
    have hcap' (n) : ‖F.cappedDiscountOccupation n 0 f ω‖ ≤ (D : ℝ)*F.exitReal ω :=
      (hcapped n ω).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hclock n)) D.coe_nonneg)
    refine ⟨?_,hcap'⟩
    obtain ⟨n,hn⟩ := ho.exists
    exact hn ▸ hcap' n
  have hi := (F.expected_exit_le_green_potential R hlx hxu hc hk hl hu).1.const_mul (D : ℝ)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hcap n).aestronglyMeasurable) hlim
  exact ⟨hi.mono' hm (hbound.mono fun _ h => h.1),
    tendsto_integral_of_dominated_convergence (fun ω => (D : ℝ)*F.exitReal ω)
      (fun n => (hcap n).aestronglyMeasurable) hi (fun n => hbound.mono fun _ h => h.2 n) hlim⟩

/-- Actual uncapped killed occupation is the genuine source Green potential.
The cap is removed using the independently proved integrable true exit clock. -/
theorem occupation_eq_green_potential
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    Integrable (F.occupation f) P ∧
      (∫ ω, F.occupation f ω ∂P) = scalarDirichletPotential a b c k l u f x := by
  let v := scalarDirichletPotential a b c k l u f
  have hs : Icc l u ⊆ I := R.ordConnected.out hl hu
  have hg (n) := (F.prefix_data n).exit_green_occupation R (F.noise_cap n) (F.noise_bound n)
    (scalarInteriorHorizon_pos n) hlx hxu hc hk hl hu f hf
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn (hf.mono hs)
  let N : ℝ≥0 := ⟨max D 0,le_max_right _ _⟩
  have hcap (n) : Integrable (F.cappedDiscountOccupation n 0 f) P := by
    change Integrable (fun ω => ∫ r in Ioc (0 : ℝ)
      (scalarInteriorExit (F.prefix_data n).path l u (scalarInteriorHorizon n) ω : ℝ),
      Real.exp (-0*r)*f ((F.prefix_data n).path r.toNNReal ω)) P
    simpa only [zero_mul,neg_zero,Real.exp_zero,one_mul] using (hg n).2.1
  have hlim := F.occupation_integrable_tendsto R hlx hxu hc hk hl hu f N
    (fun z hz => (hD z hz).trans (le_max_left _ _)) hcap
  obtain ⟨V,hV⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn
    ((R.dirichletPotential_contDiffOn (r := u) hf hc hk hl).continuousOn.mono hs)
  obtain ⟨hvl,hvu⟩ := R.dirichletPotential_boundary hc hk hl hu (hlx.trans hxu) f
  have hzero : ∀ᵐ ω ∂P, Tendsto (fun n => v ((F.prefix_data n).path (F.clock n ω) ω)) atTop (𝓝 0) := by
    filter_upwards [F.eventually_terminal_eq_exitLocation R hlx hxu hc hk hl hu,
      F.exitLocation_endpoints R hlx hxu hc hk hl hu] with ω he hb
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    rw [hn]
    rcases hb with hL | hU
    · rw [hL]; exact hvl.symm
    · rw [hU]; exact hvu.symm
  have hterminal : Tendsto (fun n => ∫ ω, v ((F.prefix_data n).path (F.clock n ω) ω) ∂P) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (fun _ => V)
      (fun n => (hg n).1.aestronglyMeasurable) (integrable_const V)
      (fun n => Eventually.of_forall fun ω => hV _ ((F.prefix_data n).prefix_bounds
        (scalarInteriorHorizon_pos n) hlx hxu ω le_rfl)) hzero
    change Tendsto (fun n => ∫ ω, scalarDirichletPotential a b c k l u f
      ((F.prefix_data n).path (scalarInteriorExit (F.prefix_data n).path l u (scalarInteriorHorizon n) ω) ω) ∂P)
      atTop (𝓝 0)
    simpa only [MeasureTheory.integral_zero] using hh
  have hvalue : Tendsto (fun n => ∫ ω, F.cappedDiscountOccupation n 0 f ω ∂P) atTop (𝓝 (v x)) := by
    have hh := (show Tendsto (fun _ : ℕ => v x) atTop (𝓝 (v x)) from tendsto_const_nhds).sub hterminal
    simp only [sub_zero] at hh
    apply hh.congr
    intro n
    have he := (hg n).2.2
    simpa only [cappedDiscountOccupation,clock,zero_mul,neg_zero,Real.exp_zero,one_mul] using he.symm
  exact ⟨hlim.1,tendsto_nhds_unique hlim.2 hvalue⟩

/-- The full occupation identity has the literal source scale/speed Green
integral on its right-hand side. -/
theorem occupation_eq_green_integral
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    (∫ ω, F.occupation f ω ∂P) =
      ∫ y in l..u, scalarDirichletGreen a b c k l u x y *
        (scalarSpeedDensity a b c k y*f y) := by
  rw [(F.occupation_eq_green_potential R hlx hxu hc hk hl hu f hf).2]
  exact R.dirichletPotential_eq_integral_green hf hc hk hl hu (hlx.trans hxu) ⟨hlx.le,hxu.le⟩

/-- The actual uncapped expected physical exit equals GreenOne exactly. -/
theorem expected_exit_eq_green_potential
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    Integrable F.exitReal P ∧
      (∫ ω, F.exitReal ω ∂P) = scalarDirichletPotential a b c k l u (fun _ => 1) x := by
  have he : F.occupation (fun _ => 1) = F.exitReal := by
    funext ω
    change (∫ r in Ioc (0 : ℝ) (F.exitReal ω), (1 : ℝ)) = F.exitReal ω
    rw [setIntegral_one_eq_measureReal,measureReal_def,Real.volume_Ioc,sub_zero]
    exact ENNReal.toReal_ofReal (show 0 ≤ F.exitReal ω from ENNReal.toReal_nonneg)
  have hh := F.occupation_eq_green_potential R hlx hxu hc hk hl hu (fun _ => 1) continuousOn_const
  rwa [he] at hh

end ScalarCompactHorizonFamily
end InterlacingDiffusions.Stochastic
