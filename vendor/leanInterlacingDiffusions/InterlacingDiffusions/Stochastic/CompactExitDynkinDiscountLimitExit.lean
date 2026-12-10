module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitResolvent
import Mathlib.Tactic

/-! The true uncapped compact exit has a finite mean bounded by its actual
source Green potential. Finiteness is derived from capped SDE estimates. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- The actual exit clock as a real random variable, equal to physical time
on the proved almost-sure event of finite exit. -/
def exitReal (ω : Ω) : ℝ := ENNReal.toReal (F.exitTime ω)

/-- The finite physical clock, with an immaterial zero on the null event
where it is infinite. -/
def exitNNReal (ω : Ω) : ℝ≥0 := ENNReal.toNNReal (F.exitTime ω)

/-- The actual exit state of the common continuous stopped process. -/
def exitLocation (ω : Ω) : ℝ := F.path (F.exitNNReal ω) ω

/-- The literal extended mean exit is bounded by the actual Green potential.
In particular it is finite; no finite-exit premise is supplied. -/
theorem lintegral_exitTime_le_green_potential
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    (∫⁻ ω, F.exitTime ω ∂P) ≤
      ENNReal.ofReal (scalarDirichletPotential a b c k l u (fun _ => 1) x) := by
  have hh (n) := (F.prefix_data n).expected_exit_le_green_potential R
    (F.noise_cap n) (F.noise_bound n) (scalarInteriorHorizon_pos n) hlx hxu hc hk hl hu
  have hm (n) : AEMeasurable (fun ω => (F.clock n ω : ℝ≥0∞)) P :=
    by simpa only [clock,ENNReal.ofReal_coe_nnreal] using (hh n).1.aemeasurable.ennreal_ofReal
  have hseg : Icc l u ⊆ I := R.ordConnected.out hl hu
  change (∫⁻ ω, ⨆ n, (F.clock n ω : ℝ≥0∞) ∂P) ≤ _
  rw [lintegral_iSup' hm]
  · apply iSup_le
    intro n
    rw [lintegral_coe_eq_integral (F.clock n) (hh n).1]
    exact ENNReal.ofReal_le_ofReal (hh n).2
  · filter_upwards [F.clock_monotone R hlx hxu hseg] with ω hn
    exact fun n m hnm => ENNReal.coe_le_coe.mpr (hn hnm)

/-- Almost-sure finite actual physical exit is a consequence of the Green
bound and the genuinely constructed same-domain horizon family. -/
theorem exitTime_lt_top_ae
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    ∀ᵐ ω ∂P, F.exitTime ω < ⊤ := by
  have hm (n) : AEMeasurable (fun ω => (F.clock n ω : ℝ≥0∞)) P := by
    have hh := (F.prefix_data n).expected_exit_le_green_potential R
      (F.noise_cap n) (F.noise_bound n) (scalarInteriorHorizon_pos n) hlx hxu hc hk hl hu
    simpa only [clock,ENNReal.ofReal_coe_nnreal] using hh.1.aemeasurable.ennreal_ofReal
  apply ae_lt_top' (AEMeasurable.iSup hm)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (F.lintegral_exitTime_le_green_potential R hlx hxu hc hk hl hu)

/-- The real actual physical exit is integrable and has the source Green
mean bound after the cap is genuinely removed. -/
theorem expected_exit_le_green_potential
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    Integrable F.exitReal P ∧
      (∫ ω, F.exitReal ω ∂P) ≤ scalarDirichletPotential a b c k l u (fun _ => 1) x := by
  have hm : AEMeasurable (fun ω => (F.exitTime ω : ℝ≥0∞)) P := by
    apply AEMeasurable.iSup (α := ℝ≥0∞)
    intro n
    have hh := (F.prefix_data n).expected_exit_le_green_potential R
      (F.noise_cap n) (F.noise_bound n) (scalarInteriorHorizon_pos n) hlx hxu hc hk hl hu
    convert hh.1.aemeasurable.ennreal_ofReal using 1
    funext ω
    exact ENNReal.ofReal_coe_nnreal.symm
  have hb := F.lintegral_exitTime_le_green_potential R hlx hxu hc hk hl hu
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hfin,?_⟩
  change (∫ ω, ENNReal.toReal (F.exitTime ω) ∂P) ≤ _
  rw [integral_toReal hm (F.exitTime_lt_top_ae R hlx hxu hc hk hl hu)]
  have hn : 0 ≤ scalarDirichletPotential a b c k l u (fun _ => 1) x :=
    R.dirichletPotential_nonneg continuousOn_const (fun _ _ => by norm_num)
    hc hk hl hu (hlx.trans hxu) ⟨hlx.le,hxu.le⟩
  exact ((ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hb).trans_eq
    (ENNReal.toReal_ofReal hn)

/-- Actual capped clocks eventually equal the finite physical exit itself. -/
theorem eventually_clock_eq_exitNNReal
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, F.clock n ω = F.exitNNReal ω := by
  filter_upwards [F.finite_exit_eventually_clock R hlx hxu (R.ordConnected.out hl hu),
    F.exitTime_lt_top_ae R hlx hxu hc hk hl hu] with ω he hfin
  exact he _ (ENNReal.coe_toNNReal hfin.ne).symm

/-- The actual finite exit state belongs to the two physical endpoints. -/
theorem exitLocation_endpoints
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    ∀ᵐ ω ∂P, F.exitLocation ω = l ∨ F.exitLocation ω = u := by
  filter_upwards [F.eventually_clock_eq_exitNNReal R hlx hxu hc hk hl hu,
    F.path_original_prefix R hlx hxu (R.ordConnected.out hl hu)] with ω he hp
  obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers (F.exitNNReal ω)
  obtain ⟨n,hn,hclock⟩ := (he.and (eventually_ge_atTop N)).exists
  have hlt : F.clock n ω < scalarInteriorHorizon n := by
    rw [hn]
    exact hN.trans_le (scalarInteriorHorizon_monotone hclock)
  have hh := (F.prefix_data n).exit_endpoint_of_lt_cap (scalarInteriorHorizon_pos n) hlx hxu ω hlt
  have heq : (F.prefix_data n).path (F.clock n ω) ω = F.exitLocation ω := by
    rw [hp n _ le_rfl,hn]
    rfl
  change (F.prefix_data n).path (F.clock n ω) ω = l ∨ (F.prefix_data n).path (F.clock n ω) ω = u at hh
  rwa [heq] at hh

end InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily
