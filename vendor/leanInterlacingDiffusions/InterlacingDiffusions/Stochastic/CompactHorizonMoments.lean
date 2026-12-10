module

public import InterlacingDiffusions.Stochastic.CompactExitMomentTails
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitData
import Mathlib.Tactic

/-! Uniform-in-horizon high moments of the actual common fixed-domain scalar
process. The moment constants depend on compact coefficient bounds, not on the
constructed continuation caps or horizons. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarStoppedMoments
namespace InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)
  {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hlx : l<x) (hxu : x<u) (hI : Icc l u ⊆ I)

include R hlx hxu hI

/-- An actual moment bound on the patched common compact-stopped process.
All continuation caps disappear from the exported constant. -/
theorem common_moment_bound (A B D : ℝ) (hA : 0≤A) (hB : 0≤B) (hD : 0≤D)
    (haA : ∀z∈Icc l u,a z≤A) (hb : ∀z∈Icc l u,|b z|≤B)
    (hz : ∀z∈Icc l u,|z-x|≤D) (m : ℕ) (t : ℝ≥0) :
    Integrable (fun ω => displacement x m (F.path t ω)) P ∧
    (∫ω,displacement x m (F.path t ω) ∂P) ≤ momentConstant (generatorCoeff A B D) m*(t:ℝ)^m := by
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers t
  have heq : (fun ω => displacement x m ((F.prefix_data n).compactStoppedPath t ω)) =ᵐ[P]
      (fun ω => displacement x m (F.path t ω)) := by
    filter_upwards [F.path_prefix R hlx hxu hI] with ω hh
    rw [show (F.prefix_data n).compactStoppedPath t ω=F.stoppedPath n t ω from rfl,hh n t hn.le]
  have hi := (F.prefix_data n).integrable_prefix_test (scalarInteriorHorizon_pos n) hlx hxu
    (displacement x m) (by unfold displacement; fun_prop) t
  refine ⟨hi.congr heq,?_⟩
  rw [← integral_congr_ae heq]
  exact (F.prefix_data n).compact_moment_bound (F.noise_cap n) (F.noise_bound n)
    (scalarInteriorHorizon_pos n) hlx hxu (R.diffusion.continuousOn.mono hI) (R.drift.mono hI)
    A B D hA hB hD (fun z hz => (R.positive z (hI hz)).le) haA hb hz m t hn.le

/-- Exact scalar regularity on the fixed compact interval yields all common
path moments and tails, for every deterministic time. -/
theorem exists_common_moment_bounds :
    ∃ K : ℕ → ℝ, (∀m,0≤K m) ∧ ∀(m : ℕ) (t : ℝ≥0),
      Integrable (fun ω => displacement x m (F.path t ω)) P ∧
      (∫ω,displacement x m (F.path t ω) ∂P) ≤ K m*(t:ℝ)^m ∧
      ∀δ : ℝ, 0<δ → δ^(2*m)*P.real {ω | δ≤|F.path t ω-x|} ≤ K m*(t:ℝ)^m := by
  obtain ⟨A₀,hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (R.diffusion.continuousOn.mono hI)
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (R.drift.mono hI)
  let A := max A₀ 0
  let B := max B₀ 0
  let D := u-l
  have hA : 0≤A := le_max_right _ _
  have hB : 0≤B := le_max_right _ _
  have hD : 0≤D := by dsimp [D]; linarith
  have haA : ∀z∈Icc l u,a z≤A := fun z hz =>
    (le_abs_self _).trans ((hA₀ z hz).trans (le_max_left _ _))
  have hb : ∀z∈Icc l u,|b z|≤B := fun z hz => (hB₀ z hz).trans (le_max_left _ _)
  have hz : ∀z∈Icc l u,|z-x|≤D := by
    intro z hz
    rw [abs_le]
    dsimp [D]
    constructor <;> linarith [hz.1,hz.2]
  refine ⟨momentConstant (generatorCoeff A B D),
    fun m => momentConstant_nonneg (fun n => generatorCoeff_nonneg hA hB hD n) m,?_⟩
  intro m t
  obtain ⟨hi,hm⟩ := F.common_moment_bound R hlx hxu hI A B D hA hB hD haA hb hz m t
  exact ⟨hi,hm,fun δ hδ => tail_of_moment _ x δ _ t m hδ hi hm⟩

/-- The true common lifetime event forces a large stopped displacement. This
uses only its actual definition as the supremum of the consistent clocks. -/
theorem common_early_exit_displacement (t : ℝ≥0) :
    ∀ᵐω ∂P, F.exitTime ω≤(t:WithTop ℝ≥0) →
      min (x-l) (u-x)≤|F.path t ω-x| := by
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers t
  filter_upwards [F.path_prefix R hlx hxu hI] with ω hh hexit
  have hclock : F.clock n ω≤t := by
    apply WithTop.coe_le_coe.mp
    exact (le_iSup (fun k => (F.clock k ω : WithTop ℝ≥0)) n).trans hexit
  rw [← hh n t hn.le]
  exact (F.prefix_data n).early_exit_displacement (scalarInteriorHorizon_pos n) hlx hxu t hn ω hclock

/-- Polynomial tails for the actual uncapped physical lifetime of the common
fixed-domain scalar process, including atoms at the deterministic observation
time. No finite-exit or density hypothesis is needed. -/
theorem exists_common_exit_moment_tails :
    ∃ K : ℕ → ℝ, (∀m,0≤K m) ∧ ∀(m : ℕ) (t : ℝ≥0),
      (min (x-l) (u-x))^(2*m) * P.real {ω | F.exitTime ω≤(t:WithTop ℝ≥0)} ≤
        K m*(t:ℝ)^m := by
  obtain ⟨K,hK,hbounds⟩ := F.exists_common_moment_bounds R hlx hxu hI
  refine ⟨K,hK,?_⟩
  intro m t
  have hδ : 0<min (x-l) (u-x) := lt_min (sub_pos.mpr hlx) (sub_pos.mpr hxu)
  have h := (hbounds m t).2.2 (min (x-l) (u-x)) hδ
  have hmono : P.real {ω | F.exitTime ω≤(t:WithTop ℝ≥0)} ≤
      P.real {ω | min (x-l) (u-x)≤|F.path t ω-x|} := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
      (F.common_early_exit_displacement R hlx hxu hI t))
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans h

end InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily
