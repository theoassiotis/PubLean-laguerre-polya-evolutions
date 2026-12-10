module

public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixUniqueness
import Mathlib.Tactic

/-! Actual one-wall and unreflected prefix stochastic equations. A shared
strict dummy barrier outside both actual paths will supply the absent wall;
the absent regulator is the literal zero Stieltjes function. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- A single actual reflecting wall on a prefix. `isLower=true` means a
positive lower push; `false` means a negative upper push. The actual state
coefficient equations are required only through the supplied cutoff. -/
structure OneWallPrefixEquation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (isLower : Bool) (wall : Ω → C(ℝ≥0, ℝ)) (cutoff : Ω → ℝ≥0) where
  path : ℝ≥0 → Ω → ℝ
  noise : ℝ≥0 → Ω → ℝ
  drift : ℝ≥0 → Ω → ℝ
  push : Ω → StieltjesFunction ℝ≥0
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  continuous_push : ∀ᵐ ω ∂P, Continuous (push ω)
  push_zero : ∀ᵐ ω ∂P, push ω 0 = 0
  push_adapted : StronglyAdapted ℱ (fun t ω => push ω t)
  wall_bound : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω →
    if isLower then wall ω t ≤ path t ω else path t ω ≤ wall ω t
  contact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(push ω).measure.restrict (Iic (cutoff ω)),
    path t ω = wall ω t
  noise_adapted : StronglyAdapted ℱ noise
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => noise t ω)
  drift_adapted : StronglyAdapted ℱ drift
  drift_continuous : ∀ᵐ ω ∂P, Continuous (fun t => drift t ω)
  drift_integrable : ∀ᵐ ω ∂P, ∀ s t,
    IntervalIntegrable (fun r : ℝ => drift r.toNNReal ω) volume s t
  noise_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → noise t ω = σ (path t ω)
  drift_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → drift t ω = b (path t ω)
  integral_equation : ∀ᵐ ω ∂P, ∀ T, T ≤ cutoff ω →
    path T ω - path 0 ω - (∫ r in Ioc (0 : ℝ) (T : ℝ), drift r.toNNReal ω) -
      (if isLower then push ω T else -push ω T) =
        continuousLocalIto hB ℱ hBa hind noise noise_adapted noise_continuous T ω

/-- An actual unreflected equation only through a prefix. No reflection
regulators, comparison estimate or moment bound is assumed. -/
structure UnreflectedPrefixEquation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (cutoff : Ω → ℝ≥0) where
  path : ℝ≥0 → Ω → ℝ
  noise : ℝ≥0 → Ω → ℝ
  drift : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  noise_adapted : StronglyAdapted ℱ noise
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => noise t ω)
  drift_adapted : StronglyAdapted ℱ drift
  drift_continuous : ∀ᵐ ω ∂P, Continuous (fun t => drift t ω)
  drift_integrable : ∀ᵐ ω ∂P, ∀ s t,
    IntervalIntegrable (fun r : ℝ => drift r.toNNReal ω) volume s t
  noise_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → noise t ω = σ (path t ω)
  drift_prefix : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → drift t ω = b (path t ω)
  integral_equation : ∀ᵐ ω ∂P, ∀ T, T ≤ cutoff ω →
    path T ω - path 0 ω - (∫ r in Ioc (0 : ℝ) (T : ℝ), drift r.toNNReal ω) =
      continuousLocalIto hB ℱ hBa hind noise noise_adapted noise_continuous T ω



/-- Literal shared dummy walls outside both continuous paths. Exceptional
samples receive constant walls; all subsequent geometry is asserted AE.
No adaptedness of these auxiliary walls is claimed or needed. -/
def ywDummyWalls {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) :=
  if h : Continuous (fun t => X t ω) ∧ Continuous (fun t => Y t ω) then
    (⟨fun t => min (X t ω) (Y t ω) - 1, (h.1.min h.2).sub continuous_const⟩,
      ⟨fun t => max (X t ω) (Y t ω) + 1, (h.1.max h.2).add continuous_const⟩)
  else (0, 0)

theorem ywDummyWalls_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t, (ywDummyWalls X Y ω).1 t ≤ X t ω ∧
      (ywDummyWalls X Y ω).1 t ≤ Y t ω ∧
      X t ω ≤ (ywDummyWalls X Y ω).2 t ∧ Y t ω ≤ (ywDummyWalls X Y ω).2 t := by
  filter_upwards [hX, hY] with ω hx hy t
  simp only [ywDummyWalls, dite_eq_left (show Continuous (fun t => X t ω) ∧ Continuous (fun t => Y t ω) from ⟨hx, hy⟩), ContinuousMap.coe_mk]
  exact ⟨by linarith [min_le_left (X t ω) (Y t ω)],
    by linarith [min_le_right (X t ω) (Y t ω)],
    by linarith [le_max_left (X t ω) (Y t ω)],
    by linarith [le_max_right (X t ω) (Y t ω)]⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {wall : Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}

/-- Supply the absent wall by an actual auxiliary barrier and its regulator
by the literal zero Stieltjes function. The original actual path is retained. -/
def OneWallPrefixEquation.toTwoWall
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall cutoff)
    (lo hi : Ω → C(ℝ≥0, ℝ))
    (hlo : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → lo ω t ≤ S.path t ω)
    (hhi : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω ≤ hi ω t) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b
      (if isLower then wall else lo) (if isLower then hi else wall) cutoff := by
  cases isLower with
  | false =>
    refine {
      path := S.path
      noise := S.noise
      drift := S.drift
      lowerPush := fun _ => 0
      upperPush := S.push
      adapted := S.adapted
      continuous_path := S.continuous_path
      continuous_lower := Eventually.of_forall fun _ => continuous_const
      continuous_upper := S.continuous_push
      lower_zero := Eventually.of_forall fun _ => rfl
      upper_zero := S.push_zero
      regulator_adapted := ?_
      lower_bound := hlo
      upper_bound := S.wall_bound
      lower_contact := ?_
      upper_contact := S.contact
      noise_adapted := S.noise_adapted
      noise_continuous := S.noise_continuous
      drift_adapted := S.drift_adapted
      drift_continuous := S.drift_continuous
      drift_integrable := S.drift_integrable
      noise_prefix := S.noise_prefix
      drift_prefix := S.drift_prefix
      integral_equation := ?_ }
    · intro t
      convert (continuous_neg : Continuous (fun x : ℝ => -x)).comp_stronglyMeasurable (S.push_adapted t) using 1
      funext ω
      exact zero_sub _
    · exact Eventually.of_forall fun _ => by
        simp only [StieltjesFunction.measure_zero, Measure.restrict_zero, ae_zero, Filter.eventually_bot]
    · simpa only [Bool.false_eq_true, ite_false, StieltjesFunction.zero_apply, zero_sub] using S.integral_equation
  | true =>
    refine {
      path := S.path
      noise := S.noise
      drift := S.drift
      lowerPush := S.push
      upperPush := fun _ => 0
      adapted := S.adapted
      continuous_path := S.continuous_path
      continuous_lower := S.continuous_push
      continuous_upper := Eventually.of_forall fun _ => continuous_const
      lower_zero := S.push_zero
      upper_zero := Eventually.of_forall fun _ => rfl
      regulator_adapted := ?_
      lower_bound := S.wall_bound
      upper_bound := hhi
      lower_contact := S.contact
      upper_contact := ?_
      noise_adapted := S.noise_adapted
      noise_continuous := S.noise_continuous
      drift_adapted := S.drift_adapted
      drift_continuous := S.drift_continuous
      drift_integrable := S.drift_integrable
      noise_prefix := S.noise_prefix
      drift_prefix := S.drift_prefix
      integral_equation := ?_ }
    · intro t
      simpa only [StieltjesFunction.zero_apply, sub_zero] using S.push_adapted t
    · exact Eventually.of_forall fun _ => by
        simp only [StieltjesFunction.measure_zero, Measure.restrict_zero, ae_zero, Filter.eventually_bot]
    · simpa only [ite_true, StieltjesFunction.zero_apply, sub_zero] using S.integral_equation

/-- Zero actual regulators embed an unreflected prefix equation into a
reflected one with any proved auxiliary enclosing barriers. -/
def UnreflectedPrefixEquation.toTwoWall
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff)
    (lo hi : Ω → C(ℝ≥0, ℝ))
    (hlo : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → lo ω t ≤ S.path t ω)
    (hhi : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω ≤ hi ω t) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b lo hi cutoff where
  path := S.path
  noise := S.noise
  drift := S.drift
  lowerPush := fun _ => 0
  upperPush := fun _ => 0
  adapted := S.adapted
  continuous_path := S.continuous_path
  continuous_lower := Eventually.of_forall fun _ => continuous_const
  continuous_upper := Eventually.of_forall fun _ => continuous_const
  lower_zero := Eventually.of_forall fun _ => rfl
  upper_zero := Eventually.of_forall fun _ => rfl
  regulator_adapted := fun _ => by simpa only [StieltjesFunction.zero_apply, sub_self] using
    (stronglyMeasurable_const : StronglyMeasurable[ℱ _] (fun _ : Ω => (0 : ℝ)))
  lower_bound := hlo
  upper_bound := hhi
  lower_contact := Eventually.of_forall fun _ => by
    simp only [StieltjesFunction.measure_zero, Measure.restrict_zero, ae_zero, Filter.eventually_bot]
  upper_contact := Eventually.of_forall fun _ => by
    simp only [StieltjesFunction.measure_zero, Measure.restrict_zero, ae_zero, Filter.eventually_bot]
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted := S.drift_adapted
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := S.noise_prefix
  drift_prefix := S.drift_prefix
  integral_equation := by
    simpa only [StieltjesFunction.zero_apply, sub_self, sub_zero] using S.integral_equation



/-- The one-wall adapter preserves the actual original path exactly. -/
theorem OneWallPrefixEquation.toTwoWall_path
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall cutoff)
    (lo hi : Ω → C(ℝ≥0, ℝ))
    (hlo : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → lo ω t ≤ S.path t ω)
    (hhi : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.path t ω ≤ hi ω t) :
    (S.toTwoWall lo hi hlo hhi).path = S.path := by
  cases isLower <;> rfl

/-- General-modulus uniqueness with either one genuine lower wall or one
upper wall. Dummy barriers are actually constructed from the two paths. -/
theorem OneWallPrefixEquation.pathwise_unique_of_modulus
    {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (S R : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall (boundedClosedExitTime q T))
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω = R.path t ω := by
  let lo := fun ω => (ywDummyWalls S.path R.path ω).1
  let hi := fun ω => (ywDummyWalls S.path R.path ω).2
  have hg := ywDummyWalls_bounds S.path R.path S.continuous_path R.continuous_path
  have hSL : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → lo ω t ≤ S.path t ω :=
    hg.mono fun _ h t _ => (h t).1
  have hSU : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ≤ hi ω t :=
    hg.mono fun _ h t _ => (h t).2.2.1
  have hRL : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → lo ω t ≤ R.path t ω :=
    hg.mono fun _ h t _ => (h t).2.1
  have hRU : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ≤ hi ω t :=
    hg.mono fun _ h t _ => (h t).2.2.2
  let A := S.toTwoWall lo hi hSL hSU
  let C := R.toTwoWall lo hi hRL hRU
  have hA : A.path = S.path := S.toTwoWall_path lo hi hSL hSU
  have hC : C.path = R.path := R.toTwoWall_path lo hi hRL hRU
  have hp := A.pathwise_unique C hqa hqc (hρ.testFamilyOn σ D₀ c hnoise)
    (by simpa only [hA] using hSD) (by simpa only [hC] using hRD) L hb
    (by simpa only [hA, hC] using h0)
  simpa only [hA, hC] using hp

/-- General-modulus uniqueness for actual unreflected prefix equations. No
moment bounds or existence of a reflected solution are assumed. -/
theorem UnreflectedPrefixEquation.pathwise_unique_of_modulus
    {q : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (S R : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b (boundedClosedExitTime q T))
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    {D₀ : Set ℝ} {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ D₀, ∀ y ∈ D₀, x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (hSD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω = R.path t ω := by
  let lo := fun ω => (ywDummyWalls S.path R.path ω).1
  let hi := fun ω => (ywDummyWalls S.path R.path ω).2
  have hg := ywDummyWalls_bounds S.path R.path S.continuous_path R.continuous_path
  have hSL : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → lo ω t ≤ S.path t ω :=
    hg.mono fun _ h t _ => (h t).1
  have hSU : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → S.path t ω ≤ hi ω t :=
    hg.mono fun _ h t _ => (h t).2.2.1
  have hRL : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → lo ω t ≤ R.path t ω :=
    hg.mono fun _ h t _ => (h t).2.1
  have hRU : ∀ᵐ ω ∂P, ∀ t, t ≤ boundedClosedExitTime q T ω → R.path t ω ≤ hi ω t :=
    hg.mono fun _ h t _ => (h t).2.2.2
  exact (S.toTwoWall lo hi hSL hSU).pathwise_unique (R.toTwoWall lo hi hRL hRU)
    hqa hqc (hρ.testFamilyOn σ D₀ c hnoise) hSD hRD L hb h0

end InterlacingDiffusions.Stochastic
