module

public import InterlacingDiffusions.Stochastic.StieltjesMeasurability
public import InterlacingDiffusions.Reflection.GlobalSkorokhodMap
public import InterlacingDiffusions.Reflection.BoundaryIntegral
import Mathlib.Tactic

/-! Separate adaptation of the actual continuous increasing two-wall pushes.
The normalized contact weight recovers the lower push from the adapted net by
actual signed Stieltjes mesh limits. No measure, null repair or chosen measurable
version is used. Strict separation of the actual walls remains explicit. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators
namespace InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Reflection

/-- The weight equals one at a lower contact and zero at an upper contact. -/
def lowerContactWeight (l u X : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (u t - X t) / (u t - l t)

lemma continuous_lowerContactWeight {l u X : ℝ≥0 → ℝ}
    (hl : Continuous l) (hu : Continuous u) (hX : Continuous X)
    (hgap : ∀ t, l t < u t) : Continuous (lowerContactWeight l u X) :=
  (hu.sub hX).div (hu.sub hl) (fun t => sub_ne_zero.mpr (ne_of_gt (hgap t)))

/-- The contact weight recovers the actual lower push, including at time zero. -/
theorem twoWallSolution_lowerContactWeight_integral
    {z l u : C(ℝ≥0, ℝ)} (S : TwoWallSolution z l u)
    (hgap : ∀ t, l t < u t) (T : ℝ≥0) :
    (∫ t in Icc 0 T, lowerContactWeight l u S.path t ∂S.lowerPush.measure) -
    (∫ t in Icc 0 T, lowerContactWeight l u S.path t ∂S.upperPush.measure) =
      S.lowerPush T := by
  have hL : (fun t => lowerContactWeight l u S.path t) =ᵐ[S.lowerPush.measure]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [S.ae_lower_contact] with t ht
    simp only [lowerContactWeight, ht]
    exact div_self (sub_ne_zero.mpr (ne_of_gt (hgap t)))
  have hU : (fun t => lowerContactWeight l u S.path t) =ᵐ[S.upperPush.measure]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [S.ae_upper_contact] with t ht
    simp only [lowerContactWeight, ht, sub_self, zero_div]
  rw [integral_congr_ae (ae_restrict_of_ae hL),
    integral_congr_ae (ae_restrict_of_ae hU)]
  simp only [integral_zero, sub_zero, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, S.lowerPush.measure_Icc,
    leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le), S.lower_zero,
    sub_zero]
  exact ENNReal.toReal_ofReal (by simpa only [S.lower_zero] using S.lowerPush.mono (show 0 ≤ T from zero_le))

/-- Every finite left mesh is measurable in the original sigma algebra at
its horizon. All its evaluation times lie before that horizon. -/
theorem stronglyMeasurable_signedStieltjesMeshSum_of_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (kL kU : Ω → StieltjesFunction ℝ≥0) (L : ℝ≥0 → Ω → ℝ)
    (hL : Adapted ℱ L)
    (hR : Adapted ℱ (fun t ω => kL ω t - kU ω t))
    (T : ℝ≥0) (n : ℕ) :
    StronglyMeasurable[ℱ T] (signedStieltjesMeshSum kL kU L T n) := by
  let : MeasurableSpace Ω := ℱ T
  have h : StronglyMeasurable (∑ i ∈ Finset.range n, fun ω => L (uniformTime T n i) ω *
      ((kL ω (uniformTime T n (i + 1)) - kU ω (uniformTime T n (i + 1))) -
        (kL ω (uniformTime T n i) - kU ω (uniformTime T n i)))) := by
    apply Finset.stronglyMeasurable_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (hL.stronglyAdapted.stronglyMeasurable_le (uniformTime_mem T hi'.le).2).mul
      ((hR.stronglyAdapted.stronglyMeasurable_le
        (uniformTime_mem T (Nat.succ_le_of_lt hi')).2).sub
        (hR.stronglyAdapted.stronglyMeasurable_le (uniformTime_mem T hi'.le).2))
  convert h using 1
  funext ω
  simp [signedStieltjesMeshSum, Finset.sum_apply]

/-- Recover the two actual increasing regulators from an adapted net using
strictly separated adapted walls and the actual adapted reflected path. -/
theorem stronglyAdapted_twoWall_regulators
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (z l u : Ω → C(ℝ≥0, ℝ))
    (S : ∀ ω, TwoWallSolution (z ω) (l ω) (u ω))
    (hgap : ∀ ω t, l ω t < u ω t)
    (hl : Adapted ℱ (fun t ω => l ω t))
    (hu : Adapted ℱ (fun t ω => u ω t))
    (hX : Adapted ℱ (fun t ω => (S ω).path t))
    (hnet : Adapted ℱ (fun t ω => (S ω).lowerPush t - (S ω).upperPush t)) :
    StronglyAdapted ℱ (fun t ω => (S ω).lowerPush t) ∧
    StronglyAdapted ℱ (fun t ω => (S ω).upperPush t) := by
  let L := fun t ω => lowerContactWeight (l ω) (u ω) (S ω).path t
  have hLa : Adapted ℱ L := (hu.sub hX).div (hu.sub hl)
  have hLc (ω) : Continuous (fun t => L t ω) :=
    continuous_lowerContactWeight (l ω).continuous (u ω).continuous (S ω).path.continuous (hgap ω)
  have hleft : StronglyAdapted ℱ (fun t ω => (S ω).lowerPush t) := by
    intro T
    let : MeasurableSpace Ω := ℱ T
    apply stronglyMeasurable_of_tendsto atTop
      (fun n => stronglyMeasurable_signedStieltjesMeshSum_of_adapted ℱ
        (fun ω => (S ω).lowerPush) (fun ω => (S ω).upperPush) L hLa hnet T n)
    apply tendsto_pi_nhds.mpr
    intro ω
    have h := tendsto_uniformStieltjesNetSum (S ω).lowerPush (S ω).upperPush
      (S ω).continuous_lower (S ω).continuous_upper (hLc ω).continuousOn (T := T)
    rw [twoWallSolution_lowerContactWeight_integral (S ω) (hgap ω) T] at h
    exact h
  refine ⟨hleft, ?_⟩
  have heq : (fun t ω => (S ω).upperPush t) =
      (fun t ω => (S ω).lowerPush t - ((S ω).lowerPush t - (S ω).upperPush t)) := by
    funext t ω
    ring
  rw [heq]
  exact hleft.sub hnet.stronglyAdapted

/-- Individual adaptation for the actual globally constructed reflection
solution. No probability/null-set completion assumption is required. -/
theorem stronglyAdapted_globalSolution_regulators
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (D : Ω → Reflection.GlobalData)
    (hz : Adapted ℱ (fun t ω => (D ω).input t))
    (hl : Adapted ℱ (fun t ω => (D ω).lower t))
    (hu : Adapted ℱ (fun t ω => (D ω).upper t)) :
    StronglyAdapted ℱ (fun t ω => (Reflection.globalSolution (D ω)).lowerPush t) ∧
    StronglyAdapted ℱ (fun t ω => (Reflection.globalSolution (D ω)).upperPush t) :=
  stronglyAdapted_twoWall_regulators ℱ (fun ω => (D ω).input)
    (fun ω => (D ω).lower) (fun ω => (D ω).upper) (fun ω => Reflection.globalSolution (D ω))
    (fun ω => (D ω).property.1) hl hu (Reflection.adapted_globalMap ℱ D hz hl hu)
    (Reflection.adapted_globalRegulatorNet ℱ D hz hl hu)

end InterlacingDiffusions.Stochastic
