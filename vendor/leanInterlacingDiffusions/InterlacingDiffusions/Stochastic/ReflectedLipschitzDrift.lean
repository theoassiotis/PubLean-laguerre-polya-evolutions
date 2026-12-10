module

public import InterlacingDiffusions.Reflection.CompactSkorokhodMap
public import LaguerreEvolution.Internal.DriftPrimitiveMesh
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! Actual coefficient-dependent reflected drift on a short compact prefix.
The input is an arbitrary supplied continuous additive driver. This is the
additive-noise subcase of the Lipschitz Picard argument in arXiv:1607.07182v3,
§5.1, lines 5966–6021, and not the full state-dependent diffusion theorem.
The time primitives are supplied by the bundled LaguerreEvolution library. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped NNReal Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual ordinary drift integral, restricted to the compact horizon. -/
def reflectedDriftPrimitive {T : ℝ≥0} (b : ℝ → ℝ) (hb : Continuous b)
    (y : C(Reflection.CompactTime T, ℝ)) : C(Reflection.CompactTime T, ℝ) :=
  Reflection.compactRestrict T {
    toFun := timeIntegralPrimitive
      (fun r => b (Reflection.compactExtend y r.toNNReal))
    continuous_toFun := timeIntegralPrimitive_continuous _
      (fun s t => (hb.comp ((Reflection.compactExtend y).continuous.comp
        continuous_real_toNNReal)).intervalIntegrable s t) }

@[simp] theorem reflectedDriftPrimitive_apply {T : ℝ≥0} (b : ℝ → ℝ) (hb : Continuous b)
    (y : C(Reflection.CompactTime T, ℝ)) (s : Reflection.CompactTime T) :
    reflectedDriftPrimitive b hb y s =
      ∫ r in Ioc (0 : ℝ) (s : ℝ≥0), b (Reflection.compactExtend y r.toNNReal) := rfl

@[simp] theorem reflectedDriftPrimitive_zero {T : ℝ≥0} (b : ℝ → ℝ) (hb : Continuous b)
    (y : C(Reflection.CompactTime T, ℝ)) :
    reflectedDriftPrimitive b hb y (Reflection.compactZero T) = 0 := by
  simp [reflectedDriftPrimitive_apply, Reflection.compactZero]

/-- Integrate the drift along the argument, preserving the input initial value
and the actual strictly separated walls. -/
def reflectedDriftData {T : ℝ≥0} (d : Reflection.CompactData T)
    (b : ℝ → ℝ) (hb : Continuous b) (y : C(Reflection.CompactTime T, ℝ)) :
    Reflection.CompactData T :=
  ⟨(d.input + reflectedDriftPrimitive b hb y, (d.lower, d.upper)),
    ⟨d.property.1, by
      change d.lower _ ≤ d.input _ + reflectedDriftPrimitive b hb y _
      rw [reflectedDriftPrimitive_zero, add_zero]
      exact d.property.2.1, by
      change d.input _ + reflectedDriftPrimitive b hb y _ ≤ d.upper _
      rw [reflectedDriftPrimitive_zero, add_zero]
      exact d.property.2.2⟩⟩

/-- One actual deterministic reflected Picard successor. -/
def reflectedDriftStep {T : ℝ≥0} (d : Reflection.CompactData T)
    (b : ℝ → ℝ) (hb : Continuous b)
    (y : C(Reflection.CompactTime T, ℝ)) : C(Reflection.CompactTime T, ℝ) :=
  Reflection.compactMap (reflectedDriftData d b hb y)

/-- Uniform Lipschitz control of the actual drift primitive. -/
theorem lipschitzWith_reflectedDriftPrimitive {T : ℝ≥0} (b : ℝ → ℝ)
    (L : ℝ≥0) (hb : LipschitzWith L b) :
    LipschitzWith (L * T) (reflectedDriftPrimitive b hb.continuous (T := T)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have hi (w : C(Reflection.CompactTime T, ℝ)) :
      IntegrableOn (fun r : ℝ => b (Reflection.compactExtend w r.toNNReal))
        (Ioc (0 : ℝ) (t : ℝ≥0)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (t : ℝ≥0).coe_nonneg).mp
      ((hb.continuous.comp ((Reflection.compactExtend w).continuous.comp
        continuous_real_toNNReal)).intervalIntegrable 0 t)
  rw [Real.dist_eq, ← Real.norm_eq_abs, reflectedDriftPrimitive_apply,
    reflectedDriftPrimitive_apply, ← integral_sub (hi y) (hi z)]
  have hbound : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (t : ℝ≥0)),
      ‖b (Reflection.compactExtend y r.toNNReal) -
        b (Reflection.compactExtend z r.toNNReal)‖ ≤ (L : ℝ) * dist y z :=
    Eventually.of_forall fun r => by
      exact (hb.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa [← dist_eq_norm, Reflection.compactExtend, Reflection.compactClamp] using
          (ContinuousMap.dist_apply_le_dist ((Reflection.compactClamp T) r.toNNReal)
            (f := y) (g := z)))
        L.coe_nonneg)
  have h := norm_integral_le_of_norm_le_const hbound
  have hvol : (volume.restrict (Ioc (0 : ℝ) (t : ℝ≥0))).real univ = (t : ℝ≥0) := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (t : ℝ≥0).coe_nonneg]
  rw [hvol] at h
  calc
    _ ≤ ((L : ℝ) * dist y z) * (t : ℝ≥0) := h
    _ ≤ ((L : ℝ) * dist y z) * T :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr t.property.2) (by positivity)
    _ = (↑(L * T) : ℝ) * dist y z := by simp only [NNReal.coe_mul]; ring

/-- Safe contraction constant for reflection with fixed moving walls. -/
theorem lipschitzWith_reflectedDriftStep {T : ℝ≥0} (d : Reflection.CompactData T)
    (b : ℝ → ℝ) (L : ℝ≥0) (hb : LipschitzWith L b) :
    LipschitzWith (3 * L * T) (reflectedDriftStep d b hb.continuous) := by
  have hdata : LipschitzWith (L * T) (reflectedDriftData d b hb.continuous) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    have h := (lipschitzWith_reflectedDriftPrimitive b L hb).dist_le_mul y z
    change dist (d.input + reflectedDriftPrimitive b hb.continuous y,
        (d.lower, d.upper))
      (d.input + reflectedDriftPrimitive b hb.continuous z,
        (d.lower, d.upper)) ≤ _
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_add_left] using h
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  have h := ((Reflection.lipschitzWith_compactMap T).comp hdata).dist_le_mul y z
  change dist (reflectedDriftStep d b hb.continuous y)
    (reflectedDriftStep d b hb.continuous z) ≤ _ at h
  convert h using 1 <;> simp only [NNReal.coe_mul, NNReal.coe_ofNat] <;> ring

/-- Construct a reflected coefficient equation from the supplied input, without
assuming a fixed point or a solution. This is a short-prefix drift theorem. -/
theorem exists_reflected_lipschitz_drift_on_prefix {T : ℝ≥0}
    (d : Reflection.CompactData T) (b : ℝ → ℝ) (L : ℝ≥0)
    (hb : LipschitzWith L b) (hshort : 3 * L * T < 1) :
    ∃ x : C(Reflection.CompactTime T, ℝ),
      ∃ S : Reflection.TwoWallSolution
        (Reflection.compactExtend (d.input + reflectedDriftPrimitive b hb.continuous x))
        (Reflection.compactExtend d.lower) (Reflection.compactExtend d.upper),
        Reflection.compactRestrict T S.path = x := by
  have hc : ContractingWith (3 * L * T) (reflectedDriftStep d b hb.continuous) :=
    ⟨hshort, lipschitzWith_reflectedDriftStep d b L hb⟩
  let x := hc.fixedPoint (reflectedDriftStep d b hb.continuous)
  let S := Reflection.compactSolution (reflectedDriftData d b hb.continuous x)
  refine ⟨x, S, ?_⟩
  exact hc.fixedPoint_isFixedPt

/-- Any two actual reflected drift solutions on this short prefix have the
same path. The hypotheses here are comparisons, not existence inputs. -/
theorem reflected_lipschitz_drift_path_unique {T : ℝ≥0}
    (d : Reflection.CompactData T) (b : ℝ → ℝ) (L : ℝ≥0)
    (hb : LipschitzWith L b) (hshort : 3 * L * T < 1)
    (x y : C(Reflection.CompactTime T, ℝ))
    (S : Reflection.TwoWallSolution
      (Reflection.compactExtend (d.input + reflectedDriftPrimitive b hb.continuous x))
      (Reflection.compactExtend d.lower) (Reflection.compactExtend d.upper))
    (R : Reflection.TwoWallSolution
      (Reflection.compactExtend (d.input + reflectedDriftPrimitive b hb.continuous y))
      (Reflection.compactExtend d.lower) (Reflection.compactExtend d.upper))
    (hx : Reflection.compactRestrict T S.path = x)
    (hy : Reflection.compactRestrict T R.path = y) : x = y := by
  have hc : ContractingWith (3 * L * T) (reflectedDriftStep d b hb.continuous) :=
    ⟨hshort, lipschitzWith_reflectedDriftStep d b L hb⟩
  apply hc.fixedPoint_unique'
  · exact (Reflection.compactMap_eq_solution (reflectedDriftData d b hb.continuous x) S).trans hx
  · exact (Reflection.compactMap_eq_solution (reflectedDriftData d b hb.continuous y) R).trans hy

end InterlacingDiffusions.Stochastic
