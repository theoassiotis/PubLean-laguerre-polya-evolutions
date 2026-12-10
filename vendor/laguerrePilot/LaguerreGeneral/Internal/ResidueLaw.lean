module

public import LaguerreGeneral.Internal.ResidueDensity
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- The explicit simplex density measure; normalization is proved separately. -/
noncomputable def simplexMeasureExpr (n : ℕ) (θ : ℝ) : Measure (Fin n → ℝ) :=
  (volume.restrict (openWeightSimplex n)).withDensity
    (fun u => ENNReal.ofReal (simplexDensityExpr n θ u))

lemma measurable_simplexDensityExpr (n : ℕ) (θ : ℝ) :
    Measurable (simplexDensityExpr n θ) := by
  unfold simplexDensityExpr
  fun_prop

lemma continuous_residueJacobianMatrix (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Continuous (fun y => residueJacobianMatrix n x y) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  change Continuous (fun y => partialExpr n i (fun z => residueWeightExpr n x z j.castSucc) y)
  simp_rw [partial_residueWeightExpr]
  fun_prop

/-- Density weighting commutes with pushforward when the weight is pulled back
from the target; no invertibility assumption is needed. -/
lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (g : β → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    Measure.map f (μ.withDensity (g ∘ f)) = (Measure.map f μ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

/-- The actual Dixon–Anderson measure pushes forward to the explicit symmetric
Dirichlet density measure under the literal residue chart. -/
lemma dixonAnderson_map_residueChart (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) :
    Measure.map (residueChart n x) (dixonAndersonMeasureExpr n θ x) =
      simplexMeasureExpr n θ := by
  let J : (Fin n → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal |(residueJacobianMatrix n x y).det|
  let H : (Fin n → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (simplexDensityExpr n θ u)
  have hJ : Measurable J := (continuous_residueJacobianMatrix n x).matrix_det.abs.measurable.ennreal_ofReal
  have hH : Measurable H := (measurable_simplexDensityExpr n θ).ennreal_ofReal
  have hc : Measurable (residueChart n x) := (continuous_residueChart n x).measurable
  have hbase : dixonAndersonMeasureExpr n θ x =
      ((volume.restrict (strictInterlacingSet n x)).withDensity J).withDensity (H ∘ residueChart n x) := by
    unfold dixonAndersonMeasureExpr
    rw [← Measure.restrict_congr_set (strictInterlacingSet_ae_eq_interlacingRegion n x),
      ← withDensity_mul _ hJ (hH.comp hc)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (isOpen_strictInterlacingSet n x).measurableSet] with y hy
    dsimp only [Pi.mul_apply, Function.comp_apply, J, H]
    rw [density_eq_simplexDensity_mul_abs_det n θ x hx y hy,
      ENNReal.ofReal_mul' (abs_nonneg _), mul_comm]
  rw [hbase, map_withDensity_comp _ _ _ hc hH]
  change (Measure.map (residueChart n x)
    ((volume.restrict (strictInterlacingSet n x)).withDensity
      (fun y => ENNReal.ofReal |(residueJacobianMatrix n x y).det|))).withDensity H = _
  rw [residueChart_map_jacobian n x hx]
  rfl

end LaguerreGeneral.Internal
