module

public import LaguerreGeneral.Internal.ResidueDeterminant
public import LaguerreGeneral.Internal.ResidueChangeOfVariables
public import LaguerreGeneral.Internal.KernelBasics
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- The literal symmetric Dirichlet density in ordinary n simplex coordinates.
No normalization or probability property is built into this definition. -/
noncomputable def simplexDensityExpr (n : ℕ) (θ : ℝ) (u : Fin n → ℝ) : ℝ :=
  (Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1)) *
    (∏ i, (u i) ^ (θ - 1)) * (1 - ∑ i, u i) ^ (θ - 1)

lemma vandermonde_rpow_product (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x) (p : ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (x j - x i) ^ p) =
      (vandermondeFactor n x) ^ p := by
  have hinner (i : Fin n) :
      (∏ j ∈ Finset.univ.filter (fun j => i < j), (x j - x i) ^ p) =
        (∏ j ∈ Finset.univ.filter (fun j => i < j), (x j - x i)) ^ p :=
    Real.finsetProd_rpow _ _ (fun j hj => (sub_pos.mpr (hx (Finset.mem_filter.mp hj).2)).le) p
  simp_rw [hinner]
  exact Real.finsetProd_rpow _ _ (fun i _ =>
    Finset.prod_nonneg (fun j hj => (sub_pos.mpr (hx (Finset.mem_filter.mp hj).2)).le)) p

lemma residueWeightExpr_eq_abs_div (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) (j : Fin (n + 1)) :
    residueWeightExpr n x y j = (∏ i : Fin n, |y i - x j|) / |nodeDenominatorExpr n x j| := by
  have h := (abs_of_pos (residueWeightExpr_pos n x hx y hy j)).symm
  rw [residueWeightExpr_eq_prod, abs_div, Finset.abs_prod] at h
  simp_rw [abs_sub_comm (x j)] at h
  simpa only [residueWeightExpr_eq_prod, nodeDenominatorExpr] using h

lemma prod_residueWeightExpr (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) :
    (∏ j, residueWeightExpr n x y j) =
      (∏ i : Fin n, ∏ j : Fin (n + 1), |y i - x j|) / (vandermondeFactor (n + 1) x) ^ 2 := by
  simp_rw [residueWeightExpr_eq_abs_div n x hx y hy]
  rw [Finset.prod_div_distrib, prod_abs_nodeDenominatorExpr n x hx, Finset.prod_comm]

lemma prod_residueWeightExpr_rpow (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) (p : ℝ) :
    (∏ j, (residueWeightExpr n x y j) ^ p) =
      (∏ i : Fin n, ∏ j : Fin (n + 1), |y i - x j| ^ p) /
        (vandermondeFactor (n + 1) x) ^ (2 * p) := by
  rw [Real.finsetProd_rpow _ _ (fun j _ => (residueWeightExpr_pos n x hx y hy j).le) p,
    prod_residueWeightExpr n x hx y hy,
    Real.div_rpow (Finset.prod_nonneg (fun i _ =>
      Finset.prod_nonneg (fun j _ => abs_nonneg _))) (sq_nonneg _) p,
    ← Real.rpow_natCast_mul (vandermondeFactor_pos (n + 1) x hx).le 2 p]
  congr 1
  rw [← Real.finsetProd_rpow _ _ (fun i _ =>
    Finset.prod_nonneg (fun j _ => abs_nonneg _)) p]
  apply Finset.prod_congr rfl
  intro i _
  exact (Real.finsetProd_rpow _ _ (fun j _ => abs_nonneg _) p).symm

lemma simplexDensityExpr_residueChart (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) :
    simplexDensityExpr n θ (residueChart n x y) =
      (Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1)) *
        ∏ j, (residueWeightExpr n x y j) ^ (θ - 1) := by
  have hsum := residueWeightExpr_sum n x hx y
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : 1 - ∑ i : Fin n, residueWeightExpr n x y i.castSucc =
      residueWeightExpr n x y (Fin.last n) := by linarith only [hsum]
  unfold simplexDensityExpr residueChart
  rw [hlast, Fin.prod_univ_castSucc]
  ring

/-- Equation (6) on the strict chamber is the simplex density multiplied by the
actual absolute Jacobian. This identity does not assume the simplex integral. -/
lemma density_eq_simplexDensity_mul_abs_det (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) :
    dixonAndersonDensityExpr n θ x y = simplexDensityExpr n θ (residueChart n x y) *
      |(residueJacobianMatrix n x y).det| := by
  rw [simplexDensityExpr_residueChart n θ x hx y,
    prod_residueWeightExpr_rpow n x hx y hy, abs_det_residueJacobianMatrix n x hx y hy]
  unfold dixonAndersonDensityExpr
  rw [vandermonde_rpow_product (n + 1) x hx (1 - 2 * θ)]
  change _ * (vandermondeFactor (n + 1) x) ^ (1 - 2 * θ) * vandermondeFactor n y * _ = _
  have hpow : (vandermondeFactor (n + 1) x) ^ (1 - 2 * θ) =
      1 / ((vandermondeFactor (n + 1) x) ^ (2 * (θ - 1)) * vandermondeFactor (n + 1) x) := by
    have hmul : (vandermondeFactor (n + 1) x) ^ (2 * (θ - 1)) *
        vandermondeFactor (n + 1) x = (vandermondeFactor (n + 1) x) ^ (2 * (θ - 1) + 1) := by
      calc
        _ = (vandermondeFactor (n + 1) x) ^ (2 * (θ - 1)) *
            (vandermondeFactor (n + 1) x) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := (Real.rpow_add (vandermondeFactor_pos (n + 1) x hx) _ _).symm
    rw [hmul, one_div, ← Real.rpow_neg (vandermondeFactor_pos (n + 1) x hx).le]
    congr 1
    ring
  rw [hpow]
  ring

/-- The open interlacing box as a finite product of ordinary open intervals. -/
lemma strictInterlacingSet_eq_pi (n : ℕ) (x : Fin (n + 1) → ℝ) :
    strictInterlacingSet n x = Set.pi Set.univ
      (fun i : Fin n => Set.Ioo (x i.castSucc) (x i.succ)) := by
  ext y
  simp only [strictInterlacingSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    forall_const, Set.mem_Ioo]

/-- Passing from the closed source box to its strict interior discards only a
Lebesgue null set, even when endpoint factors of the density are singular. -/
lemma strictInterlacingSet_ae_eq_interlacingRegion (n : ℕ) (x : Fin (n + 1) → ℝ) :
    strictInterlacingSet n x =ᵐ[volume] interlacingRegion n x := by
  rw [strictInterlacingSet_eq_pi, interlacingRegion_eq_pi, volume_pi]
  exact Measure.pi_Ioo_ae_eq_pi_Icc

/-- Exact reduction of the literal source kernel mass to the simplex integral.
The simplex integral is not assumed to have mass one. -/
lemma dixonAnderson_mass_eq_simplex_integral (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    dixonAndersonMeasureExpr n θ x Set.univ =
      ∫⁻ u in openWeightSimplex n, ENNReal.ofReal (simplexDensityExpr n θ u) := by
  unfold dixonAndersonMeasureExpr
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← Measure.restrict_congr_set (strictInterlacingSet_ae_eq_interlacingRegion n x),
    residueChart_lintegral_substitution n x hx]
  apply setLIntegral_congr_fun (isOpen_strictInterlacingSet n x).measurableSet
  intro y hy
  dsimp only
  rw [density_eq_simplexDensity_mul_abs_det n θ x hx y hy,
    ENNReal.ofReal_mul' (abs_nonneg _), mul_comm]

end LaguerreGeneral.Internal
