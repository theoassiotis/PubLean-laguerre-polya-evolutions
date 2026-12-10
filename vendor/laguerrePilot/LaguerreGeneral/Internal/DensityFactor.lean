module

public import LaguerreGeneral.Internal.EndpointWeights
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- Cross distances to non-adjacent upper coordinates; these never vanish on the closed box. -/
noncomputable def remainingCross (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ (Finset.univ.erase i.castSucc).erase i.succ,
    |y i - x j| ^ (θ - 1)

/-- Removing the two endpoint singularities in each coordinate leaves a continuous factor. -/
noncomputable def smoothDensityFactor (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  (Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1)) *
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (x j - x i) ^ (1 - 2 * θ)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (y j - y i)) *
    remainingCross n θ x y

/-- Exact factorization, with no analytic assumption or discarded boundary term. -/
lemma density_factorization (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    dixonAndersonDensityExpr n θ x y = smoothDensityFactor n θ x y *
      ∏ i : Fin n, endpointWeight θ (x i.castSucc) (x i.succ) (y i) := by
  have hpair (i : Fin n) : (∏ j : Fin (n + 1), |y i - x j| ^ (θ - 1)) =
      endpointWeight θ (x i.castSucc) (x i.succ) (y i) *
        ∏ j ∈ (Finset.univ.erase i.castSucc).erase i.succ, |y i - x j| ^ (θ - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i.castSucc)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i.castSucc) _
      (Finset.mem_erase.mpr ⟨ne_of_gt (show i.castSucc < i.succ from Fin.castSucc_lt_succ), Finset.mem_univ _⟩)]
    unfold endpointWeight
    ring
  unfold dixonAndersonDensityExpr smoothDensityFactor remainingCross
  simp_rw [hpair]
  rw [Finset.prod_mul_distrib]
  ring

lemma nonadjacent_distance_ne_zero (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (i : Fin n) (j : Fin (n + 1))
    (hj0 : j ≠ i.castSucc) (hj1 : j ≠ i.succ)
    {y : Fin n → ℝ} (hy : y ∈ interlacingRegion n x) : y i - x j ≠ 0 := by
  intro heq
  have heq' := sub_eq_zero.mp heq
  by_cases hleft : j < i.castSucc
  · have hh := hx hleft
    linarith only [hh, (hy i).1, heq']
  · have hright : i.succ < j := by
      have h0 : j.val ≠ i.val := by exact fun h => hj0 (Fin.ext h)
      have h1 : j.val ≠ i.val + 1 := by exact fun h => hj1 (Fin.ext h)
      change i.val + 1 < j.val
      have hh : ¬ j.val < i.val := hleft
      omega
    have hh := hx hright
    linarith only [hh, (hy i).2, heq']

lemma continuousOn_remainingCross (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) : ContinuousOn (remainingCross n θ x) (interlacingRegion n x) := by
  unfold remainingCross
  apply continuousOn_finsetProd
  intro i _
  apply continuousOn_finsetProd
  intro j hj
  apply ContinuousOn.rpow_const (by fun_prop)
  intro y hy
  left
  apply abs_ne_zero.mpr
  exact nonadjacent_distance_ne_zero n x hx i j
    (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1 hy

lemma continuousOn_smoothDensityFactor (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) :
    ContinuousOn (smoothDensityFactor n θ x) (interlacingRegion n x) := by
  unfold smoothDensityFactor
  apply ContinuousOn.mul
  · fun_prop
  · exact continuousOn_remainingCross n θ x hx

end LaguerreGeneral.Internal
