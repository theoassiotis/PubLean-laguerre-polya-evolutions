import GLNSpde.Finite.ParticleIto
import ISDE.Characteristic.FiniteSmoothedMassIto

/-! The finite GL smoothed-mass algebra. The ISDE pair cancellation
applies with the same scaled particles. Only the rank-normalized
immigration contribution is removed. -/

noncomputable section
open Finset
open scoped BigOperators

namespace GLNSpde
open Draft ISDE.Finite

/-- Exact GL drift of the edge-scaled regularized logarithmic mass. -/
def glFiniteSmoothedMassDrift (θ ε A : ℝ) : ℝ := θ / 2 * A - A ^ 2 / (2 * ε)

theorem isde_finiteDrift_eq_gl_add_immigration (θ : ℝ) {N : ℕ} (z : WPlus N) (i : Fin N) :
    ISDE.finiteDrift (-θ) i z =
      glFiniteDrift θ z.val i + 1 / (2 * (N : ℝ)) := by
  have hsum : (∑ j, ISDE.interaction z.val i j) =
      ∑ j ∈ Finset.univ.erase i, z.val i * z.val j / (z.val i - z.val j) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ISDE.interaction, ite_true, add_zero]
    exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
  unfold ISDE.finiteDrift glFiniteDrift finiteInteraction
  rw [hsum]
  simp only [add_zero]
  ring

/-- The interaction and second-derivative contributions combine into
the negative square with no finite-rank error in the GL case. -/
theorem sum_glFiniteSmoothedMass_ito_drift (θ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 0 < N) (z : WPlus N) (hDistinct : Function.Injective z.val) :
    (∑ i, (ε / (ε + z.val i) * glFiniteDrift θ z.val i -
      ε * z.val i ^ 2 / (2 * (ε + z.val i)^2))) =
      glFiniteSmoothedMassDrift θ ε (finiteSmoothedMassTail ε z.val) := by
  let A := finiteSmoothedMassTail ε z.val
  have hW (i : Fin N) : ε / (ε + z.val i) =
      1 - finiteSmoothedMassCoefficient ε z.val i / ε := by
    unfold finiteSmoothedMassCoefficient
    field_simp [hε.ne', (add_pos_of_pos_of_nonneg hε (z.property.2 i)).ne']
    ring
  have hI : (∑ i, ε / (ε + z.val i) * (1 / (2 * (N : ℝ)))) =
      1 / 2 - A / (2 * (N : ℝ) * ε) := by
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [hW, ← sum_mul, sum_sub_distrib, ← sum_div, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change ((N : ℝ) - A / ε) * (1 / (2 * (N : ℝ))) =
      1 / 2 - A / (2 * (N : ℝ) * ε)
    field_simp [hε.ne', hNR]
  have h := sum_finiteSmoothedMass_ito_drift (-θ) hε hN z hDistinct
  simp only [isde_finiteDrift_eq_gl_add_immigration, mul_add, add_sub_assoc,
    show ∀ x y z : ℝ, x + (y - z) = (x - z) + y from fun _ _ _ => by ring,
    sum_add_distrib, hI, finiteSmoothedMassDrift] at h
  change _ = θ / 2 * A - A ^ 2 / (2 * ε)
  linarith only [h]

end GLNSpde
