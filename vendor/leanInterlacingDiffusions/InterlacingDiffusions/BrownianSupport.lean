module

public import InterlacingDiffusions.BrownianLink
import Mathlib.Tactic

/-! The Brownian initial link is supported almost everywhere on the coordinatewise
strict interlacing fibre. These assertions concern the initial law only. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace InterlacingDiffusions

/-- Coordinatewise strict interlacing; unlike the order interval `Set.Ioo`, every
coordinate lies strictly between its own two endpoints. -/
def strictFibre {n : ℕ} (x : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {y | ∀ i, lower x i < y i ∧ y i < upper x i}

theorem strictFibre_eq_pi {n : ℕ} (x : Fin (n + 1) → ℝ) :
    strictFibre x = Set.univ.pi (fun i => Set.Ioo (lower x i) (upper x i)) := by
  ext y
  simp [strictFibre, Set.mem_pi]

theorem measurableSet_strictFibre {n : ℕ} (x : Fin (n + 1) → ℝ) :
    MeasurableSet (strictFibre x) := by
  rw [strictFibre_eq_pi]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

theorem strictFibre_subset_fibre {n : ℕ} (x : Fin (n + 1) → ℝ) :
    strictFibre x ⊆ fibre x := by
  intro y hy
  exact ⟨fun i => (hy i).1.le, fun i => (hy i).2.le⟩

/-- Coordinate endpoint hyperplanes are Lebesgue null, including in dimension zero. -/
theorem strictFibre_ae_eq_fibre {n : ℕ} (x : Fin (n + 1) → ℝ) :
    strictFibre x =ᵐ[volume] fibre x := by
  rw [strictFibre_eq_pi, fibre, volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

theorem strictMono_of_mem_strictFibre {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {y : Fin n → ℝ} (hy : y ∈ strictFibre x) : StrictMono y := by
  intro i j hij
  exact ((hy i).2.trans_le (hx (show i.succ ≤ j.castSucc by
    change i.val + 1 ≤ j.val
    have hij' : i.val < j.val := hij
    omega))).trans (hy j).1

theorem brownianMeasure_strictFibre_compl {n : ℕ} (x : Fin (n + 1) → ℝ) :
    brownianMeasure x (strictFibre x)ᶜ = 0 := by
  apply withDensity_absolutelyContinuous _ _
  rw [Measure.restrict_congr_set (strictFibre_ae_eq_fibre x).symm]
  simp [Measure.restrict_apply, measurableSet_strictFibre]

theorem ae_mem_strictFibre_brownianMeasure {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∀ᵐ y ∂brownianMeasure x, y ∈ strictFibre x := by
  exact ae_iff.mpr (brownianMeasure_strictFibre_compl x)

theorem ae_strictMono_brownianMeasure {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) : ∀ᵐ y ∂brownianMeasure x, StrictMono y := by
  filter_upwards [ae_mem_strictFibre_brownianMeasure x] with y hy
  exact strictMono_of_mem_strictFibre hx hy

theorem brownianKernel_strictFibre_compl (n : ℕ) (x : StrictX n) :
    brownianKernel n x (strictFibre x.val)ᶜ = 0 := by
  rw [brownianKernel_apply]
  exact brownianMeasure_strictFibre_compl x.val

theorem ae_mem_strictFibre_brownianKernel (n : ℕ) (x : StrictX n) :
    ∀ᵐ y ∂brownianKernel n x, y ∈ strictFibre x.val := by
  rw [brownianKernel_apply]
  exact ae_mem_strictFibre_brownianMeasure x.val

theorem ae_strictMono_brownianKernel (n : ℕ) (x : StrictX n) :
    ∀ᵐ y ∂brownianKernel n x, StrictMono y := by
  rw [brownianKernel_apply]
  exact ae_strictMono_brownianMeasure x.property.monotone

end InterlacingDiffusions
