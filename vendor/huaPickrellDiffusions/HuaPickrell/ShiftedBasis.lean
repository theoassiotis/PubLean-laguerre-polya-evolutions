module

public import HuaPickrell.SDE
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Tactic

/-! Deterministic time shifts of the actual common filtered Brownian basis. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace HuaPickrell
namespace BrownianBasis

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The full original filtration seen from deterministic time `r`. -/
def shiftedFiltration (D : BrownianBasis n Ω μ) (r : Time) :
    Filtration Time ‹MeasurableSpace Ω› where
  seq t := D.filtration (r + t)
  mono' := fun _ _ huv => D.filtration.mono (add_le_add le_rfl huv)
  le' t := D.filtration.le (r + t)

@[simp] theorem shiftedFiltration_apply (D : BrownianBasis n Ω μ) (r t : Time) :
    D.shiftedFiltration r t = D.filtration (r + t) := rfl

/-- Centered future Brownian coordinates, adapted to the full shifted filtration.
The construction preserves coordinate-path independence and independence of the
entire vector of future increments from the original past at time `r+t`. -/
def shift (D : BrownianBasis n Ω μ) (r : Time) : BrownianBasis n Ω μ where
  filtration := D.shiftedFiltration r
  B i t ω := D.B i (r + t) ω - D.B i r ω
  brownian i := (D.brownian i).shift r
  adapted i t := (D.adapted i (r + t)).sub
    ((D.adapted i r).mono (D.filtration.mono (le_add_of_nonneg_right (bot_le : (0 : Time) ≤ t))))
  independentPaths := by
    have hm : Measurable (fun f : Time → ℝ => fun t => f (r + t) - f r) :=
      Measurable.of_eval fun t => (measurable_pi_apply (r + t)).sub (measurable_pi_apply r)
    exact D.independentPaths.comp (fun _ f t => f (r + t) - f r) (fun _ => hm)
  incrementIndependent := by
    intro u v huv
    have he : (fun ω i => (D.B i (r + v) ω - D.B i r ω) -
        (D.B i (r + u) ω - D.B i r ω)) =
        (fun ω i => D.B i (r + v) ω - D.B i (r + u) ω) := by
      funext ω i
      ring
    rw [he]
    exact D.incrementIndependent (r + u) (r + v) (add_le_add le_rfl huv)
  coordinateIncrementIndependent := by
    intro i u v huv
    have he : (fun ω => (D.B i (r + v) ω - D.B i r ω) -
        (D.B i (r + u) ω - D.B i r ω)) =
        (fun ω => D.B i (r + v) ω - D.B i (r + u) ω) := by
      funext ω
      ring
    rw [he]
    exact D.coordinateIncrementIndependent i (r + u) (r + v) (add_le_add le_rfl huv)

@[simp] theorem shift_filtration (D : BrownianBasis n Ω μ) (r t : Time) :
    (D.shift r).filtration t = D.filtration (r + t) := rfl

@[simp] theorem shift_B (D : BrownianBasis n Ω μ) (r : Time) (i : Fin n)
    (t : Time) (ω : Ω) :
    (D.shift r).B i t ω = D.B i (r + t) ω - D.B i r ω := rfl

@[simp] theorem shift_B_zero (D : BrownianBasis n Ω μ) (r : Time) (i : Fin n) (ω : Ω) :
    (D.shift r).B i 0 ω = 0 := by simp

@[simp] theorem shift_B_sub (D : BrownianBasis n Ω μ) (r : Time) (i : Fin n)
    (u v : Time) (ω : Ω) :
    (D.shift r).B i v ω - (D.shift r).B i u ω =
      D.B i (r + v) ω - D.B i (r + u) ω := by
  simp only [shift_B]
  ring

theorem shift_B_add_base (D : BrownianBasis n Ω μ) (r : Time) (i : Fin n)
    (t : Time) (ω : Ω) :
    (D.shift r).B i t ω + D.B i r ω = D.B i (r + t) ω := by
  simp

@[simp] theorem shift_shift_filtration (D : BrownianBasis n Ω μ) (r q t : Time) :
    ((D.shift r).shift q).filtration t = D.filtration ((r + q) + t) := by
  simp [add_assoc]

@[simp] theorem shift_shift_B (D : BrownianBasis n Ω μ) (r q : Time)
    (i : Fin n) (t : Time) (ω : Ω) :
    ((D.shift r).shift q).B i t ω = (D.shift (r + q)).B i t ω := by
  simp only [shift_B, add_assoc]
  ring

end BrownianBasis
end HuaPickrell
