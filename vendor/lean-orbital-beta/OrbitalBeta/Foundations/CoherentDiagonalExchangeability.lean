module

public import OrbitalBeta.Foundations.FiniteDiagonalExchangeability
public import OrbitalBeta.Foundations.InitialSegmentLaw

/-! Actual coherent finite-positive diagonal laws are invariant under every
coordinate swap. Finite prefix factorization supplies all finite exchangeable
laws; a sufficiently large common prefix transports each infinite swap. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Foundations
open Draft

/-- Finite initial-segment permutation invariance of a finite sequence measure
implies actual invariance under every swap of its infinite coordinates. -/
theorem sequenceLaw_map_swap_of_initial_permutations
    (ρ : Measure (ℕ → ℝ)) [IsFiniteMeasure ρ]
    (hfinite : ∀ (n : ℕ) (e : Equiv.Perm (Fin (n+1))),
      Measure.map (fun x : Fin (n+1) → ℝ => x ∘ e)
        (Measure.map (initialCoordinates n) ρ) = Measure.map (initialCoordinates n) ρ)
    (i j : ℕ) :
    Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ρ = ρ := by
  apply measure_eq_of_initialCoordinates
  intro n
  let K := max n (max i j)
  have hn : n ≤ K := Nat.le_max_left _ _
  have hi : i ≤ K := (Nat.le_max_left i j).trans (Nat.le_max_right n (max i j))
  have hj : j ≤ K := (Nat.le_max_right i j).trans (Nat.le_max_right n (max i j))
  let I : Fin (K+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  let J : Fin (K+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let e := Equiv.swap I J
  let π : (Fin (K+1) → ℝ) → (Fin (n+1) → ℝ) :=
    fun x a => x (Fin.castLE (Nat.succ_le_succ hn) a)
  have hπ : Measurable π := Measurable.of_eval fun _ => measurable_pi_apply _
  have hP : Measurable (fun x : Fin (K+1) → ℝ => x ∘ e) := by fun_prop
  have hswap : Measurable (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) := by fun_prop
  have hleft : (π ∘ (fun x : Fin (K+1) → ℝ => x ∘ e)) ∘ initialCoordinates K =
      initialCoordinates n ∘ (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) := by
    funext x a
    have hv := Fin.val_injective.swap_apply I J (Fin.castLE (Nat.succ_le_succ hn) a)
    exact congrArg x hv.symm
  have hright : π ∘ initialCoordinates K = initialCoordinates n := rfl
  have hp := congrArg (Measure.map π) (hfinite K e)
  rw [Measure.map_map hπ hP,
    Measure.map_map (hπ.comp hP) (measurable_initialCoordinates K),
    Measure.map_map hπ (measurable_initialCoordinates K), hleft, hright] at hp
  rw [Measure.map_map (measurable_initialCoordinates n) hswap]
  exact hp

end OrbitalBeta.Foundations

namespace OrbitalBeta
open Draft Foundations

/-- The actual full diagonal sequence of ANY coherent law is swap-invariant.
There is no extremality, independence, moment or limiting assumption. -/
theorem coherent_diagonalLaw_map_swap (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) (i j : ℕ) :
    Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) (diagonalLaw M) = diagonalLaw M := by
  apply sequenceLaw_map_swap_of_initial_permutations
  intro n e
  rw [← finiteOrbitalJointDiagonalLaw_rowMarginal_eq t M hM n]
  exact finiteOrbitalJointDiagonalLaw_map_perm t n (lawRowMarginals M n) e

end OrbitalBeta
