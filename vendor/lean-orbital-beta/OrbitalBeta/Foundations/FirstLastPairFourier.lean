module

public import OrbitalBeta.Foundations.FiniteDiagonalExchangeability
public import OrbitalBeta.Foundations.JointDiagonalProjection
public import OrbitalBeta.Foundations.LastTwoDiagonalFourier

/-! Exact exchangeability transport from the first two retained diagonals to
the last two diagonals of the actual finite orbital law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

lemma finitePrefixDiagonalLaw_map_perm (t : PositiveTheta) (k : ℕ) (b : Row (k+1))
    (e : Equiv.Perm (Fin (k+1))) :
    ((orbitalBetaPrefix (.finite t) k b).map (prefixDiagonalVector k)).map
      (fun x : Fin (k+1) → ℝ => x ∘ e) =
        (orbitalBetaPrefix (.finite t) k b).map (prefixDiagonalVector k) := by
  have h := OrbitalBeta.finiteOrbitalJointDiagonalLaw_map_perm t k
    (Measure.dirac b).toProbabilityMeasure e
  simpa only [finiteOrbitalJointDiagonalLaw, Measure.coe_toProbabilityMeasure,
    orbitalBetaPrefixMeasure_dirac] using h

lemma integral_firstPair_eq_lastTwo (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) (s u : ℝ) :
    (∫ p, Complex.exp ((s : ℂ)*(prefixDiagonal (n+1) 0 p : ℂ)*Complex.I +
      (u : ℂ)*(prefixDiagonal (n+1) 1 p : ℂ)*Complex.I)
      ∂orbitalBetaPrefix (.finite t) (n+1) b) = lastTwoDiagonalFourier t n b u s := by
  let f : (Fin (n+2) → ℝ) → ℂ := fun x =>
    Complex.exp ((s : ℂ)*(x 0 : ℂ)*Complex.I + (u : ℂ)*(x 1 : ℂ)*Complex.I)
  have hf : Measurable f := by fun_prop
  have hp : Measurable (fun x : Fin (n+2) → ℝ => x ∘ Fin.revPerm) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have h := congrArg (fun μ : Measure (Fin (n+2) → ℝ) => ∫ x, f x ∂μ)
    (finitePrefixDiagonalLaw_map_perm t (n+1) b Fin.revPerm)
  rw [integral_map hp.aemeasurable hf.aestronglyMeasurable] at h
  have hg : AEStronglyMeasurable
      (fun x : Fin (n+2) → ℝ => f (x ∘ Fin.revPerm))
      ((orbitalBetaPrefix (.finite t) (n+1) b).map (prefixDiagonalVector (n+1))) :=
    (hf.comp hp).aestronglyMeasurable
  rw [integral_map (measurable_prefixDiagonalVector (n+1)).aemeasurable hg,
    integral_map (measurable_prefixDiagonalVector (n+1)).aemeasurable hf.aestronglyMeasurable] at h
  refine h.symm.trans ?_
  unfold lastTwoDiagonalFourier
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [f, Function.comp_apply, prefixDiagonalVector, lastTwoDiagonalIntegrand]
    have h0 : Fin.rev (0 : Fin (n+2)) = Fin.last (n+1) := by ext; simp
    have h1 : Fin.rev (1 : Fin (n+2)) = (Fin.last n).castSucc := by ext; simp
    rw [Fin.revPerm_apply, Fin.revPerm_apply, h0, h1]
    congr 1
    ring

/-- Exact source-rank shift and permutation identity, including the smallest
valid pair rank. No asymptotic or independence premise is used. -/
theorem orbitalPrefixJointFourier_pair_eq_lastTwo (t : PositiveTheta) (a : Draft.Array)
    (n : ℕ) (z : Fin 2 → ℝ) :
    OrbitalBeta.orbitalPrefixJointFourier t a 1 (n+1) z =
      lastTwoDiagonalFourier t n (a (n+1)) (z 1) (z 0) := by
  have hc : Continuous (fun p : OrbitalPrefix 2 =>
      Complex.exp ((∑ i : Fin 2, (z i : ℂ)*(prefixDiagonal 1 i p : ℂ))*Complex.I)) := by
    apply Complex.continuous_exp.comp
    apply Continuous.mul_const
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_prefixDiagonal 1 i))
  rw [OrbitalBeta.orbitalPrefixJointFourier_eq_integral,
    orbitalPrefixAt_eq_map_projection t a 1 (n+1) (by omega),
    integral_map (measurable_prefixProjection 1 (n+1) (by omega)).aemeasurable hc.aestronglyMeasurable]
  calc
    _ = ∫ p, Complex.exp ((z 0 : ℂ)*(prefixDiagonal (n+1) 0 p : ℂ)*Complex.I +
        (z 1 : ℂ)*(prefixDiagonal (n+1) 1 p : ℂ)*Complex.I)
        ∂orbitalBetaPrefix (.finite t) (n+1) (a (n+1)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        change Complex.exp ((∑ i : Fin 2, (z i : ℂ)*
          (prefixDiagonal 1 i (prefixProjection 1 (n+1) (by omega) p) : ℂ))*Complex.I) = _
        simp only [Fin.sum_univ_two, prefixDiagonal_prefixProjection]
        congr 1
        have h0 : Fin.castLE (Nat.succ_le_succ (show 1 ≤ n+1 by omega)) (0 : Fin 2) =
            (0 : Fin (n+2)) := rfl
        have h1 : Fin.castLE (Nat.succ_le_succ (show 1 ≤ n+1 by omega)) (1 : Fin 2) =
            (1 : Fin (n+2)) := rfl
        rw [h0, h1]
        ring
    _ = _ := integral_firstPair_eq_lastTwo t n (a (n+1)) (z 0) (z 1)

end OrbitalBeta.Foundations
