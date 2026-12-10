module

public import OrbitalBeta.Foundations.PositiveSpikeRow
public import OrbitalBeta.Foundations.WeightedTrace

/-! Exact Dixon–Anderson deletion of a single nonnegative spike.
Interlacing fixes the flat coordinates and the checked weighted deletion
trace identity fixes the remaining coordinate. Collisions are retained. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace OrbitalBeta.Foundations
open Draft

/-- The next spike amplitude. The truncation only totalizes the sampler off
the probability simplex; it is inactive for all simplex weights. -/
def positiveSpikeAmplitude (n : ℕ) (s : ℝ≥0) (w : Fin (n+2) → ℝ) : ℝ≥0 :=
  Real.toNNReal ((s : ℝ) * (1 - w 0))

theorem measurable_positiveSpikeAmplitude (n : ℕ) (s : ℝ≥0) :
    Measurable (positiveSpikeAmplitude n s) :=
  (measurable_const.mul (measurable_const.sub (measurable_pi_apply 0))).real_toNNReal

theorem coe_positiveSpikeAmplitude (n : ℕ) (s : ℝ≥0) (w : Fin (n+2) → ℝ)
    (hw : w 0 ≤ 1) :
    (positiveSpikeAmplitude n s w : ℝ) = (s : ℝ) * (1 - w 0) :=
  Real.coe_toNNReal _ (mul_nonneg s.property (sub_nonneg.mpr hw))

/-- A lower row interlacing a single-spike row is flat except at its first entry. -/
theorem interlaces_positiveSpikeRow_flat (n : ℕ) (c : ℝ) (s : ℝ≥0)
    (a : Row (n+1)) (ha : Interlaces a (positiveSpikeRow (n+1) c s)) (i : Fin n) :
    a.val i.succ = c := by
  have hlo := (ha i.succ).1
  have hhi := (ha i.succ).2
  have hnz : i.succ.castSucc ≠ (0 : Fin (n+2)) := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at this
    omega
  apply le_antisymm
  · simpa only [positiveSpikeRow, hnz, ite_false] using hhi
  · simpa only [positiveSpikeRow_succ] using hlo



theorem eq_positiveSpikeRow_of_interlaces_coefficients
    (n : ℕ) (c : ℝ) (s : ℝ≥0) (w : Fin (n+2) → ℝ)
    (hw : w 0 ≤ 1) (hsum : ∑ j, w j = 1)
    (a : Row (n+1)) (ha : Interlaces a (positiveSpikeRow (n+1) c s))
    (hc : rowCoefficients a = deletionCoefficients (positiveSpikeRow (n+1) c s) w) :
    a = positiveSpikeRow n c (positiveSpikeAmplitude n s w) := by
  have hflat := interlaces_positiveSpikeRow_flat n c s a ha
  have hsum_a : rowSum a = a.val 0 + (n : ℝ) * c := by
    unfold rowSum
    rw [Fin.sum_univ_succ]
    simp only [hflat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrest : ∑ j : Fin (n+1), w j.succ = 1 - w 0 := by
    rw [Fin.sum_univ_succ] at hsum
    linarith
  have htrace : ∑ j, w j * (positiveSpikeRow (n+1) c s).val j = c + w 0 * (s : ℝ) := by
    rw [Fin.sum_univ_succ]
    simp only [positiveSpikeRow_zero, positiveSpikeRow_succ]
    rw [← Finset.sum_mul, hrest]
    ring
  have h := rowSum_sub_eq_weighted_trace (positiveSpikeRow (n+1) c s) a w hsum hc
  rw [rowSum_positiveSpikeRow, hsum_a, htrace] at h
  have hfirst : a.val 0 = c + (s : ℝ) * (1 - w 0) := by
    push_cast at h
    nlinarith only [h]
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [positiveSpikeRow_zero, coe_positiveSpikeAmplitude n s w hw]
    exact hfirst
  · rw [hflat, positiveSpikeRow_succ]

/-- Exact pointwise weighted-root sampler on the positive simplex. -/
theorem weightedRoot_positiveSpikeRow
    (n : ℕ) (c : ℝ) (s : ℝ≥0) (w : positiveWeightSimplex (n+2)) :
    weightedRoot (n+1) (OrbitalBeta.weightedRootExistence (n+1))
      (positiveSpikeRow (n+1) c s, w) =
        positiveSpikeRow n c (positiveSpikeAmplitude n s w.val) := by
  have hw : w.val 0 ≤ 1 := by
    rw [← w.property.2]
    exact Finset.single_le_sum (fun j _ => (w.property.1 j).le) (Finset.mem_univ 0)
  exact eq_positiveSpikeRow_of_interlaces_coefficients n c s w.val hw w.property.2 _
    (weightedRoot_interlaces _ _ _) (weightedRoot_coefficients _ _ _)

/-- Exact deletion polynomial on a single-spike upper row. The repeated
background root has multiplicity n, including when the spike itself vanishes. -/
theorem deletionPolynomial_positiveSpikeRow
    (n : ℕ) (c : ℝ) (s : ℝ≥0) (w : Fin (n+2) → ℝ)
    (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1) :
    deletionPolynomial (positiveSpikeRow (n+1) c s) w =
      (Polynomial.X - Polynomial.C c)^n *
        (Polynomial.X - Polynomial.C (c + (s : ℝ) * (1 - w 0))) := by
  let W : positiveWeightSimplex (n+2) := ⟨w, hw, hsum⟩
  have hp : rowPolynomial (weightedRoot (n+1) (OrbitalBeta.weightedRootExistence (n+1))
      (positiveSpikeRow (n+1) c s, W)) =
      deletionPolynomial (positiveSpikeRow (n+1) c s) w := by
    apply Polynomial.ext
    intro k
    exact congrFun (weightedRoot_coefficients (n+1) (OrbitalBeta.weightedRootExistence (n+1))
      (positiveSpikeRow (n+1) c s, W)) k
  rw [weightedRoot_positiveSpikeRow, rowPolynomial_positiveSpikeRow] at hp
  have hw0 : w 0 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ 0)
  rw [coe_positiveSpikeAmplitude n s w hw0] at hp
  exact hp.symm

/-- The actual constructed Dixon–Anderson kernel deletes a single spike by
multiplying its amplitude by `1-w 0`. This holds for both parameter regimes. -/
theorem dixonAnderson_positiveSpikeRow (θ : Theta) (n : ℕ) (c : ℝ) (s : ℝ≥0) :
    OrbitalBeta.dixonAnderson θ n (positiveSpikeRow (n+1) c s) =
      Measure.map (fun w => positiveSpikeRow n c (positiveSpikeAmplitude n s w))
        (weightLaw (n+2) θ) := by
  have hm : Measurable (fun w => positiveSpikeRow n c (positiveSpikeAmplitude n s w)) :=
    (continuous_positiveSpikeRow n c).measurable.comp (measurable_positiveSpikeAmplitude n s)
  rw [← weightSimplexLaw_map (Nat.succ_pos (n+1)) θ, Measure.map_map hm measurable_subtype_coe]
  change Measure.map (fun w : positiveWeightSimplex (n+2) =>
      weightedRoot (n+1) (OrbitalBeta.weightedRootExistence (n+1))
        (positiveSpikeRow (n+1) c s, w)) (weightSimplexLaw (Nat.succ_pos (n+1)) θ :
          Measure (positiveWeightSimplex (n+2))) = _
  congr 1
  funext w
  exact weightedRoot_positiveSpikeRow n c s w

/-- The positive-finite-theta Dirichlet formulation of the single-spike link. -/
theorem dixonAnderson_finite_positiveSpikeRow (t : PositiveTheta) (n : ℕ) (c : ℝ) (s : ℝ≥0) :
    OrbitalBeta.dixonAnderson (.finite t) n (positiveSpikeRow (n+1) c s) =
      Measure.map (fun w => positiveSpikeRow n c (positiveSpikeAmplitude n s w))
        (dirichletWeights (n+2) t) :=
  dixonAnderson_positiveSpikeRow (.finite t) n c s

end OrbitalBeta.Foundations
