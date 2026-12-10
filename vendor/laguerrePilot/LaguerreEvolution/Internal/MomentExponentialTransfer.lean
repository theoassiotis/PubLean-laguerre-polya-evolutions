module

public import LaguerreEvolution.Internal.OrderedNonnegativeMomentDeterminacy
public import LaguerreEvolution.Internal.LaguerreTraceMomentLimit
import Mathlib.Tactic

/-! Positive exponential-series transfer across equal, genuinely integrable
moments. This supplies one-sided exponential determinacy for finite mixtures. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators NNReal ENNReal Topology
namespace LaguerreGeneral.Internal

lemma exponential_integrable_of_equal_nonnegative_moments
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) (X : Ω → ℝ) (Y : Ξ → ℝ)
    (hXn : ∀ᵐ ω ∂P, 0 ≤ X ω) (hYn : ∀ᵐ ξ ∂Q, 0 ≤ Y ξ)
    (hXi : ∀ k : ℕ, Integrable (fun ω => X ω ^ k) P)
    (hYi : ∀ k : ℕ, Integrable (fun ξ => Y ξ ^ k) Q)
    (hm : ∀ k : ℕ, (∫ ω, X ω ^ k ∂P) = ∫ ξ, Y ξ ^ k ∂Q)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hExp : Integrable (fun ω => Real.exp (ε * X ω)) P) :
    Integrable (fun ξ => Real.exp (ε * Y ξ)) Q ∧
      (∫ ξ, Real.exp (ε * Y ξ) ∂Q) ≤ ∫ ω, Real.exp (ε * X ω) ∂P := by
  let A := fun (N : ℕ) ω => ∑ k ∈ Finset.range N, (ε ^ k / (k.factorial : ℝ)) * X ω ^ k
  let B := fun (N : ℕ) ξ => ∑ k ∈ Finset.range N, (ε ^ k / (k.factorial : ℝ)) * Y ξ ^ k
  have hAi (N : ℕ) : Integrable (A N) P :=
    integrable_finsetSum _ fun k _ => (hXi k).const_mul _
  have hBi (N : ℕ) : Integrable (B N) Q :=
    integrable_finsetSum _ fun k _ => (hYi k).const_mul _
  have hGeq (N : ℕ) : (∫ ξ, B N ξ ∂Q) = ∫ ω, A N ω ∂P := by
    rw [show B N = (fun ξ => ∑ k ∈ Finset.range N, (ε ^ k / (k.factorial : ℝ)) * Y ξ ^ k) from rfl,
      show A N = (fun ω => ∑ k ∈ Finset.range N, (ε ^ k / (k.factorial : ℝ)) * X ω ^ k) from rfl,
      integral_finsetSum _ (fun k _ => (hYi k).const_mul _),
      integral_finsetSum _ (fun k _ => (hXi k).const_mul _)]
    simp only [integral_const_mul, hm]
  have hApart (N : ℕ) : ∀ᵐ ω ∂P, A N ω ≤ Real.exp (ε * X ω) := by
    filter_upwards [hXn] with ω hx
    have hs := NormedSpace.expSeries_div_hasSum_exp (ε * X ω)
    have hle := hs.summable.sum_le_tsum (Finset.range N)
      (fun k _ => div_nonneg (pow_nonneg (mul_nonneg hε hx) _) (Nat.cast_nonneg _))
    have heq : A N ω = ∑ k ∈ Finset.range N, (ε * X ω)^k / (k.factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow]
      ring
    rw [heq]
    exact hle.trans_eq (by simpa only [Real.exp_eq_exp_ℝ] using hs.tsum_eq)
  have hBn (N : ℕ) : ∀ᵐ ξ ∂Q, 0 ≤ B N ξ := hYn.mono fun ξ hy =>
    Finset.sum_nonneg fun k _ => mul_nonneg
      (div_nonneg (pow_nonneg hε _) (Nat.cast_nonneg _)) (pow_nonneg hy _)
  have hlim : ∀ᵐ ξ ∂Q, Tendsto (fun N => B N ξ) atTop (𝓝 (Real.exp (ε * Y ξ))) :=
    Eventually.of_forall fun ξ => by
      have hh := (NormedSpace.expSeries_div_hasSum_exp (ε * Y ξ)).tendsto_sum_nat
      convert hh using 1
      · funext N
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_pow]
        ring
      · rw [Real.exp_eq_exp_ℝ]
  apply nonnegative_ae_limit_integral_bound B _ hBi hBn
    (Eventually.of_forall fun ξ => (Real.exp_pos _).le) hlim
    (∫ ω, Real.exp (ε * X ω) ∂P) (integral_nonneg fun ω => (Real.exp_pos _).le)
  intro N
  rw [hGeq]
  exact integral_mono_ae (hAi N) hExp (hApart N)

lemma symmetric_trace_power (n k : ℕ) :
    ((psum (Fin n) ℝ 1)^k).IsSymmetric := by
  intro σ
  rw [map_pow, psum_isSymmetric (Fin n) ℝ 1 σ]

lemma eval_trace_power (n k : ℕ) (x : Fin n → ℝ) :
    eval x ((psum (Fin n) ℝ 1)^k) = (∑ i, x i)^k := by
  simp [psum]

lemma trace_exponential_integrable_of_symmetric_moments
    (n : ℕ) (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (hμn : ∀ᵐ x ∂μ, 0 ≤ x) (hνn : ∀ᵐ x ∂ν, 0 ≤ x)
    (ε : ℝ) (hε : 0 < ε)
    (hExp : Integrable (fun x => Real.exp (ε * ∑ i, x i)) μ)
    (hνpow : ∀ k : ℕ, Integrable (fun x => (∑ i, x i)^k) ν)
    (hm : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, eval x p ∂μ) = ∫ x, eval x p ∂ν) :
    Integrable (fun x => Real.exp (ε * ∑ i, x i)) ν ∧
      (∫ x, Real.exp (ε * ∑ i, x i) ∂ν) ≤ ∫ x, Real.exp (ε * ∑ i, x i) ∂μ := by
  apply exponential_integrable_of_equal_nonnegative_moments μ ν (fun x => ∑ i, x i) (fun x => ∑ i, x i)
    (hμn.mono fun x hx => Finset.sum_nonneg fun i _ => hx i)
    (hνn.mono fun x hx => Finset.sum_nonneg fun i _ => hx i) _ hνpow _ ε hε.le hExp
  · intro k
    simpa only [eval_trace_power] using
      integrable_polynomial_of_exp_trace n μ hμn ε hε hExp ((psum (Fin n) ℝ 1)^k)
  · intro k
    simpa only [eval_trace_power] using hm _ (symmetric_trace_power n k)

lemma measure_eq_of_ae_orderedNonnegative_symmetric_moments_one_exp (n : ℕ)
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ orderedNonnegativeChamber n)
    (hν : ∀ᵐ x ∂ν, x ∈ orderedNonnegativeChamber n)
    (ε : ℝ) (hε : 0 < ε)
    (hμexp : Integrable (fun x => Real.exp (ε * ∑ i, x i)) μ)
    (hνpow : ∀ k : ℕ, Integrable (fun x => (∑ i, x i)^k) ν)
    (hm : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, eval x p ∂μ) = ∫ x, eval x p ∂ν) : μ = ν := by
  have hνexp := (trace_exponential_integrable_of_symmetric_moments n μ ν
    (hμ.mono fun _ h => h.2) (hν.mono fun _ h => h.2) ε hε hμexp hνpow hm).1
  exact measure_eq_of_ae_orderedNonnegative_symmetric_moments_exp n μ ν hμ hν ε ε hε hε hμexp hνexp hm

lemma map_eq_of_ae_orderedNonnegative_symmetric_moments_one_exp
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (n : ℕ) (X : Ω → Fin n → ℝ) (Y : Ξ → Fin n → ℝ)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (hXch : ∀ᵐ ω ∂P, X ω ∈ orderedNonnegativeChamber n)
    (hYch : ∀ᵐ ξ ∂Q, Y ξ ∈ orderedNonnegativeChamber n)
    (ε : ℝ) (hε : 0 < ε)
    (hXexp : Integrable (fun ω => Real.exp (ε * ∑ i, X ω i)) P)
    (hYpow : ∀ k : ℕ, Integrable (fun ξ => (∑ i, Y ξ i)^k) Q)
    (hm : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ ω, eval (X ω) p ∂P) = ∫ ξ, eval (Y ξ) p ∂Q) : P.map X = Q.map Y := by
  apply measure_eq_of_ae_orderedNonnegative_symmetric_moments_one_exp n (P.map X) (Q.map Y)
    ((ae_map_iff hX (isClosed_orderedNonnegativeChamber n).measurableSet).mpr hXch)
    ((ae_map_iff hY (isClosed_orderedNonnegativeChamber n).measurableSet).mpr hYch) ε hε
  · exact (integrable_map_measure (by fun_prop) hX).mpr hXexp
  · intro k
    exact (integrable_map_measure (by fun_prop) hY).mpr (hYpow k)
  · intro p hp
    rw [integral_map hX p.continuous_eval.aestronglyMeasurable,
      integral_map hY p.continuous_eval.aestronglyMeasurable]
    exact hm p hp

lemma orderedNonnegativeChamber_measure_eq_of_symmetric_moments_one_exp (n : ℕ)
    (μ ν : Measure (orderedNonnegativeChamber n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ε : ℝ) (hε : 0 < ε)
    (hμexp : Integrable (fun x => Real.exp (ε * ∑ i, x.val i)) μ)
    (hνpow : ∀ k : ℕ, Integrable (fun x => (∑ i, x.val i)^k) ν)
    (hm : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, eval x.val p ∂μ) = ∫ x, eval x.val p ∂ν) : μ = ν := by
  have hmap := map_eq_of_ae_orderedNonnegative_symmetric_moments_one_exp μ ν n
    Subtype.val Subtype.val measurable_subtype_coe.aemeasurable measurable_subtype_coe.aemeasurable
    (Eventually.of_forall fun x => x.property) (Eventually.of_forall fun x => x.property)
    ε hε hμexp hνpow hm
  exact (MeasurableEmbedding.subtype_coe (isClosed_orderedNonnegativeChamber n).measurableSet).map_injective hmap

end LaguerreGeneral.Internal
