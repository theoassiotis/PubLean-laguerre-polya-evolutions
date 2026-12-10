module

public import LaguerreEvolution.Internal.QuadraticDriftPerturbation
public import LaguerreEvolution.Internal.VectorItoTaylorRemainder
import Mathlib.Tactic

/-! Actual finite-variation stability of weighted mixed quadratic sums. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

lemma finite_weighted_bilinear_perturbation_bound (a b m n w : ℕ → ℝ)
    (N : ℕ) (C : ℝ≥0) (hw : ∀ i < N, |w i| ≤ (C : ℝ)) :
    |∑ i ∈ Finset.range N, w i * ((a i + m i) * (b i + n i) - m i * n i)| ≤
      (C : ℝ) * (Real.sqrt (∑ i ∈ Finset.range N, a i ^ 2) * Real.sqrt (∑ i ∈ Finset.range N, b i ^ 2) +
        Real.sqrt (∑ i ∈ Finset.range N, a i ^ 2) * Real.sqrt (∑ i ∈ Finset.range N, n i ^ 2) +
        Real.sqrt (∑ i ∈ Finset.range N, m i ^ 2) * Real.sqrt (∑ i ∈ Finset.range N, b i ^ 2)) := by
  have hCS (u v : ℕ → ℝ) : (∑ i ∈ Finset.range N, |u i * v i|) ≤
      Real.sqrt (∑ i ∈ Finset.range N, u i ^ 2) * Real.sqrt (∑ i ∈ Finset.range N, v i ^ 2) := by
    simpa only [Real.sqrt_sq_eq_abs, ← abs_mul] using Real.sum_sqrt_mul_sqrt_le (Finset.range N)
      (fun i => sq_nonneg (u i)) (fun i => sq_nonneg (v i))
  calc
    _ ≤ ∑ i ∈ Finset.range N, |w i * ((a i + m i) * (b i + n i) - m i * n i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, (C : ℝ) * (|a i * b i| + |a i * n i| + |m i * b i|) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      apply mul_le_mul (hw i (Finset.mem_range.mp hi)) _ (abs_nonneg _) C.coe_nonneg
      have he : (a i + m i) * (b i + n i) - m i * n i = a i * b i + a i * n i + m i * b i := by ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = (C : ℝ) * ((∑ i ∈ Finset.range N, |a i * b i|) +
        (∑ i ∈ Finset.range N, |a i * n i|) + ∑ i ∈ Finset.range N, |m i * b i|) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hCS a b) (hCS a n)) (hCS m b)) C.coe_nonneg

lemma weighted_bilinear_perturbation_tendsto (a b m p w : ℕ → ℕ → ℝ) (N : ℕ → ℕ)
    (C : ℝ≥0) (hw : ∀ n i, i < N n → |w n i| ≤ (C : ℝ))
    (ha : Tendsto (fun n => ∑ i ∈ Finset.range (N n), a n i ^ 2) atTop (nhds 0))
    (hb : Tendsto (fun n => ∑ i ∈ Finset.range (N n), b n i ^ 2) atTop (nhds 0))
    (qm qp : ℝ)
    (hm : Tendsto (fun n => ∑ i ∈ Finset.range (N n), m n i ^ 2) atTop (nhds qm))
    (hp : Tendsto (fun n => ∑ i ∈ Finset.range (N n), p n i ^ 2) atTop (nhds qp)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (N n), w n i *
      ((a n i + m n i) * (b n i + p n i) - m n i * p n i)) atTop (nhds 0) := by
  apply squeeze_zero_norm (fun n => finite_weighted_bilinear_perturbation_bound
    (a n) (b n) (m n) (p n) (w n) (N n) C (hw n))
  have h := (((((Real.continuous_sqrt.tendsto 0).comp ha).mul
    ((Real.continuous_sqrt.tendsto 0).comp hb)).add
      (((Real.continuous_sqrt.tendsto 0).comp ha).mul
        ((Real.continuous_sqrt.tendsto qp).comp hp))).add
          (((Real.continuous_sqrt.tendsto qm).comp hm).mul
            ((Real.continuous_sqrt.tendsto 0).comp hb))).const_mul (C : ℝ)
  simpa only [Real.sqrt_zero, zero_mul, mul_zero, add_zero, Function.comp_def] using h

lemma weighted_bilinear_perturbation_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (a b m p w : ℕ → ℕ → Ω → ℝ) (N : ℕ → ℕ)
    (C : ℝ≥0) (hw : ∀ᵐ ω ∂P, ∀ n i, i < N n → |w n i ω| ≤ (C : ℝ))
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range (N n), a n i ω ^ 2) atTop (nhds 0))
    (hb : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range (N n), b n i ω ^ 2) atTop (nhds 0))
    (qm qp J : Ω → ℝ)
    (hm : TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (N n), m n i ω ^ 2) atTop qm)
    (hp : TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (N n), p n i ω ^ 2) atTop qp)
    (hQ : TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (N n), w n i ω * (m n i ω * p n i ω)) atTop J)
    (hF : ∀ n, AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.range (N n),
      w n i ω * ((a n i ω + m n i ω) * (b n i ω + p n i ω))) P) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (N n),
      w n i ω * ((a n i ω + m n i ω) * (b n i ω + p n i ω))) atTop J := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hF).mpr
  intro ns hns
  obtain ⟨φ, hφ, hma⟩ := (hm.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hpa⟩ := (hp.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hQa⟩ := (hQ.comp ((hns.comp hφ).comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  let σ := (φ ∘ ψ) ∘ χ
  have hσ : StrictMono σ := (hφ.comp hψ).comp hχ
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [ha, hb, hw, hma, hpa, hQa] with ω haω hbω hwω hmω hpω hQω
  have he := weighted_bilinear_perturbation_tendsto
    (fun n i => a (ns (σ n)) i ω) (fun n i => b (ns (σ n)) i ω)
    (fun n i => m (ns (σ n)) i ω) (fun n i => p (ns (σ n)) i ω)
    (fun n i => w (ns (σ n)) i ω) (fun n => N (ns (σ n))) C
    (fun n i hi => hwω _ i hi)
    (haω.comp (hns.comp hσ).tendsto_atTop) (hbω.comp (hns.comp hσ).tendsto_atTop)
    (qm ω) (qp ω) (hmω.comp (hψ.comp hχ).tendsto_atTop) (hpω.comp hχ.tendsto_atTop)
  have heq (n) : (∑ i ∈ Finset.range (N (ns (σ n))), w (ns (σ n)) i ω *
      ((a (ns (σ n)) i ω + m (ns (σ n)) i ω) * (b (ns (σ n)) i ω + p (ns (σ n)) i ω))) =
      (∑ i ∈ Finset.range (N (ns (σ n))), w (ns (σ n)) i ω *
        ((a (ns (σ n)) i ω + m (ns (σ n)) i ω) * (b (ns (σ n)) i ω + p (ns (σ n)) i ω) -
          m (ns (σ n)) i ω * p (ns (σ n)) i ω)) +
      ∑ i ∈ Finset.range (N (ns (σ n))), w (ns (σ n)) i ω * (m (ns (σ n)) i ω * p (ns (σ n)) i ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  change Tendsto (fun n => ∑ i ∈ Finset.range (N (ns (σ n))), w (ns (σ n)) i ω *
    (m (ns (σ n)) i ω * p (ns (σ n)) i ω)) atTop (nhds (J ω)) at hQω
  simpa only [zero_add, ← heq] using he.add hQω

end LaguerreGeneral.Internal
