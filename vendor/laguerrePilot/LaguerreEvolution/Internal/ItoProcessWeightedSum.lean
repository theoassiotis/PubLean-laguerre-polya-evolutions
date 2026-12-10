module

public import LaguerreEvolution.Internal.WeightedItoSumLimit
public import LaguerreEvolution.Internal.DriftPrimitiveMesh
import Mathlib.Tactic

/-! First-order weighted sums for the actual state process, including its drift. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma bounded_ito_process_weighted_sum_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a L K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hLa : StronglyAdapted ℱ L) (hKa : StronglyAdapted ℱ K)
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (CL CK T : ℝ≥0)
    (hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (CL : ℝ))
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (CK : ℝ))
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H) :
    ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => L t ω * K t ω) T ∧
        TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
          (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)) atTop
          (fun ω => itoTerminalIsometry hB ℱ hBa hind H ω +
            ∫ r in Ioc (0 : ℝ) (T : ℝ), L r.toNNReal ω * a r.toNNReal ω) := by
  let A := fun t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω) t
  let M := fun t ω => X t ω - X 0 ω - A t ω
  obtain ⟨H, hH, hS⟩ := weightedItoSum_tendstoInMeasure hB ℱ hBa hind L K hLa hKa hLc hKc
    CL CK T hLb hKb M hXI
  refine ⟨H, hH, ?_⟩
  have hV : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
      (A (uniformItoTime T n (k + 1)) ω - A (uniformItoTime T n k) ω)) atTop
        (nhds (∫ r in Ioc (0 : ℝ) (T : ℝ), L r.toNNReal ω * a r.toNNReal ω)) := by
    filter_upwards [ha, hLc] with ω haω hLω
    exact timeIntegralPrimitive_weightedSum_tendsto _ haω _ hLω T
  have hXm (t : ℝ≥0) : StronglyMeasurable (X t) := (hXa t).mono (ℱ.le t)
  have hLm (t : ℝ≥0) : StronglyMeasurable (L t) := (hLa t).mono (ℱ.le t)
  have hFm (n : ℕ) : StronglyMeasurable (fun ω => ∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
      (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact (hLm _).mul ((hXm _).sub (hXm _))
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hFm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hSa⟩ := (hS.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hSa, hV] with ω hSω hVω
  have hsum := hSω.add (hVω.comp (hns.comp hφ).tendsto_atTop)
  have heq (n) : (∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
      (M (uniformItoTime T n (k + 1)) ω - M (uniformItoTime T n k) ω)) +
      (∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
        (A (uniformItoTime T n (k + 1)) ω - A (uniformItoTime T n k) ω)) =
      ∑ k ∈ Finset.range (n + 1), L (uniformItoTime T n k) ω *
        (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [M]
    ring
  simpa only [Function.comp_def, heq] using hsum

end LaguerreGeneral.Internal
