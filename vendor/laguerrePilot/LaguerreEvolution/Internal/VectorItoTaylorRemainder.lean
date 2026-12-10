module

public import LaguerreEvolution.Internal.VectorTaylorMeshPath
public import LaguerreEvolution.Internal.BoundedItoWeightedQuadratic
public import LaguerreEvolution.Internal.QuadraticDriftPerturbation
import Mathlib.Tactic

/-! Actual Taylor-remainder convergence for finite vectors of bounded Itô
processes with locally integrable drift. No independence between coordinates
is needed for this remainder result. The full vector Itô identity is separate. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

lemma finite_sum_tendstoInMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ι)
    (F : ι → ℕ → Ω → ℝ) (G : ι → Ω → ℝ)
    (hFm : ∀ i ∈ s, ∀ n, AEStronglyMeasurable (F i n) P)
    (hF : ∀ i ∈ s, TendstoInMeasure P (F i) atTop (G i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, F i n ω) atTop (fun ω => ∑ i ∈ s, G i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Filter.Eventually.of_forall fun _ => tendsto_const_nhds) :
          TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop (fun _ => 0))
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hFm j (Finset.mem_insert_of_mem hj))
      (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      Finset.aestronglyMeasurable_fun_sum _ (fun j hj => hFm j hj n))).mpr
    intro ns hns
    obtain ⟨φ, hφ, hia⟩ := ((hF i (Finset.mem_insert_self i s)).comp hns.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ψ, hψ, hsa⟩ := (hs.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    filter_upwards [hia, hsa] with ω hiω hsω
    simpa only [Finset.sum_insert hi, Function.comp_def] using
      (hiω.comp hψ.tendsto_atTop).add hsω

set_option backward.isDefEq.respectTransparency false in
lemma bounded_ito_process_quadratic_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (T : ℝ≥0) :
    TendstoInMeasure P (fun n => brownianQuadraticSum X (uniformItoTime T n) (n + 1)) atTop
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω ^ 2) := by
  let A := fun t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω) t
  let M := fun t ω => X t ω - X 0 ω - A t ω
  have hQ := bounded_ito_quadratic_variation_of_terminal hB ℱ hBa hind K hKa hKc C hKb M hXI T
  have hQA : ∀ᵐ ω ∂P, Tendsto (fun n =>
      brownianQuadraticSum A (uniformItoTime T n) (n + 1) ω) atTop (nhds 0) :=
    ha.mono fun ω h => timeIntegralPrimitive_uniform_quadratic_tendsto _ h T
  have hXm (t) : StronglyMeasurable (X t) := (hXa t).mono (ℱ.le t)
  have hQm (n : ℕ) : StronglyMeasurable
      (fun ω => brownianQuadraticSum X (uniformItoTime T n) (n + 1) ω) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    exact ((hXm _).sub (hXm _)).pow 2
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hQm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hQa⟩ := (hQ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hQa, hQA] with ω hQω hAω
  let da := fun n i => A (uniformItoTime T (ns (φ n)) (i + 1)) ω -
    A (uniformItoTime T (ns (φ n)) i) ω
  let dm := fun n i => M (uniformItoTime T (ns (φ n)) (i + 1)) ω -
    M (uniformItoTime T (ns (φ n)) i) ω
  have hdx (n i) : X (uniformItoTime T (ns (φ n)) (i + 1)) ω -
      X (uniformItoTime T (ns (φ n)) i) ω = da n i + dm n i := by
    dsimp only [da, dm, M]
    ring
  have h := quadratic_perturbation_tendsto da dm (fun n => ns (φ n) + 1)
    (hAω.comp (hns.comp hφ).tendsto_atTop) _ hQω
  simpa only [brownianQuadraticSum, hdx] using h

lemma vector_taylor_remainder_tendstoInMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ι → ℝ) (hXm : ∀ t, StronglyMeasurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : ℝ≥0) (q : Ω → ℝ)
    (hQ : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1), ∑ i,
      (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2) atTop q) :
    TendstoInMeasure P (fun n ω => vectorTaylorSum f
      (fun k => X (uniformItoTime T n k) ω) (n + 1)) atTop (fun _ => 0) := by
  have hm (n : ℕ) : StronglyMeasurable (fun ω => vectorTaylorSum f
      (fun k => X (uniformItoTime T n k) ω) (n + 1)) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact (vectorTaylorRemainder_continuous f hf).comp_stronglyMeasurable
      ((hXm _).prodMk (hXm _))
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hQa⟩ := (hQ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hQa, hXc] with ω hQω hc
  exact vector_taylor_uniform_mesh_tendsto_of_quadratic_tendsto f hf X T ω hc
    (ns ∘ φ) (hns.comp hφ).tendsto_atTop (q ω) hQω

set_option backward.isDefEq.respectTransparency false in
lemma bounded_vector_ito_taylor_remainder_tendsto {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : ℝ≥0) :
    TendstoInMeasure P (fun n ω => vectorTaylorSum f
      (fun k => X (uniformItoTime T n k) ω) (n + 1)) atTop (fun _ => 0) := by
  classical
  have hXm (t) : StronglyMeasurable (X t) := (hXa t).mono (ℱ.le t)
  have hXi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) :=
    fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t)
  let Q := fun i n ω => brownianQuadraticSum (fun t ω => X t ω i)
    (uniformItoTime T n) (n + 1) ω
  let Z := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω i ^ 2
  have hQi (i) : TendstoInMeasure P (Q i) atTop (Z i) :=
    bounded_ito_process_quadratic_tendsto (hB i) ℱ (hBa i) (hind i)
      (fun t ω => X t ω i) (fun t ω => a t ω i) (fun t ω => K t ω i)
      (hXi i) (ha i) (hKa i) (hKc i) (C i) (hKb i) (hXI i) T
  have hQm (i n) : AEStronglyMeasurable (Q i n) P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact (((continuous_apply i).comp_stronglyMeasurable (hXm _)).sub
      ((continuous_apply i).comp_stronglyMeasurable (hXm _))).pow 2
  have hQ := finite_sum_tendstoInMeasure Finset.univ Q Z (fun i _ n => hQm i n) (fun i _ => hQi i)
  apply vector_taylor_remainder_tendstoInMeasure X hXm hXc f hf T (fun ω => ∑ i, Z i ω)
  have he : (fun n ω => ∑ i, Q i n ω) = (fun n ω => ∑ k ∈ Finset.range (n + 1), ∑ i,
      (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2) := by
    funext n ω
    exact Finset.sum_comm
  rw [he] at hQ
  exact hQ

end LaguerreGeneral.Internal
