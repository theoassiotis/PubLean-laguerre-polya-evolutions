module

public import LaguerrePolyaEvolutions.MartingaleMeshConvergence
public import LaguerreEvolution.Internal.VectorItoTaylorRemainder

/-! The finite-vector Taylor remainder for bounded stopped martingale-problem
data. The limiting diagonal brackets are obtained from the original-filtration
compensated squares. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft LaguerreGeneral.Internal

/-- The squared increments of a path with Lipschitz constant `L` sum to zero in
the limit. This includes the bounded stopped drift primitive. -/
theorem lipschitz_quadratic_mesh_tendsto_zero {Ω : Type} (A : Process Ω ℝ)
    (T : Time) (ω : Ω) {L : ℝ} (hA : ∀ s t : Time,
      |A t ω - A s ω| ≤ L * |(t : ℝ) - (s : ℝ)|) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1),
      (A (uniformItoTime T n (j + 1)) ω - A (uniformItoTime T n j) ω) ^ 2) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => (L * (T : ℝ)) ^ 2 / (n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv ?_ ?_
  · intro n
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  · intro n
    calc
      _ ≤ ∑ _j ∈ Finset.range (n + 1), (L * (T : ℝ) / (n + 1)) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have h := hA (uniformItoTime T n j) (uniformItoTime T n (j + 1))
        have ht : (uniformItoTime T n (j + 1) : ℝ) - (uniformItoTime T n j : ℝ) =
            (T : ℝ) / (n + 1) := by rw [uniformItoTime_next]; ring
        rw [ht, abs_of_nonneg (show 0 ≤ (T : ℝ) / (n + 1) by positivity), ← mul_div_assoc] at h
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp

/-- A bounded finite-variation drift has no diagonal quadratic variation on
the uniform mesh. -/
theorem martingale_with_lipschitz_drift_quadratic_mesh_tendstoInMeasure
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {X M A B : Process Ω ℝ} (hM : Martingale M F P)
    (hB : Martingale (fun t => M t * M t - B t) F P) (T : Time)
    (hXa : StronglyAdapted F X) (hX : ∀ t ω, X t ω = X 0 ω + M t ω + A t ω)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) {C D L K : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hMbd : ∀ t, ∀ᵐ ω ∂P, |M t ω| ≤ C) (hBbd : ∀ t, ∀ᵐ ω ∂P, |B t ω| ≤ D)
    (hLip : ∀ s t : Time, ∀ᵐ ω ∂P, |B t ω - B s ω| ≤ L * |(t : ℝ) - (s : ℝ)|)
    (hA : ∀ᵐ ω ∂P, ∀ s t : Time, |A t ω - A s ω| ≤ K * |(t : ℝ) - (s : ℝ)|) :
    TendstoInMeasure P (fun n ω => ∑ j ∈ Finset.range (n + 1),
      (X (uniformItoTime T n (j + 1)) ω - X (uniformItoTime T n j) ω) ^ 2)
      atTop (fun ω => B T ω - B 0 ω) := by
  let Q (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n + 1),
    (X (uniformItoTime T n (j + 1)) ω - X (uniformItoTime T n j) ω) ^ 2
  have hQm (n : ℕ) : AEStronglyMeasurable (Q n) P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    have hx (t : Time) : Measurable (X t) := ((hXa t).mono (F.le t)).measurable
    exact (((hx (uniformItoTime T n (i + 1))).sub
      (hx (uniformItoTime T n i))).pow_const 2).stronglyMeasurable
  have hQM := martingale_quadratic_mesh_tendstoInMeasure hM hB T hcont hC hD hMbd hBbd hLip
  change TendstoInMeasure P Q atTop _
  apply (exists_seq_tendstoInMeasure_atTop_iff hQm).mpr
  intro ns hns
  obtain ⟨φ, hφ, hQA⟩ := (hQM.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hA, hQA] with ω hAω hQω
  let k (n : ℕ) := ns (φ n)
  let da (n i : ℕ) := A (uniformItoTime T (k n) (i + 1)) ω - A (uniformItoTime T (k n) i) ω
  let dm (n i : ℕ) := M (uniformItoTime T (k n) (i + 1)) ω - M (uniformItoTime T (k n) i) ω
  have hdx (n i : ℕ) : X (uniformItoTime T (k n) (i + 1)) ω - X (uniformItoTime T (k n) i) ω =
      da n i + dm n i := by
    rw [hX (uniformItoTime T (k n) (i + 1)) ω, hX (uniformItoTime T (k n) i) ω]
    dsimp only [dm, da]
    ring
  have hd := (lipschitz_quadratic_mesh_tendsto_zero A T ω hAω).comp (hns.comp hφ).tendsto_atTop
  have h := quadratic_perturbation_tendsto da dm (fun n => k n + 1) hd _ hQω
  change Tendsto (fun n => ∑ i ∈ Finset.range (k n + 1),
    (X (uniformItoTime T (k n) (i + 1)) ω - X (uniformItoTime T (k n) i) ω) ^ 2) atTop _
  simp_rw [hdx]
  exact h

/-- Reuse the checked pathwise Taylor theorem for bounded stopped
martingale-problem processes. Each diagonal can have its own bounds. -/
theorem vector_martingale_taylor_remainder_tendstoInMeasure
    {Ω ι : Type} [m : MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {X : Process Ω (ι → ℝ)} {M A B : ι → Process Ω ℝ}
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX : ∀ i t ω, X t ω i = X 0 ω i + M i t ω + A i t ω)
    (hM : ∀ i, Martingale (M i) F P) (hB : ∀ i, Martingale (fun t => M i t * M i t - B i t) F P)
    {C D L K : ι → ℝ} (hC : ∀ i, 0 ≤ C i) (hD : ∀ i, 0 ≤ D i)
    (hMbd : ∀ i t, ∀ᵐ ω ∂P, |M i t ω| ≤ C i) (hBbd : ∀ i t, ∀ᵐ ω ∂P, |B i t ω| ≤ D i)
    (hLip : ∀ i (s t : Time), ∀ᵐ ω ∂P, |B i t ω - B i s ω| ≤ L i * |(t : ℝ) - (s : ℝ)|)
    (hA : ∀ i, ∀ᵐ ω ∂P, ∀ s t : Time, |A i t ω - A i s ω| ≤ K i * |(t : ℝ) - (s : ℝ)|)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : Time) :
    TendstoInMeasure P (fun n ω => vectorTaylorSum f
      (fun k => X (uniformItoTime T n k) ω) (n + 1)) atTop (fun _ => 0) := by
  let X' (i : ι) (t : Time) (ω : Ω) := X t ω i
  have hX'a (i : ι) : StronglyAdapted F (X' i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hAcont (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t => A i t ω) := by
    filter_upwards [hA i] with ω hω
    have hl : LipschitzWith ((K i).toNNReal) (fun t => A i t ω) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.dist_eq, NNReal.dist_eq]
      exact (hω t s).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
    exact hl.continuous
  have hMcont (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t => M i t ω) := by
    filter_upwards [hXc, hAcont i] with ω hx ha
    have he (t : Time) : M i t ω = X t ω i - X 0 ω i - A i t ω := by linarith [hX i t ω]
    simp_rw [he]
    exact (((continuous_apply i).comp hx).sub continuous_const).sub ha
  let Q (i : ι) (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n + 1),
    (X' i (uniformItoTime T n (j + 1)) ω - X' i (uniformItoTime T n j) ω) ^ 2
  have hQ (i : ι) : TendstoInMeasure P (Q i) atTop (fun ω => B i T ω - B i 0 ω) :=
    martingale_with_lipschitz_drift_quadratic_mesh_tendstoInMeasure (hM i) (hB i) T
      (hX'a i) (hX i) (hMcont i) (hC i) (hD i) (hMbd i) (hBbd i) (hLip i) (hA i)
  have hQm (i : ι) (n : ℕ) : AEStronglyMeasurable (Q i n) P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
    intro j _
    have hx (t : Time) : Measurable (X' i t) := ((hX'a i t).mono (F.le t)).measurable
    exact (((hx (uniformItoTime T n (j + 1))).sub
      (hx (uniformItoTime T n j))).pow_const 2).stronglyMeasurable
  apply vector_taylor_remainder_tendstoInMeasure X (fun t => (hXa t).mono (F.le t))
    hXc f hf T (fun ω => ∑ i, (B i T ω - B i 0 ω))
  have h := finite_sum_tendstoInMeasure Finset.univ Q (fun i ω => B i T ω - B i 0 ω)
    (fun i _ => hQm i) (fun i _ => hQ i)
  convert h using 1
  funext n ω
  exact Finset.sum_comm

end LaguerrePolyaEvolutions
