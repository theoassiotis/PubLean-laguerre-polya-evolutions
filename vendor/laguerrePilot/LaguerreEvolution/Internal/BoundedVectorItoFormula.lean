module

public import LaguerreEvolution.Internal.BilinearDriftPerturbation
public import LaguerreEvolution.Internal.ItoProcessWeightedSum
public import LaguerreEvolution.Internal.VectorItoDerivatives
public import LaguerreEvolution.Internal.BoundedItoCrossVariation
import Mathlib.Tactic

/-! The actual fixed-time spatial C² vector Itô formula with diagonal independent
Brownian noise, bounded coordinate diffusions, and locally integrable drift. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma vector_ito_C2_bounded_fixedTime {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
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
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial f i (X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial f i j (X t ω)‖ ≤ (C₂ : ℝ)) (T : ℝ≥0) :
    ∃ H : ι → predictableL2Closure ℱ P,
      (∀ i, ((H i).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => vectorPartial f i (X t ω) * K t ω i) T) ∧
      (fun ω => f (X T ω) - f (X 0 ω)) =ᵐ[P] fun ω =>
        (∑ i, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H i) ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i) +
        (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial f i i (X r.toNNReal ω) * K r.toNNReal ω i ^ 2) := by
  classical
  let A : ι → ℝ≥0 → Ω → ℝ := fun i t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω i) t
  let M : ι → ℝ≥0 → Ω → ℝ := fun i t ω => X t ω i - X 0 ω i - A i t ω
  let L : ι → ℝ≥0 → Ω → ℝ := fun i t ω => vectorPartial f i (X t ω)
  let W : ι → ι → ℝ≥0 → Ω → ℝ := fun i j t ω => vectorSecondPartial f i j (X t ω)
  have hLa (i) : StronglyAdapted ℱ (L i) := fun t => (vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)
  have hWa (i j) : StronglyAdapted ℱ (W i j) := fun t => (vectorSecondPartial_continuous f hf i j).comp_stronglyMeasurable (hXa t)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) := hXc.mono fun _ hc => (vectorPartial_continuous f hf i).comp hc
  have hWc (i j) : ∀ᵐ ω ∂P, Continuous (fun t => W i j t ω) := hXc.mono fun _ hc => (vectorSecondPartial_continuous f hf i j).comp hc
  have hLb (i) : ∀ᵐ ω ∂P, ∀ t, ‖L i t ω‖ ≤ (C₁ : ℝ) := h₁.mono fun _ hb t => hb t i
  have hWb (i j) : ∀ᵐ ω ∂P, ∀ t, ‖W i j t ω‖ ≤ (C₂ : ℝ) := h₂.mono fun _ hb t => hb t i j
  have hXi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  let S : ι → ℕ → Ω → ℝ := fun i n ω => ∑ k ∈ Finset.range (n + 1), L i (uniformItoTime T n k) ω *
    (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i)
  have hSi (i) := bounded_ito_process_weighted_sum_tendsto (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
    (fun t ω => X t ω i) (fun t ω => a t ω i) (L i) (fun t ω => K t ω i)
    (hXi i) (ha i) (hLa i) (hKa i) (hLc i) (hKc i) C₁ (C i) T (hLb i) (hKb i) (hXI i)
  choose H hH hS using hSi
  let I := fun i => itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H i)
  let D := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), L i r.toNNReal ω * a r.toNNReal ω i
  let Z := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), W i i r.toNNReal ω * K r.toNNReal ω i ^ 2
  have hXm (i t) : StronglyMeasurable (fun ω => X t ω i) := (hXi i t).mono (ℱ.le t)
  have hSm (i n) : StronglyMeasurable (S i n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hLa i _).mono (ℱ.le _)).mul ((hXm i _).sub (hXm i _))
  have hST := finite_sum_tendstoInMeasure Finset.univ S (fun i ω => I i ω + D i ω)
    (fun i _ n => (hSm i n).aestronglyMeasurable) (fun i _ => hS i)
  let da : ι → ℕ → ℕ → Ω → ℝ := fun i n k ω => A i (uniformItoTime T n (k + 1)) ω - A i (uniformItoTime T n k) ω
  let dm : ι → ℕ → ℕ → Ω → ℝ := fun i n k ω => M i (uniformItoTime T n (k + 1)) ω - M i (uniformItoTime T n k) ω
  have hinc (i n k ω) : da i n k ω + dm i n k ω =
      X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i := by
    dsimp only [da, dm, M]
    ring
  let V := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω i ^ 2
  have hQM (i) : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1), dm i n k ω ^ 2) atTop (V i) :=
    bounded_ito_quadratic_variation_of_terminal (hB i) ℱ (hBa i) (hind i)
      (fun t ω => K t ω i) (hKa i) (hKc i) (C i) (hKb i) (M i) (hXI i) T
  have hQA (i) : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), da i n k ω ^ 2) atTop (nhds 0) :=
    (ha i).mono fun ω hi => timeIntegralPrimitive_uniform_quadratic_tendsto _ hi T
  let Q : ι → ι → ℕ → Ω → ℝ := fun i j n ω => ∑ k ∈ Finset.range (n + 1), W i j (uniformItoTime T n k) ω *
    ((X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
      (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j))
  have hQm (i j n) : StronglyMeasurable (Q i j n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hWa i j _).mono (ℱ.le _)).mul (((hXm i _).sub (hXm i _)).mul ((hXm j _).sub (hXm j _)))
  have hQref (i j) : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1),
      W i j (uniformItoTime T n k) ω * (dm i n k ω * dm j n k ω)) atTop (fun ω => if j = i then Z i ω else 0) := by
    by_cases heq : j = i
    · subst j
      simpa only [ite_true, Z, dm, pow_two] using bounded_ito_weighted_quadratic_tendsto (hB i) ℱ (hBa i) (hind i)
        (W i i) (fun t ω => K t ω i) (hWa i i) (hKa i) (hWc i i) (hKc i) C₂ (C i) T
        (hWb i i) (hKb i) (M i) (hXI i)
    · simpa only [heq, ite_false] using (bounded_ito_weighted_cross_limits (hB i) (hB j) ℱ (hBa i) (hBa j)
        (hind i) (hind j) (hcross i j (Ne.symm heq)) (hjoint i j (Ne.symm heq))
        (fun t ω => K t ω i) (fun t ω => K t ω j) (hKa i) (hKa j) (hKc i) (hKc j)
        (C i) (C j) (hKb i) (hKb j) (M i) (M j) (hXI i) (hXI j) T
        (fun n k => W i j (uniformItoTime T n k)) (fun _ _ => hWa i j _) C₂
        (fun _ _ => (hWb i j).mono fun _ hb => hb _)).2
  have hQij (i j) : TendstoInMeasure P (Q i j) atTop (fun ω => if j = i then Z i ω else 0) := by
    have ht := weighted_bilinear_perturbation_inMeasure (da i) (da j) (dm i) (dm j)
      (fun n k => W i j (uniformItoTime T n k)) (fun n => n + 1) C₂
      ((hWb i j).mono fun ω hb n k _ => by simpa only [Real.norm_eq_abs] using hb (uniformItoTime T n k))
      (hQA i) (hQA j) (V i) (V j) (fun ω => if j = i then Z i ω else 0) (hQM i) (hQM j) (hQref i j)
      (fun n => by simpa only [hinc] using (hQm i j n).aestronglyMeasurable)
    simpa only [hinc] using ht
  let QR := fun i n ω => ∑ j, Q i j n ω
  have hQRm (i n) : StronglyMeasurable (QR i n) :=
    Finset.stronglyMeasurable_fun_sum _ (fun j _ => hQm i j n)
  have hQR (i) : TendstoInMeasure P (QR i) atTop (Z i) := by
    have h := finite_sum_tendstoInMeasure Finset.univ (Q i) (fun j ω => if j = i then Z i ω else 0)
      (fun j _ n => (hQm i j n).aestronglyMeasurable) (fun j _ => hQij i j)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hQT := finite_sum_tendstoInMeasure Finset.univ QR Z
    (fun i _ n => (hQRm i n).aestronglyMeasurable) (fun i _ => hQR i)
  have hRT := bounded_vector_ito_taylor_remainder_tendsto B hB ℱ hBa hind X a K hXa hXc ha
    hKa hKc C hKb hXI f hf T
  obtain ⟨φ, hφ, hSa⟩ := hST.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQa⟩ := (hQT.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hRa⟩ := (hRT.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  let ns := (φ ∘ ψ) ∘ χ
  refine ⟨H, hH, ?_⟩
  filter_upwards [hSa, hQa, hRa] with ω hSω hQω hRω
  have hS' := hSω.comp (hψ.comp hχ).tendsto_atTop
  have hQ' := hQω.comp hχ.tendsto_atTop
  have heq (n) : f (X T ω) - f (X 0 ω) = (∑ i, S i n ω) +
      (1 / 2 : ℝ) * (∑ i, QR i n ω) + vectorTaylorSum f (fun k => X (uniformItoTime T n k) ω) (n + 1) := by
    have ht := finite_vector_taylor_mesh_identity f (fun k => X (uniformItoTime T n k) ω) (n + 1)
    rw [uniformItoTime_last, uniformItoTime_zero] at ht
    have hs : (∑ k ∈ Finset.range (n + 1), ∑ i,
        (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
          fderiv ℝ f (X (uniformItoTime T n k) ω) (Pi.single i 1)) = ∑ i, S i n ω := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [S, L, vectorPartial]
      ring
    have hq : (∑ k ∈ Finset.range (n + 1), ∑ i, ∑ j,
        (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
          (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j) *
            fderiv ℝ (fderiv ℝ f) (X (uniformItoTime T n k) ω) (Pi.single i 1) (Pi.single j 1)) =
        ∑ i, QR i n ω := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [Q, W, vectorSecondPartial]
      ring
    rw [hs, hq] at ht
    exact ht
  have hlim := (hS'.add (hQ'.const_mul (1 / 2 : ℝ))).add hRω
  have hc : Tendsto (fun _ : ℕ => f (X T ω) - f (X 0 ω)) atTop
      (nhds ((∑ i, I i ω) + (∑ i, D i ω) + (1 / 2 : ℝ) * ∑ i, Z i ω)) := by
    have h := hlim.congr' (Filter.Eventually.of_forall fun n => (heq (ns n)).symm)
    simpa only [add_zero, Finset.sum_add_distrib] using h
  exact tendsto_nhds_unique tendsto_const_nhds hc

end LaguerreGeneral.Internal
