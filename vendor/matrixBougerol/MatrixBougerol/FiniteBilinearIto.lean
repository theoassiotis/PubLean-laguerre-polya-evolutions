module

public import MatrixBougerol.FiniteLinearItoAssembly
public import MatrixBougerol.FiniteDriverItoProduct








@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteLinearItoAssembly MatrixBougerol.FiniteDriverItoProduct

namespace MatrixBougerol.FiniteBilinearIto

/-- The literal finite bilinear form, indexed by pairs of state coordinates. -/
noncomputable def bilinearProcess {α β Ω : Type*} [Fintype α] [Fintype β]
    (c : α → β → ℝ) (X : α → ℝ≥0 → Ω → ℝ) (Y : β → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ p : α × β, c p.1 p.2 * (X p.1 t ω * Y p.2 t ω)

lemma bilinearProcess_eq_double_sum {α β Ω : Type*} [Fintype α] [Fintype β]
    (c : α → β → ℝ) (X : α → ℝ≥0 → Ω → ℝ) (Y : β → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    bilinearProcess c X Y t ω = ∑ i, ∑ j, c i j * (X i t ω * Y j t ω) := by
  simp only [bilinearProcess, Fintype.sum_prod_type]

/-- Left-state times right-diffusion contribution, driver by driver. -/
noncomputable def bilinearLeftDiffusion {α β ι Ω : Type*} [Fintype α] [Fintype β]
    (c : α → β → ℝ) (X : α → ℝ≥0 → Ω → ℝ)
    (H : β → ι → ℝ≥0 → Ω → ℝ) (j : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ p : α × β, c p.1 p.2 * (X p.1 t ω * H p.2 j t ω)

/-- Right-state times left-diffusion contribution, driver by driver. -/
noncomputable def bilinearRightDiffusion {α β ι Ω : Type*} [Fintype α] [Fintype β]
    (c : α → β → ℝ) (Y : β → ℝ≥0 → Ω → ℝ)
    (K : α → ι → ℝ≥0 → Ω → ℝ) (j : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ p : α × β, c p.1 p.2 * (Y p.2 t ω * K p.1 j t ω)

/-- Literal bilinear drift, including the shared-driver quadratic correction. -/
noncomputable def bilinearDrift {α β ι Ω : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (c : α → β → ℝ) (X a : α → ℝ≥0 → Ω → ℝ) (Y b : β → ℝ≥0 → Ω → ℝ)
    (K : α → ι → ℝ≥0 → Ω → ℝ) (H : β → ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ p : α × β, c p.1 p.2 * (X p.1 t ω * b p.2 t ω +
    Y p.2 t ω * a p.1 t ω + ∑ j, K p.1 j t ω * H p.2 j t ω)

set_option backward.isDefEq.respectTransparency false in
/-- A finite bilinear Itô formula with constructed continuous true L² martingales. -/
theorem bounded_finite_bilinear_ito
    {Ω α β ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype α] [Fintype β] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (c : α → β → ℝ) (X a : α → ℝ≥0 → Ω → ℝ) (Y b : β → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ i, StronglyAdapted ℱ (X i)) (hYa : ∀ k, StronglyAdapted ℱ (Y k))
    (hXc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => X i t ω))
    (hYc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => Y k t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a i r.toNNReal ω) volume s t)
    (hb : ∀ k, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b k r.toNNReal ω) volume s t)
    (K : α → ι → ℝ≥0 → Ω → ℝ) (H : β → ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ i j, StronglyAdapted ℱ (K i j)) (hHa : ∀ k j, StronglyAdapted ℱ (H k j))
    (hKc : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => K i j t ω))
    (hHc : ∀ k j, ∀ᵐ ω ∂P, Continuous (fun t => H k j t ω))
    (CX : α → ℝ≥0) (CY : β → ℝ≥0) (CK : α → ι → ℝ≥0) (CH : β → ι → ℝ≥0)
    (hXb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖X i t ω‖ ≤ (CX i : ℝ))
    (hYb : ∀ k, ∀ᵐ ω ∂P, ∀ t, ‖Y k t ω‖ ≤ (CY k : ℝ))
    (hKb : ∀ i j, ∀ᵐ ω ∂P, ∀ t, ‖K i j t ω‖ ≤ (CK i j : ℝ))
    (hHb : ∀ k j, ∀ᵐ ω ∂P, ∀ t, ‖H k j t ω‖ ≤ (CH k j : ℝ))
    (I : α → ι → ℝ≥0 → Ω → ℝ) (J : β → ι → ℝ≥0 → Ω → ℝ)
    (hI : ∀ i j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K i j) S ∧
        I i j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (hJ : ∀ k j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (H k j) S ∧
        J k j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (hXI : ∀ i S, (fun ω => X i S ω - X i 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a i r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, I i j S ω)
    (hYJ : ∀ k S, (fun ω => Y k S ω - Y k 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b k r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, J k j S ω) :
    ∃ L R : ι → ℝ≥0 → Ω → ℝ,
      (∀ j, StronglyAdapted ℱ (L j) ∧ Martingale (L j) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => L j t ω)) ∧ (∀ t, MemLp (L j t) 2 P) ∧
          ∀ T, ∃ G : predictableL2Closure ℱ P,
            (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (bilinearLeftDiffusion c X H j) T ∧
                L j T =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G) ∧
      (∀ j, StronglyAdapted ℱ (R j) ∧ Martingale (R j) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => R j t ω)) ∧ (∀ t, MemLp (R j t) 2 P) ∧
          ∀ T, ∃ G : predictableL2Closure ℱ P,
            (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (bilinearRightDiffusion c Y K j) T ∧
                R j T =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G) ∧
      ∀ᵐ ω ∂P, ∀ T,
        bilinearProcess c X Y T ω - bilinearProcess c X Y 0 ω =
          (∫ r in Ioc (0 : ℝ) (T : ℝ), bilinearDrift c X a Y b K H r.toNNReal ω) +
            (∑ j, L j T ω) + ∑ j, R j T ω := by
  classical
  have hpair (p : α × β) := bounded_finite_driver_product_ito B hB ℱ hBa hind hcross hjoint
    (X p.1) (Y p.2) (a p.1) (b p.2) (hXa p.1) (hYa p.2) (hXc p.1) (hYc p.2)
    (ha p.1) (hb p.2) (K p.1) (H p.2) (hKa p.1) (hHa p.2) (hKc p.1) (hHc p.2)
    (CX p.1) (CY p.2) (CK p.1) (CH p.2) (hXb p.1) (hYb p.2) (hKb p.1) (hHb p.2)
    (I p.1) (J p.2) (hI p.1) (hJ p.2) (hXI p.1) (hYJ p.2)
  choose P₁ Q₁ hP hQ hEq using hpair
  let cp := fun p : α × β => c p.1 p.2
  let L := fun j => finiteLinearProcess cp (fun p => P₁ p j)
  let R := fun j => finiteLinearProcess cp (fun p => Q₁ p j)
  have hLp (j) := finite_linear_process_properties ℱ cp (fun p => P₁ p j)
    (fun p => (hP p j).2.1) (fun p => (hP p j).2.2.1) (fun p => (hP p j).2.2.2.1)
  have hRp (j) := finite_linear_process_properties ℱ cp (fun p => Q₁ p j)
    (fun p => (hQ p j).2.1) (fun p => (hQ p j).2.2.1) (fun p => (hQ p j).2.2.2.1)
  have hLI (j) := finite_linear_ito_terminal (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j)
    cp (fun p t ω => X p.1 t ω * H p.2 j t ω) (fun p => P₁ p j)
    (fun p => (hP p j).2.2.2.2)
  have hRI (j) := finite_linear_ito_terminal (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j)
    cp (fun p t ω => Y p.2 t ω * K p.1 j t ω) (fun p => Q₁ p j)
    (fun p => (hQ p j).2.2.2.2)
  refine ⟨L, R, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hLp j).1, (hLp j).2.1, (hLp j).2.2.1, (hLp j).2.2.2, hLI j⟩
  · intro j
    exact ⟨(hRp j).1, (hRp j).2.1, (hRp j).2.2.1, (hRp j).2.2.2, hRI j⟩
  · filter_upwards [ae_all_iff.mpr hEq, ae_all_iff.mpr ha, ae_all_iff.mpr hb,
      ae_all_iff.mpr hXc, ae_all_iff.mpr hYc,
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hKc i)),
      ae_all_iff.mpr (fun k => ae_all_iff.mpr (hHc k))]
      with ω heq haω hbω hx hy hk hh
    intro T
    let d := fun (p : α × β) (r : ℝ) => X p.1 r.toNNReal ω * b p.2 r.toNNReal ω +
      Y p.2 r.toNNReal ω * a p.1 r.toNNReal ω +
        ∑ j, K p.1 j r.toNNReal ω * H p.2 j r.toNNReal ω
    have hdint (p : α × β) : IntegrableOn (d p) (Ioc (0 : ℝ) (T : ℝ)) := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      have h₁ := (hbω p.2 0 T).continuousOn_mul
        ((hx p.1).comp continuous_real_toNNReal).continuousOn
      have h₂ := (haω p.1 0 T).continuousOn_mul
        ((hy p.2).comp continuous_real_toNNReal).continuousOn
      have hc : Continuous (fun r : ℝ => ∑ j,
          K p.1 j r.toNNReal ω * H p.2 j r.toNNReal ω) :=
        continuous_finsetSum _ (fun j _ =>
          ((hk p.1 j).comp continuous_real_toNNReal).mul
            ((hh p.2 j).comp continuous_real_toNNReal))
      exact (h₁.add h₂).add (hc.intervalIntegrable 0 T)
    have hint : (∫ r in Ioc (0 : ℝ) (T : ℝ),
        bilinearDrift c X a Y b K H r.toNNReal ω) =
        ∑ p, cp p * ∫ r in Ioc (0 : ℝ) (T : ℝ), d p r := by
      change (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ p, cp p * d p r) = _
      rw [integral_finsetSum Finset.univ (fun p _ => (hdint p).const_mul (cp p))]
      simp only [integral_const_mul]
    have hPs : (∑ p, cp p * ∑ j, P₁ p j T ω) = ∑ j, L j T ω := by
      dsimp only [L, finiteLinearProcess]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hQs : (∑ p, cp p * ∑ j, Q₁ p j T ω) = ∑ j, R j T ω := by
      dsimp only [R, finiteLinearProcess]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (α × β))) rfl
      (fun p _ => congrArg (fun x : ℝ => cp p * x) (heq p T))
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    rw [hPs, hQs] at hsum
    rw [hint]
    exact hsum

end MatrixBougerol.FiniteBilinearIto
