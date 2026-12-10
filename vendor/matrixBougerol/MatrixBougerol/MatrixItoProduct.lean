module

public import MatrixBougerol.ComplexItoProduct
public import Mathlib.Data.Matrix.Mul

/-!
Actual bounded complex-matrix product calculus, expressed through real and
imaginary entries of genuine scalar Itô integrals. Matrix multiplication and
the correction retain their noncommutative order: X b + a Y + Σ σ_j τ_j.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.ComplexItoProduct
open MatrixBougerol.FiniteLinearItoAssembly

namespace MatrixBougerol.MatrixItoProduct

/-- Real or imaginary coordinate of an actual complex matrix entry. -/
noncomputable def matrixEntryCoordinate {n m Ω : Type*}
    (Z : ℝ≥0 → Ω → Matrix n m ℂ) (r : Bool) (i : n) (k : m) : ℝ≥0 → Ω → ℝ :=
  complexCoordinate (fun t ω => Z t ω i k) r

/-- Entrywise literal reconstruction from the two real coordinate arrays. -/
noncomputable def asComplexMatrix {n m Ω : Type*}
    (X : Bool → n → m → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : Matrix n m ℂ :=
  fun i k => ⟨X false i k t ω, X true i k t ω⟩

lemma asComplexMatrix_apply {n m Ω : Type*}
    (X : Bool → n → m → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (i : n) (k : m) :
    asComplexMatrix X t ω i k = asComplex (fun r => X r i k) t ω := rfl

lemma matrixEntryCoordinate_asComplexMatrix {n m Ω : Type*}
    (X : Bool → n → m → ℝ≥0 → Ω → ℝ) (r : Bool) (i : n) (k : m) :
    matrixEntryCoordinate (asComplexMatrix X) r i k = X r i k := by
  cases r <;> rfl

lemma matrixEntryCoordinate_sum {n m κ Ω : Type*} [Fintype κ]
    (Z : κ → ℝ≥0 → Ω → Matrix n m ℂ) (r : Bool) (i : n) (k : m) :
    matrixEntryCoordinate (fun t ω => ∑ q, Z q t ω) r i k =
      finiteLinearProcess (fun _ => 1) (fun q => matrixEntryCoordinate (Z q) r i k) := by
  funext t ω
  cases r <;> simp [matrixEntryCoordinate, complexCoordinate, finiteLinearProcess, Matrix.sum_apply]

lemma matrixProductEntry_coordinate_sum {n m p Ω : Type*} [Fintype m]
    (X : ℝ≥0 → Ω → Matrix n m ℂ) (Y : ℝ≥0 → Ω → Matrix m p ℂ)
    (r : Bool) (i : n) (k : p) :
    matrixEntryCoordinate (fun t ω => X t ω * Y t ω) r i k =
      finiteLinearProcess (fun _ => 1)
        (fun q => complexCoordinate (fun t ω => X t ω i q * Y t ω q k) r) := by
  funext t ω
  cases r <;> simp [matrixEntryCoordinate, complexCoordinate, finiteLinearProcess, Matrix.mul_apply]

lemma matrixDriftEntry_coordinate_sum {n m p ι Ω : Type*} [Fintype m] [Fintype ι]
    (X a : ℝ≥0 → Ω → Matrix n m ℂ) (Y b : ℝ≥0 → Ω → Matrix m p ℂ)
    (K : ι → ℝ≥0 → Ω → Matrix n m ℂ) (H : ι → ℝ≥0 → Ω → Matrix m p ℂ)
    (r : Bool) (i : n) (k : p) :
    matrixEntryCoordinate (fun t ω => X t ω * b t ω + a t ω * Y t ω +
      ∑ j, K j t ω * H j t ω) r i k =
      finiteLinearProcess (fun _ => 1) (fun q => complexCoordinate (fun t ω =>
        X t ω i q * b t ω q k + a t ω i q * Y t ω q k +
          ∑ j, K j t ω i q * H j t ω q k) r) := by
  funext t ω
  cases r <;> simp [matrixEntryCoordinate, complexCoordinate, finiteLinearProcess,
    Matrix.mul_apply, Matrix.sum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  all_goals congr 1 <;> exact Finset.sum_comm

set_option backward.isDefEq.respectTransparency false in
/-- Bounded rectangular matrix product Itô formula with actual entrywise integral classes. -/
theorem bounded_matrix_product_ito
    {Ω n m p ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype n] [Fintype m] [Fintype p] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a : Bool → n → m → ℝ≥0 → Ω → ℝ) (Y b : Bool → m → p → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ r i k, StronglyAdapted ℱ (X r i k)) (hYa : ∀ r k l, StronglyAdapted ℱ (Y r k l))
    (hXc : ∀ r i k, ∀ᵐ ω ∂P, Continuous (fun t => X r i k t ω))
    (hYc : ∀ r k l, ∀ᵐ ω ∂P, Continuous (fun t => Y r k l t ω))
    (ha : ∀ r i k, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun u : ℝ => a r i k u.toNNReal ω) volume s t)
    (hb : ∀ r k l, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun u : ℝ => b r k l u.toNNReal ω) volume s t)
    (K : Bool → n → m → ι → ℝ≥0 → Ω → ℝ) (H : Bool → m → p → ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ r i k j, StronglyAdapted ℱ (K r i k j))
    (hHa : ∀ r k l j, StronglyAdapted ℱ (H r k l j))
    (hKc : ∀ r i k j, ∀ᵐ ω ∂P, Continuous (fun t => K r i k j t ω))
    (hHc : ∀ r k l j, ∀ᵐ ω ∂P, Continuous (fun t => H r k l j t ω))
    (CX : Bool → n → m → ℝ≥0) (CY : Bool → m → p → ℝ≥0)
    (CK : Bool → n → m → ι → ℝ≥0) (CH : Bool → m → p → ι → ℝ≥0)
    (hXb : ∀ r i k, ∀ᵐ ω ∂P, ∀ t, ‖X r i k t ω‖ ≤ (CX r i k : ℝ))
    (hYb : ∀ r k l, ∀ᵐ ω ∂P, ∀ t, ‖Y r k l t ω‖ ≤ (CY r k l : ℝ))
    (hKb : ∀ r i k j, ∀ᵐ ω ∂P, ∀ t, ‖K r i k j t ω‖ ≤ (CK r i k j : ℝ))
    (hHb : ∀ r k l j, ∀ᵐ ω ∂P, ∀ t, ‖H r k l j t ω‖ ≤ (CH r k l j : ℝ))
    (I : Bool → n → m → ι → ℝ≥0 → Ω → ℝ) (J : Bool → m → p → ι → ℝ≥0 → Ω → ℝ)
    (hI : ∀ r i k j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K r i k j) S ∧
        I r i k j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (hJ : ∀ r k l j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (H r k l j) S ∧
        J r k l j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (hXI : ∀ r i k S, (fun ω => X r i k S ω - X r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), a r i k u.toNNReal ω) =ᵐ[P] fun ω => ∑ j, I r i k j S ω)
    (hYJ : ∀ r k l S, (fun ω => Y r k l S ω - Y r k l 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), b r k l u.toNNReal ω) =ᵐ[P] fun ω => ∑ j, J r k l j S ω) :
    ∃ L R : ι → ℝ≥0 → Ω → Matrix n p ℂ,
      (∀ j r i l, StronglyAdapted ℱ (matrixEntryCoordinate (L j) r i l) ∧
        Martingale (matrixEntryCoordinate (L j) r i l) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate (L j) r i l t ω)) ∧
        (∀ t, MemLp (matrixEntryCoordinate (L j) r i l t) 2 P) ∧
        ∀ T, ∃ G : predictableL2Closure ℱ P,
          (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω *
              asComplexMatrix (fun q k l => H q k l j) t ω) r i l) T ∧
          matrixEntryCoordinate (L j) r i l T =ᵐ[P]
            itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G) ∧
      (∀ j r i l, StronglyAdapted ℱ (matrixEntryCoordinate (R j) r i l) ∧
        Martingale (matrixEntryCoordinate (R j) r i l) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate (R j) r i l t ω)) ∧
        (∀ t, MemLp (matrixEntryCoordinate (R j) r i l t) 2 P) ∧
        ∀ T, ∃ G : predictableL2Closure ℱ P,
          (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (matrixEntryCoordinate (fun t ω => asComplexMatrix (fun q i k => K q i k j) t ω *
              asComplexMatrix Y t ω) r i l) T ∧
          matrixEntryCoordinate (R j) r i l T =ᵐ[P]
            itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G) ∧
      ∀ᵐ ω ∂P, ∀ T r i l,
        matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω * asComplexMatrix Y t ω) r i l T ω -
          matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω * asComplexMatrix Y t ω) r i l 0 ω =
        (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω =>
          asComplexMatrix X t ω * asComplexMatrix b t ω +
          asComplexMatrix a t ω * asComplexMatrix Y t ω +
          ∑ j, asComplexMatrix (fun q i k => K q i k j) t ω *
            asComplexMatrix (fun q k l => H q k l j) t ω) r i l u.toNNReal ω) +
          (∑ j, matrixEntryCoordinate (L j) r i l T ω) +
          ∑ j, matrixEntryCoordinate (R j) r i l T ω := by
  classical
  have hprod (v : n × m × p) := bounded_complex_product_ito B hB ℱ hBa hind hcross hjoint
    (fun r => X r v.1 v.2.1) (fun r => a r v.1 v.2.1)
    (fun r => Y r v.2.1 v.2.2) (fun r => b r v.2.1 v.2.2)
    (fun r => hXa r v.1 v.2.1) (fun r => hYa r v.2.1 v.2.2)
    (fun r => hXc r v.1 v.2.1) (fun r => hYc r v.2.1 v.2.2)
    (fun r => ha r v.1 v.2.1) (fun r => hb r v.2.1 v.2.2)
    (fun r j => K r v.1 v.2.1 j) (fun r j => H r v.2.1 v.2.2 j)
    (fun r j => hKa r v.1 v.2.1 j) (fun r j => hHa r v.2.1 v.2.2 j)
    (fun r j => hKc r v.1 v.2.1 j) (fun r j => hHc r v.2.1 v.2.2 j)
    (fun r => CX r v.1 v.2.1) (fun r => CY r v.2.1 v.2.2)
    (fun r j => CK r v.1 v.2.1 j) (fun r j => CH r v.2.1 v.2.2 j)
    (fun r => hXb r v.1 v.2.1) (fun r => hYb r v.2.1 v.2.2)
    (fun r j => hKb r v.1 v.2.1 j) (fun r j => hHb r v.2.1 v.2.2 j)
    (fun r j => I r v.1 v.2.1 j) (fun r j => J r v.2.1 v.2.2 j)
    (fun r j => hI r v.1 v.2.1 j) (fun r j => hJ r v.2.1 v.2.2 j)
    (fun r => hXI r v.1 v.2.1) (fun r => hYJ r v.2.1 v.2.2)
  choose P₁ Q₁ hP hQ hEq using hprod
  let L := fun j t ω i l => ∑ k, P₁ (i, k, l) j t ω
  let R := fun j t ω i l => ∑ k, Q₁ (i, k, l) j t ω
  have hLc (j r i l) : matrixEntryCoordinate (L j) r i l =
      finiteLinearProcess (fun _ => 1) (fun k => complexCoordinate (P₁ (i, k, l) j) r) := by
    funext t ω
    cases r <;> simp [L, matrixEntryCoordinate, complexCoordinate, finiteLinearProcess]
  have hRc (j r i l) : matrixEntryCoordinate (R j) r i l =
      finiteLinearProcess (fun _ => 1) (fun k => complexCoordinate (Q₁ (i, k, l) j) r) := by
    funext t ω
    cases r <;> simp [R, matrixEntryCoordinate, complexCoordinate, finiteLinearProcess]
  refine ⟨L, R, ?_, ?_, ?_⟩
  · intro j r i l
    rw [hLc, matrixProductEntry_coordinate_sum]
    have hp := finite_linear_process_properties ℱ (fun _ => 1)
      (fun k => complexCoordinate (P₁ (i, k, l) j) r)
      (fun k => (hP (i, k, l) j r).2.1) (fun k => (hP (i, k, l) j r).2.2.1)
      (fun k => (hP (i, k, l) j r).2.2.2.1)
    have hi := finite_linear_ito_terminal (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j)
      (fun _ => 1) (fun k => complexCoordinate (fun t ω =>
        asComplex (fun q => X q i k) t ω * asComplex (fun q => H q k l j) t ω) r)
      (fun k => complexCoordinate (P₁ (i, k, l) j) r)
      (fun k => (hP (i, k, l) j r).2.2.2.2)
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hi⟩
  · intro j r i l
    rw [hRc, matrixProductEntry_coordinate_sum]
    have hp := finite_linear_process_properties ℱ (fun _ => 1)
      (fun k => complexCoordinate (Q₁ (i, k, l) j) r)
      (fun k => (hQ (i, k, l) j r).2.1) (fun k => (hQ (i, k, l) j r).2.2.1)
      (fun k => (hQ (i, k, l) j r).2.2.2.1)
    have hi := finite_linear_ito_terminal (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j)
      (fun _ => 1) (fun k => complexCoordinate (fun t ω =>
        asComplex (fun q => K q i k j) t ω * asComplex (fun q => Y q k l) t ω) r)
      (fun k => complexCoordinate (Q₁ (i, k, l) j) r)
      (fun k => (hQ (i, k, l) j r).2.2.2.2)
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hi⟩
  · filter_upwards [ae_all_iff.mpr hEq,
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr (hXc r i))),
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun k => ae_all_iff.mpr (hYc r k))),
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha r i))),
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun k => ae_all_iff.mpr (hb r k))),
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr
        (fun k => ae_all_iff.mpr (hKc r i k)))),
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun k => ae_all_iff.mpr
        (fun l => ae_all_iff.mpr (hHc r k l))))]
      with ω heq hx hy haω hbω hk hh
    intro T r i l
    let d := fun k => complexCoordinate (fun t ω =>
      asComplex (fun q => X q i k) t ω * asComplex (fun q => b q k l) t ω +
      asComplex (fun q => a q i k) t ω * asComplex (fun q => Y q k l) t ω +
      ∑ j, asComplex (fun q => K q i k j) t ω * asComplex (fun q => H q k l j) t ω) r
    have hdint (k) : IntegrableOn (fun u : ℝ => d k u.toNNReal ω)
        (Ioc (0 : ℝ) (T : ℝ)) := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      exact complex_product_drift_intervalIntegrable
        (fun q => X q i k) (fun q => a q i k) (fun q => Y q k l) (fun q => b q k l)
        (fun q j => K q i k j) (fun q j => H q k l j) ω
        (fun q => hx q i k) (fun q => hy q k l) (fun q => haω q i k)
        (fun q => hbω q k l) (fun q j => hk q i k j) (fun q j => hh q k l j) r 0 T
    have hint : (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω =>
        asComplexMatrix X t ω * asComplexMatrix b t ω +
        asComplexMatrix a t ω * asComplexMatrix Y t ω +
        ∑ j, asComplexMatrix (fun q i k => K q i k j) t ω *
          asComplexMatrix (fun q k l => H q k l j) t ω) r i l u.toNNReal ω) =
        ∑ k, ∫ u in Ioc (0 : ℝ) (T : ℝ), d k u.toNNReal ω := by
      rw [matrixDriftEntry_coordinate_sum]
      simp only [finiteLinearProcess, one_mul, asComplexMatrix_apply]
      change (∫ u in Ioc (0 : ℝ) (T : ℝ), ∑ k, d k u.toNNReal ω) = _
      exact integral_finsetSum Finset.univ (fun k _ => hdint k)
    have hPs : (∑ k, ∑ j, complexCoordinate (P₁ (i, k, l) j) r T ω) =
        ∑ j, matrixEntryCoordinate (L j) r i l T ω := by
      simp only [hLc, finiteLinearProcess, one_mul]
      exact Finset.sum_comm
    have hQs : (∑ k, ∑ j, complexCoordinate (Q₁ (i, k, l) j) r T ω) =
        ∑ j, matrixEntryCoordinate (R j) r i l T ω := by
      simp only [hRc, finiteLinearProcess, one_mul]
      exact Finset.sum_comm
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset m)) rfl
      (fun k _ => heq (i, k, l) T r)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    rw [hPs, hQs] at hsum
    rw [hint, matrixProductEntry_coordinate_sum]
    simpa only [finiteLinearProcess, one_mul, asComplexMatrix_apply, d] using hsum

end MatrixBougerol.MatrixItoProduct
