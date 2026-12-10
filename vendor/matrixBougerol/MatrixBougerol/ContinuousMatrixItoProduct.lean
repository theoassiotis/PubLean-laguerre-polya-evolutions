module

public import MatrixBougerol.ContinuousBilinearIto
public import MatrixBougerol.MatrixItoProduct

/-!
Continuous complex matrix product calculus without amplitude or moment bounds.
The real and imaginary entries use the actual canonical local Itô integrals;
the matrix drift and integrands are literal, with noncommutative order retained.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.FiniteBilinearIto
open MatrixBougerol.FiniteLinearItoAssembly MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.ContinuousBilinearIto MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.ComplexItoProduct MatrixBougerol.MatrixItoProduct

namespace MatrixBougerol.ContinuousMatrixItoProduct

/-- Matching inner matrix indices and the literal complex-product coordinate coefficients. -/
noncomputable def matrixMulCoeff {m : Type*} [DecidableEq m]
    (r : Bool) (u v : m × Bool) : ℝ :=
  if u.1 = v.1 then complexMulCoeff r u.2 v.2 else 0

lemma bilinearProcess_matrix_coordinates {n m p Ω : Type*} [Fintype m] [DecidableEq m]
    (X : Bool → n → m → ℝ≥0 → Ω → ℝ) (Y : Bool → m → p → ℝ≥0 → Ω → ℝ)
    (r : Bool) (i : n) (l : p) :
    bilinearProcess (matrixMulCoeff r) (fun u => X u.2 i u.1) (fun v => Y v.2 v.1 l) =
      matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω * asComplexMatrix Y t ω) r i l := by
  funext t ω
  cases r <;>
    simp [bilinearProcess, Fintype.sum_prod_type, matrixMulCoeff, complexMulCoeff,
      ite_mul, matrixEntryCoordinate, complexCoordinate, asComplexMatrix,
      Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

lemma bilinearLeftDiffusion_matrix_coordinates {n m p ι Ω : Type*}
    [Fintype m] [DecidableEq m]
    (X : Bool → n → m → ℝ≥0 → Ω → ℝ) (H : Bool → m → p → ι → ℝ≥0 → Ω → ℝ)
    (r : Bool) (i : n) (l : p) (j : ι) :
    bilinearLeftDiffusion (matrixMulCoeff r) (fun u => X u.2 i u.1)
      (fun v a => H v.2 v.1 l a) j = matrixEntryCoordinate (fun t ω =>
        asComplexMatrix X t ω * asComplexMatrix (fun q k l => H q k l j) t ω) r i l :=
  bilinearProcess_matrix_coordinates X (fun q k l => H q k l j) r i l

lemma bilinearRightDiffusion_matrix_coordinates {n m p ι Ω : Type*}
    [Fintype m] [DecidableEq m]
    (Y : Bool → m → p → ℝ≥0 → Ω → ℝ) (K : Bool → n → m → ι → ℝ≥0 → Ω → ℝ)
    (r : Bool) (i : n) (l : p) (j : ι) :
    bilinearRightDiffusion (matrixMulCoeff r) (fun v => Y v.2 v.1 l)
      (fun u a => K u.2 i u.1 a) j = matrixEntryCoordinate (fun t ω =>
        asComplexMatrix (fun q i k => K q i k j) t ω * asComplexMatrix Y t ω) r i l := by
  funext t ω
  cases r <;>
    simp [bilinearRightDiffusion, Fintype.sum_prod_type, matrixMulCoeff, complexMulCoeff,
      matrixEntryCoordinate, complexCoordinate, asComplexMatrix,
      Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      mul_comm] <;> ring

lemma bilinearDrift_matrix_coordinates {n m p ι Ω : Type*}
    [Fintype m] [DecidableEq m] [Fintype ι]
    (X a : Bool → n → m → ℝ≥0 → Ω → ℝ) (Y b : Bool → m → p → ℝ≥0 → Ω → ℝ)
    (K : Bool → n → m → ι → ℝ≥0 → Ω → ℝ) (H : Bool → m → p → ι → ℝ≥0 → Ω → ℝ)
    (r : Bool) (i : n) (l : p) :
    bilinearDrift (matrixMulCoeff r) (fun u => X u.2 i u.1) (fun u => a u.2 i u.1)
      (fun v => Y v.2 v.1 l) (fun v => b v.2 v.1 l)
      (fun u j => K u.2 i u.1 j) (fun v j => H v.2 v.1 l j) =
      matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω * asComplexMatrix b t ω +
        asComplexMatrix a t ω * asComplexMatrix Y t ω +
        ∑ j, asComplexMatrix (fun q i k => K q i k j) t ω *
          asComplexMatrix (fun q k l => H q k l j) t ω) r i l := by
  rw [matrixDriftEntry_coordinate_sum]
  funext t ω
  cases r <;>
    simp [bilinearDrift, Fintype.sum_prod_type, matrixMulCoeff, complexMulCoeff,
      ite_mul, finiteLinearProcess, complexCoordinate, asComplexMatrix,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_comm] <;> ring

lemma matrixProductCoordinate_adapted {n m p Ω : Type*} [Fintype m] [DecidableEq m]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (X : Bool → n → m → ℝ≥0 → Ω → ℝ) (Y : Bool → m → p → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ r i k, StronglyAdapted ℱ (X r i k))
    (hYa : ∀ r k l, StronglyAdapted ℱ (Y r k l)) (r : Bool) (i : n) (l : p) :
    StronglyAdapted ℱ (matrixEntryCoordinate
      (fun t ω => asComplexMatrix X t ω * asComplexMatrix Y t ω) r i l) := by
  rw [← bilinearProcess_matrix_coordinates]
  exact finiteLinearProcess_adapted ℱ
    (fun q : (m × Bool) × (m × Bool) => matrixMulCoeff r q.1 q.2)
    (fun q t ω => X q.1.2 i q.1.1 t ω * Y q.2.2 q.2.1 l t ω)
    (fun q t => (hXa q.1.2 i q.1.1 t).mul (hYa q.2.2 q.2.1 l t))

lemma matrixProductCoordinate_continuous {n m p Ω : Type*} [Fintype m] [DecidableEq m]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : Bool → n → m → ℝ≥0 → Ω → ℝ) (Y : Bool → m → p → ℝ≥0 → Ω → ℝ)
    (hXc : ∀ r i k, ∀ᵐ ω ∂P, Continuous (fun t => X r i k t ω))
    (hYc : ∀ r k l, ∀ᵐ ω ∂P, Continuous (fun t => Y r k l t ω))
    (r : Bool) (i : n) (l : p) :
    ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate
      (fun t ω => asComplexMatrix X t ω * asComplexMatrix Y t ω) r i l t ω) := by
  rw [← bilinearProcess_matrix_coordinates]
  apply finiteLinearProcess_continuous
    (fun q : (m × Bool) × (m × Bool) => matrixMulCoeff r q.1 q.2)
  intro q
  filter_upwards [hXc q.1.2 i q.1.1, hYc q.2.2 q.2.1 l] with ω hx hy
  exact hx.mul hy

lemma continuousLocalIto_eq_of_integrand_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) (hKL : K = L) :
    continuousLocalIto hB ℱ hBa hind K hKa hKc =
      continuousLocalIto hB ℱ hBa hind L hLa hLc := by
  subst L
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual unbounded continuous matrix product rule, in real and imaginary entries. -/
theorem continuous_matrix_product_ito
    {Ω n m p ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype p] [Fintype ι]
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
    (hXI : ∀ r i k S, (fun ω => X r i k S ω - X r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), a r i k u.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K r i k j) (hKa r i k j) (hKc r i k j) S ω)
    (hYJ : ∀ r k l S, (fun ω => Y r k l S ω - Y r k l 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), b r k l u.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (H r k l j) (hHa r k l j) (hHc r k l j) S ω) :
    ∀ᵐ ω ∂P, ∀ T r i l,
      matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω * asComplexMatrix Y t ω) r i l T ω -
        matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω * asComplexMatrix Y t ω) r i l 0 ω =
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω =>
        asComplexMatrix X t ω * asComplexMatrix b t ω +
        asComplexMatrix a t ω * asComplexMatrix Y t ω +
        ∑ j, asComplexMatrix (fun q i k => K q i k j) t ω *
          asComplexMatrix (fun q k l => H q k l j) t ω) r i l u.toNNReal ω) +
      (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω *
          asComplexMatrix (fun q k l => H q k l j) t ω) r i l)
        (matrixProductCoordinate_adapted ℱ X (fun q k l => H q k l j)
          hXa (fun q k l => hHa q k l j) r i l)
        (matrixProductCoordinate_continuous X (fun q k l => H q k l j)
          hXc (fun q k l => hHc q k l j) r i l) T ω) +
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (matrixEntryCoordinate (fun t ω => asComplexMatrix (fun q i k => K q i k j) t ω *
          asComplexMatrix Y t ω) r i l)
        (matrixProductCoordinate_adapted ℱ (fun q i k => K q i k j) Y
          (fun q i k => hKa q i k j) hYa r i l)
        (matrixProductCoordinate_continuous (fun q i k => K q i k j) Y
          (fun q i k => hKc q i k j) hYc r i l) T ω := by
  classical
  have hprod (r : Bool) (i : n) (l : p) := continuous_finite_bilinear_ito B hB ℱ hBa hind hcross hjoint
    (matrixMulCoeff r) (fun u : m × Bool => X u.2 i u.1) (fun u => a u.2 i u.1)
    (fun v : m × Bool => Y v.2 v.1 l) (fun v => b v.2 v.1 l)
    (fun u => hXa u.2 i u.1) (fun v => hYa v.2 v.1 l)
    (fun u => hXc u.2 i u.1) (fun v => hYc v.2 v.1 l)
    (fun u => ha u.2 i u.1) (fun v => hb v.2 v.1 l)
    (fun u j => K u.2 i u.1 j) (fun v j => H v.2 v.1 l j)
    (fun u j => hKa u.2 i u.1 j) (fun v j => hHa v.2 v.1 l j)
    (fun u j => hKc u.2 i u.1 j) (fun v j => hHc v.2 v.1 l j)
    (fun u => hXI u.2 i u.1) (fun v => hYJ v.2 v.1 l)
  have hLI (r : Bool) (i : n) (l : p) (j : ι) :=
    continuousLocalIto_eq_of_integrand_eq (hB j) ℱ (hBa j) (hind j)
      (bilinearLeftDiffusion (matrixMulCoeff r) (fun u : m × Bool => X u.2 i u.1)
        (fun v a => H v.2 v.1 l a) j)
      (matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω *
        asComplexMatrix (fun q k l => H q k l j) t ω) r i l)
      (bilinearLeftDiffusion_adapted ℱ (matrixMulCoeff r) _ _
        (fun u => hXa u.2 i u.1) (fun v a => hHa v.2 v.1 l a) j)
      (matrixProductCoordinate_adapted ℱ X (fun q k l => H q k l j)
        hXa (fun q k l => hHa q k l j) r i l)
      (bilinearLeftDiffusion_continuous (matrixMulCoeff r) _ _
        (fun u => hXc u.2 i u.1) (fun v a => hHc v.2 v.1 l a) j)
      (matrixProductCoordinate_continuous X (fun q k l => H q k l j)
        hXc (fun q k l => hHc q k l j) r i l)
      (bilinearLeftDiffusion_matrix_coordinates X H r i l j)
  have hRI (r : Bool) (i : n) (l : p) (j : ι) :=
    continuousLocalIto_eq_of_integrand_eq (hB j) ℱ (hBa j) (hind j)
      (bilinearRightDiffusion (matrixMulCoeff r) (fun v : m × Bool => Y v.2 v.1 l)
        (fun u a => K u.2 i u.1 a) j)
      (matrixEntryCoordinate (fun t ω => asComplexMatrix (fun q i k => K q i k j) t ω *
        asComplexMatrix Y t ω) r i l)
      (bilinearRightDiffusion_adapted ℱ (matrixMulCoeff r) _ _
        (fun v => hYa v.2 v.1 l) (fun u a => hKa u.2 i u.1 a) j)
      (matrixProductCoordinate_adapted ℱ (fun q i k => K q i k j) Y
        (fun q i k => hKa q i k j) hYa r i l)
      (bilinearRightDiffusion_continuous (matrixMulCoeff r) _ _
        (fun v => hYc v.2 v.1 l) (fun u a => hKc u.2 i u.1 a) j)
      (matrixProductCoordinate_continuous (fun q i k => K q i k j) Y
        (fun q i k => hKc q i k j) hYc r i l)
      (bilinearRightDiffusion_matrix_coordinates Y K r i l j)
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr (hprod r i)))]
    with ω heq
  intro T r i l
  have h := heq r i l T
  rw [bilinearProcess_matrix_coordinates, bilinearDrift_matrix_coordinates] at h
  simpa only [hLI, hRI] using h

end MatrixBougerol.ContinuousMatrixItoProduct
