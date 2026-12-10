module

public import MatrixBougerol.ContinuousMatrixItoProduct
public import MatrixBougerol.MultiplicativeInverseCoordinates
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse








@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.ContinuousMatrixItoProduct
open MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.FiniteLinearItoAssembly

namespace MatrixBougerol.JointMultiplicativeProduct

/-- Opposite genuine integrands have cancelling genuine local integrals. -/
theorem continuousLocalIto_add_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) (hKL : ∀ t ω, K t ω + L t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω +
        continuousLocalIto hB ℱ hBa hind L hLa hLc t ω = 0 := by
  let F : Bool → ℝ≥0 → Ω → ℝ := fun q => if q then K else L
  have hFa (q : Bool) : StronglyAdapted ℱ (F q) := by cases q <;> assumption
  have hFc (q : Bool) : ∀ᵐ ω ∂P, Continuous (fun t => F q t ω) := by cases q <;> assumption
  let E : Empty → ℝ≥0 → Ω → ℝ := Empty.elim
  have hEa (q : Empty) : StronglyAdapted ℱ (E q) := q.elim
  have hEc (q : Empty) : ∀ᵐ ω ∂P, Continuous (fun t => E q t ω) := q.elim
  have heq : finiteLinearProcess (fun _ : Bool => (1 : ℝ)) F =
      finiteLinearProcess (fun _ : Empty => (1 : ℝ)) E := by
    funext t ω
    simp only [finiteLinearProcess, F, Fintype.sum_bool, one_mul]
    exact hKL t ω
  have hi := continuousLocalIto_finite_linear hB ℱ hBa hind (fun _ : Bool => (1 : ℝ)) F hFa hFc
  have hz := continuousLocalIto_finite_linear hB ℱ hBa hind (fun _ : Empty => (1 : ℝ)) E hEa hEc
  have he := continuousLocalIto_eq_of_integrand_eq hB ℱ hBa hind _ _
    (finiteLinearProcess_adapted ℱ _ F hFa) (finiteLinearProcess_adapted ℱ _ E hEa)
    (finiteLinearProcess_continuous _ F hFc) (finiteLinearProcess_continuous _ E hEc) heq
  filter_upwards [hi, hz] with ω hω hzω
  intro t
  have h := (hω t).symm.trans ((congrFun (congrFun he t) ω).trans (hzω t))
  simpa [F, Fintype.sum_bool] using h

set_option backward.isDefEq.respectTransparency false in



theorem joint_solution_product_eq_one
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (Z : ℝ≥0 → Ω → Bool → n × n × Bool → ℝ)
    (hZa : StronglyAdapted ℱ Z) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZ0 : ∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1)
    (hZI : ∀ b c S, (fun ω => Z S ω b c - Z 0 ω b c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), jointDriftCoordinates ν (Z u.toNNReal ω) b c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => jointDiffusionCoordinates j (Z t ω) b c)
        (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) S ω) :
    ∀ᵐ ω ∂P, ∀ t,
      matrixOfCoordinates (Z t ω true) * matrixOfCoordinates (Z t ω false) = 1 := by
  let X := fun (r : Bool) (i k : n) t ω => Z t ω true (i,k,r)
  let Y := fun (r : Bool) (i k : n) t ω => Z t ω false (i,k,r)
  let a := fun (r : Bool) (i k : n) t ω => jointDriftCoordinates ν (Z t ω) true (i,k,r)
  let b := fun (r : Bool) (i k : n) t ω => jointDriftCoordinates ν (Z t ω) false (i,k,r)
  let K := fun (r : Bool) (i k : n) j t ω => jointDiffusionCoordinates j (Z t ω) true (i,k,r)
  let H := fun (r : Bool) (i k : n) j t ω => jointDiffusionCoordinates j (Z t ω) false (i,k,r)
  have hXa r i k : StronglyAdapted ℱ (X r i k) := fun t =>
    (continuous_apply (i,k,r)).comp_stronglyMeasurable ((continuous_apply true).comp_stronglyMeasurable (hZa t))
  have hYa r i k : StronglyAdapted ℱ (Y r i k) := fun t =>
    (continuous_apply (i,k,r)).comp_stronglyMeasurable ((continuous_apply false).comp_stronglyMeasurable (hZa t))
  have hXc r i k : ∀ᵐ ω ∂P, Continuous (fun t => X r i k t ω) :=
    hZc.mono fun _ hc => (continuous_apply (i,k,r)).comp ((continuous_apply true).comp hc)
  have hYc r i k : ∀ᵐ ω ∂P, Continuous (fun t => Y r i k t ω) :=
    hZc.mono fun _ hc => (continuous_apply (i,k,r)).comp ((continuous_apply false).comp hc)
  have hKa r i k j : StronglyAdapted ℱ (K r i k j) := fun t =>
    (lipschitzWith_jointDiffusionCoordinate j (i,k,r) true).continuous.comp_stronglyMeasurable (hZa t)
  have hHa r i k j : StronglyAdapted ℱ (H r i k j) := fun t =>
    (lipschitzWith_jointDiffusionCoordinate j (i,k,r) false).continuous.comp_stronglyMeasurable (hZa t)
  have hKc r i k j : ∀ᵐ ω ∂P, Continuous (fun t => K r i k j t ω) :=
    hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j (i,k,r) true).continuous.comp hc
  have hHc r i k j : ∀ᵐ ω ∂P, Continuous (fun t => H r i k j t ω) :=
    hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j (i,k,r) false).continuous.comp hc
  have ha r i k : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun u : ℝ => a r i k u.toNNReal ω) volume s t := by
    filter_upwards [hZc] with ω hc
    exact fun s t => (((lipschitzWith_jointDriftCoordinate ν true (i,k,r)).continuous.comp hc).comp
      continuous_real_toNNReal).intervalIntegrable s t
  have hb r i k : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun u : ℝ => b r i k u.toNNReal ω) volume s t := by
    filter_upwards [hZc] with ω hc
    exact fun s t => (((lipschitzWith_jointDriftCoordinate ν false (i,k,r)).continuous.comp hc).comp
      continuous_real_toNNReal).intervalIntegrable s t
  have hp := continuous_matrix_product_ito B hB ℱ hBa hind hcross hjoint X a Y b
    hXa hYa hXc hYc ha hb K H hKa hHa hKc hHc
    (fun r i k => hZI true (i,k,r)) (fun r i k => hZI false (i,k,r))
  let L := fun j r i k => matrixEntryCoordinate (fun t ω => asComplexMatrix X t ω *
    asComplexMatrix (fun q k l => H q k l j) t ω) r i k
  let R := fun j r i k => matrixEntryCoordinate (fun t ω =>
    asComplexMatrix (fun q i k => K q i k j) t ω * asComplexMatrix Y t ω) r i k
  have hLa j r i k := matrixProductCoordinate_adapted ℱ X (fun q k l => H q k l j)
    hXa (fun q k l => hHa q k l j) r i k
  have hRa j r i k := matrixProductCoordinate_adapted ℱ (fun q i k => K q i k j) Y
    (fun q i k => hKa q i k j) hYa r i k
  have hLc j r i k := matrixProductCoordinate_continuous X (fun q k l => H q k l j)
    hXc (fun q k l => hHc q k l j) r i k
  have hRc j r i k := matrixProductCoordinate_continuous (fun q i k => K q i k j) Y
    (fun q i k => hKc q i k j) hYc r i k
  have hcancel j r i k := continuousLocalIto_add_eq_zero (hB j) ℱ (hBa j) (hind j)
    (L j r i k) (R j r i k) (hLa j r i k) (hRa j r i k) (hLc j r i k) (hRc j r i k) (by
      intro t ω
      change complexCoordinate (fun t ω => _) r t ω + complexCoordinate (fun t ω => _) r t ω = 0
      have he : asComplexMatrix X t ω * asComplexMatrix (fun q k l => H q k l j) t ω +
          asComplexMatrix (fun q i k => K q i k j) t ω * asComplexMatrix Y t ω = 0 := by
        change matrixOfCoordinates (Z t ω true) * matrixOfCoordinates (jointDiffusionCoordinates j (Z t ω) false) +
          matrixOfCoordinates (jointDiffusionCoordinates j (Z t ω) true) * matrixOfCoordinates (Z t ω false) = 0
        rw [matrixOfCoordinates_jointDiffusion_M, matrixOfCoordinates_jointDiffusion_K]
        simp [Matrix.mul_assoc]
      have he' := congrArg (fun A : Matrix n n ℂ => A i k) he
      cases r
      · simpa only [complexCoordinate, Bool.false_eq_true, ↓reduceIte, Matrix.add_apply, Matrix.zero_apply, Complex.add_re, Complex.zero_re] using
          congrArg Complex.re he'
      · simpa only [complexCoordinate, Bool.false_eq_true, ↓reduceIte, Matrix.add_apply, Matrix.zero_apply, Complex.add_im, Complex.zero_im] using
          congrArg Complex.im he')
  have hd (t : ℝ≥0) (ω : Ω) : asComplexMatrix X t ω * asComplexMatrix b t ω +
      asComplexMatrix a t ω * asComplexMatrix Y t ω +
      ∑ j, asComplexMatrix (fun q i k => K q i k j) t ω *
        asComplexMatrix (fun q k l => H q k l j) t ω = 0 := by
    change matrixOfCoordinates (Z t ω true) * matrixOfCoordinates (jointDriftCoordinates ν (Z t ω) false) +
      matrixOfCoordinates (jointDriftCoordinates ν (Z t ω) true) * matrixOfCoordinates (Z t ω false) +
      ∑ j, matrixOfCoordinates (jointDiffusionCoordinates j (Z t ω) true) *
        matrixOfCoordinates (jointDiffusionCoordinates j (Z t ω) false) = 0
    simp only [matrixOfCoordinates_jointDrift, Bool.false_eq_true, ↓reduceIte,
      matrixOfCoordinates_jointDiffusion_M, matrixOfCoordinates_jointDiffusion_K]
    have hq := joint_quadratic_cancellation (matrixOfCoordinates (Z t ω true)) (matrixOfCoordinates (Z t ω false))
    have hqR : ∑ j, (InverseAlgebra.noiseScale • (matrixOfCoordinates (Z t ω true) * NoiseAlgebra.direction j)) *
        ((-InverseAlgebra.noiseScale) • (NoiseAlgebra.direction j * matrixOfCoordinates (Z t ω false))) = 0 := by
      exact_mod_cast hq
    rw [hqR]
    simp
  have hcan := ae_all_iff.mpr fun j => ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (hcancel j r i)
  filter_upwards [hp, hcan, hZ0] with ω hpω hcω h0ω
  intro t
  ext i k
  apply Complex.ext
  all_goals
    have he (r : Bool) := hpω t r i k
    have hz (r : Bool) : (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (L j r i k) (hLa j r i k) (hLc j r i k) t ω) +
        ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
          (R j r i k) (hRa j r i k) (hRc j r i k) t ω = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => hcω j r i k t
  · have h := he false
    simp only [hd, matrixEntryCoordinate, complexCoordinate, Matrix.zero_apply,
      Complex.zero_re, Bool.false_eq_true, ↓reduceIte, integral_zero, zero_add] at h
    have hi := congrArg (fun A : Matrix n n ℂ => (A i k).re) (by rw [h0ω true, h0ω false, Matrix.one_mul] :
      matrixOfCoordinates (Z 0 ω true) * matrixOfCoordinates (Z 0 ω false) = 1)
    change ((matrixOfCoordinates (Z t ω true) * matrixOfCoordinates (Z t ω false)) i k).re -
      ((matrixOfCoordinates (Z 0 ω true) * matrixOfCoordinates (Z 0 ω false)) i k).re = _ at h
    have hz' := hz false
    simp only [L, R, matrixEntryCoordinate] at hz'
    linarith
  · have h := he true
    simp only [hd, matrixEntryCoordinate, complexCoordinate, Matrix.zero_apply,
      Complex.zero_im, ↓reduceIte, integral_zero, zero_add] at h
    have hi := congrArg (fun A : Matrix n n ℂ => (A i k).im) (by rw [h0ω true, h0ω false, Matrix.one_mul] :
      matrixOfCoordinates (Z 0 ω true) * matrixOfCoordinates (Z 0 ω false) = 1)
    change ((matrixOfCoordinates (Z t ω true) * matrixOfCoordinates (Z t ω false)) i k).im -
      ((matrixOfCoordinates (Z 0 ω true) * matrixOfCoordinates (Z 0 ω false)) i k).im = _ at h
    have hz' := hz true
    simp only [L, R, matrixEntryCoordinate] at hz'
    linarith

/-- The actual joint solution is invertible and its second component equals the matrix inverse. -/
theorem joint_solution_inverse
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (Z : ℝ≥0 → Ω → Bool → n × n × Bool → ℝ)
    (hZa : StronglyAdapted ℱ Z) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZ0 : ∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1)
    (hZI : ∀ b c S, (fun ω => Z S ω b c - Z 0 ω b c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), jointDriftCoordinates ν (Z u.toNNReal ω) b c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => jointDiffusionCoordinates j (Z t ω) b c)
        (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) S ω) :
    ∀ᵐ ω ∂P, ∀ t,
      IsUnit (matrixOfCoordinates (Z t ω true)) ∧
      matrixOfCoordinates (Z t ω false) = (matrixOfCoordinates (Z t ω true))⁻¹ := by
  filter_upwards [joint_solution_product_eq_one B hB ℱ hBa hind hcross hjoint ν Z hZa hZc hZ0 hZI]
    with ω hω
  intro t
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse (hω t)),
    (Matrix.inv_eq_right_inv (hω t)).symm⟩

end MatrixBougerol.JointMultiplicativeProduct
