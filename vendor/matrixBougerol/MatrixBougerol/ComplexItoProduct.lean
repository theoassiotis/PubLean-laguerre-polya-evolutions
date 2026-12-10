module

public import MatrixBougerol.FiniteBilinearIto
public import Mathlib.Analysis.Complex.Basic

/-! Genuine complex product Itô calculus via its two real coordinates. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.FiniteBilinearIto

namespace MatrixBougerol.ComplexItoProduct

/-- False is the real coordinate and true is the imaginary coordinate. -/
noncomputable def complexCoordinate {Ω : Type*} (Z : ℝ≥0 → Ω → ℂ)
    (r : Bool) (t : ℝ≥0) (ω : Ω) : ℝ := if r then (Z t ω).im else (Z t ω).re

/-- Literal reconstruction from two scalar processes. -/
noncomputable def asComplex {Ω : Type*} (X : Bool → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℂ := ⟨X false t ω, X true t ω⟩

lemma complexCoordinate_asComplex {Ω : Type*} (X : Bool → ℝ≥0 → Ω → ℝ) (r : Bool) :
    complexCoordinate (asComplex X) r = X r := by
  cases r <;> rfl

lemma asComplex_complexCoordinate {Ω : Type*} (Z : ℝ≥0 → Ω → ℂ) :
    asComplex (complexCoordinate Z) = Z := by
  funext t ω
  rfl

/-- The real bilinear coefficient matrix of the selected complex-product coordinate. -/
noncomputable def complexMulCoeff (r i j : Bool) : ℝ :=
  if r then (if i = j then 0 else 1)
  else (if i then (if j then -1 else 0) else (if j then 0 else 1))

lemma bilinearProcess_complex_coordinates {Ω : Type*}
    (X Y : Bool → ℝ≥0 → Ω → ℝ) (r : Bool) :
    bilinearProcess (complexMulCoeff r) X Y =
      complexCoordinate (fun t ω => asComplex X t ω * asComplex Y t ω) r := by
  funext t ω
  cases r <;>
    simp [bilinearProcess, Fintype.sum_prod_type, complexMulCoeff, complexCoordinate,
      asComplex, Complex.mul_re, Complex.mul_im] <;> ring

lemma bilinearLeftDiffusion_complex_coordinates {ι Ω : Type*}
    (X : Bool → ℝ≥0 → Ω → ℝ) (H : Bool → ι → ℝ≥0 → Ω → ℝ) (j : ι) (r : Bool) :
    bilinearLeftDiffusion (complexMulCoeff r) X H j =
      complexCoordinate (fun t ω => asComplex X t ω * asComplex (fun q => H q j) t ω) r := by
  exact bilinearProcess_complex_coordinates X (fun q => H q j) r

lemma bilinearRightDiffusion_complex_coordinates {ι Ω : Type*}
    (Y : Bool → ℝ≥0 → Ω → ℝ) (K : Bool → ι → ℝ≥0 → Ω → ℝ) (j : ι) (r : Bool) :
    bilinearRightDiffusion (complexMulCoeff r) Y K j =
      complexCoordinate (fun t ω => asComplex (fun q => K q j) t ω * asComplex Y t ω) r := by
  funext t ω
  cases r <;>
    simp [bilinearRightDiffusion, Fintype.sum_prod_type, complexMulCoeff, complexCoordinate,
      asComplex, Complex.mul_re, Complex.mul_im] <;> ring

lemma bilinearDrift_complex_coordinates {ι Ω : Type*} [Fintype ι]
    (X a Y b : Bool → ℝ≥0 → Ω → ℝ)
    (K H : Bool → ι → ℝ≥0 → Ω → ℝ) (r : Bool) :
    bilinearDrift (complexMulCoeff r) X a Y b K H =
      complexCoordinate (fun t ω => asComplex X t ω * asComplex b t ω +
        asComplex a t ω * asComplex Y t ω +
          ∑ j, asComplex (fun q => K q j) t ω * asComplex (fun q => H q j) t ω) r := by
  funext t ω
  cases r <;>
    simp [bilinearDrift, Fintype.sum_prod_type, complexMulCoeff, complexCoordinate,
      asComplex, Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib,
      Finset.sum_sub_distrib] <;> ring

set_option backward.isDefEq.respectTransparency false in
lemma complex_product_drift_intervalIntegrable {ι Ω : Type*} [Fintype ι]
    (X a Y b : Bool → ℝ≥0 → Ω → ℝ) (K H : Bool → ι → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hXc : ∀ r, Continuous (fun t => X r t ω))
    (hYc : ∀ r, Continuous (fun t => Y r t ω))
    (ha : ∀ r s t, IntervalIntegrable (fun u : ℝ => a r u.toNNReal ω) volume s t)
    (hb : ∀ r s t, IntervalIntegrable (fun u : ℝ => b r u.toNNReal ω) volume s t)
    (hKc : ∀ r j, Continuous (fun t => K r j t ω))
    (hHc : ∀ r j, Continuous (fun t => H r j t ω)) (r : Bool) (s t : ℝ) :
    IntervalIntegrable (fun u : ℝ => complexCoordinate (fun v ω =>
      asComplex X v ω * asComplex b v ω + asComplex a v ω * asComplex Y v ω +
        ∑ j, asComplex (fun q => K q j) v ω * asComplex (fun q => H q j) v ω) r u.toNNReal ω)
      volume s t := by
  rw [← bilinearDrift_complex_coordinates]
  let f := fun (p : Bool × Bool) (u : ℝ) => complexMulCoeff r p.1 p.2 *
    (X p.1 u.toNNReal ω * b p.2 u.toNNReal ω +
      Y p.2 u.toNNReal ω * a p.1 u.toNNReal ω +
        ∑ j, K p.1 j u.toNNReal ω * H p.2 j u.toNNReal ω)
  have hi (p : Bool × Bool) : IntervalIntegrable (f p) volume s t := by
    apply IntervalIntegrable.const_mul
    have h₁ := (hb p.2 s t).continuousOn_mul
      ((hXc p.1).comp continuous_real_toNNReal).continuousOn
    have h₂ := (ha p.1 s t).continuousOn_mul
      ((hYc p.2).comp continuous_real_toNNReal).continuousOn
    have hc : Continuous (fun u : ℝ => ∑ j,
        K p.1 j u.toNNReal ω * H p.2 j u.toNNReal ω) :=
      continuous_finsetSum _ (fun j _ =>
        ((hKc p.1 j).comp continuous_real_toNNReal).mul
          ((hHc p.2 j).comp continuous_real_toNNReal))
    exact (h₁.add h₂).add (hc.intervalIntegrable s t)
  convert! IntervalIntegrable.sum Finset.univ (fun p _ => hi p) using 1

set_option backward.isDefEq.respectTransparency false in
/-- A genuine complex product rule, retaining both real-coordinate integral classes. -/
theorem bounded_complex_product_ito
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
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
    (X a Y b : Bool → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ r, StronglyAdapted ℱ (X r)) (hYa : ∀ r, StronglyAdapted ℱ (Y r))
    (hXc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t => X r t ω))
    (hYc : ∀ r, ∀ᵐ ω ∂P, Continuous (fun t => Y r t ω))
    (ha : ∀ r, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun u : ℝ => a r u.toNNReal ω) volume s t)
    (hb : ∀ r, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun u : ℝ => b r u.toNNReal ω) volume s t)
    (K H : Bool → ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ r j, StronglyAdapted ℱ (K r j)) (hHa : ∀ r j, StronglyAdapted ℱ (H r j))
    (hKc : ∀ r j, ∀ᵐ ω ∂P, Continuous (fun t => K r j t ω))
    (hHc : ∀ r j, ∀ᵐ ω ∂P, Continuous (fun t => H r j t ω))
    (CX CY : Bool → ℝ≥0) (CK CH : Bool → ι → ℝ≥0)
    (hXb : ∀ r, ∀ᵐ ω ∂P, ∀ t, ‖X r t ω‖ ≤ (CX r : ℝ))
    (hYb : ∀ r, ∀ᵐ ω ∂P, ∀ t, ‖Y r t ω‖ ≤ (CY r : ℝ))
    (hKb : ∀ r j, ∀ᵐ ω ∂P, ∀ t, ‖K r j t ω‖ ≤ (CK r j : ℝ))
    (hHb : ∀ r j, ∀ᵐ ω ∂P, ∀ t, ‖H r j t ω‖ ≤ (CH r j : ℝ))
    (I J : Bool → ι → ℝ≥0 → Ω → ℝ)
    (hI : ∀ r j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K r j) S ∧
        I r j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (hJ : ∀ r j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (H r j) S ∧
        J r j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (hXI : ∀ r S, (fun ω => X r S ω - X r 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), a r u.toNNReal ω) =ᵐ[P] fun ω => ∑ j, I r j S ω)
    (hYJ : ∀ r S, (fun ω => Y r S ω - Y r 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), b r u.toNNReal ω) =ᵐ[P] fun ω => ∑ j, J r j S ω) :
    ∃ L R : ι → ℝ≥0 → Ω → ℂ,
      (∀ j r, StronglyAdapted ℱ (complexCoordinate (L j) r) ∧
        Martingale (complexCoordinate (L j) r) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => complexCoordinate (L j) r t ω)) ∧
        (∀ t, MemLp (complexCoordinate (L j) r t) 2 P) ∧
        ∀ T, ∃ G : predictableL2Closure ℱ P,
          (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (complexCoordinate (fun t ω => asComplex X t ω * asComplex (fun q => H q j) t ω) r) T ∧
          complexCoordinate (L j) r T =ᵐ[P]
            itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G) ∧
      (∀ j r, StronglyAdapted ℱ (complexCoordinate (R j) r) ∧
        Martingale (complexCoordinate (R j) r) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => complexCoordinate (R j) r t ω)) ∧
        (∀ t, MemLp (complexCoordinate (R j) r t) 2 P) ∧
        ∀ T, ∃ G : predictableL2Closure ℱ P,
          (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (complexCoordinate (fun t ω => asComplex (fun q => K q j) t ω * asComplex Y t ω) r) T ∧
          complexCoordinate (R j) r T =ᵐ[P]
            itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G) ∧
      ∀ᵐ ω ∂P, ∀ T r,
        complexCoordinate (fun t ω => asComplex X t ω * asComplex Y t ω) r T ω -
          complexCoordinate (fun t ω => asComplex X t ω * asComplex Y t ω) r 0 ω =
        (∫ u in Ioc (0 : ℝ) (T : ℝ), complexCoordinate (fun t ω =>
          asComplex X t ω * asComplex b t ω + asComplex a t ω * asComplex Y t ω +
            ∑ j, asComplex (fun q => K q j) t ω * asComplex (fun q => H q j) t ω) r u.toNNReal ω) +
          (∑ j, complexCoordinate (L j) r T ω) + ∑ j, complexCoordinate (R j) r T ω := by
  classical
  have hprod (r : Bool) := bounded_finite_bilinear_ito B hB ℱ hBa hind hcross hjoint
    (complexMulCoeff r) X a Y b hXa hYa hXc hYc ha hb K H hKa hHa hKc hHc
    CX CY CK CH hXb hYb hKb hHb I J hI hJ hXI hYJ
  choose P₁ Q₁ hP hQ hEq using hprod
  let L := fun j => asComplex (fun r => P₁ r j)
  let R := fun j => asComplex (fun r => Q₁ r j)
  refine ⟨L, R, ?_, ?_, ?_⟩
  · intro j r
    simpa only [L, complexCoordinate_asComplex,
      bilinearLeftDiffusion_complex_coordinates] using hP r j
  · intro j r
    simpa only [R, complexCoordinate_asComplex,
      bilinearRightDiffusion_complex_coordinates] using hQ r j
  · filter_upwards [ae_all_iff.mpr hEq] with ω heq
    intro T r
    have h := heq r T
    rw [bilinearProcess_complex_coordinates, bilinearDrift_complex_coordinates] at h
    simpa only [L, R, complexCoordinate_asComplex] using h

end MatrixBougerol.ComplexItoProduct
