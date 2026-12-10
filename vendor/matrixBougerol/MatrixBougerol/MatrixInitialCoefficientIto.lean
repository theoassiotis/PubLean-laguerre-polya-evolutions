module

public import MatrixBougerol.InitialCoefficientIto
public import MatrixBougerol.VariationIto

/-! Initial random matrix coefficients commute with genuine canonical local
integration on the appropriate side. Matrix multiplication order is retained;
there are no amplitude, expected-energy, or moment assumptions. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.InitialCoefficientIto MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ContinuousLocalItoLinearity MatrixBougerol.ContinuousMatrixItoProduct
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct

namespace MatrixBougerol.MatrixInitialCoefficientIto

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- A finite linear combination with arbitrary initially measurable random
coefficients, proved using the actual scalar local integrals. -/
theorem initial_finite_linear_ito {α : Type*} [Fintype α]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (c : α → ℝ) (ξ : α → Ω → ℝ) (hξ : ∀ a, StronglyMeasurable[ℱ 0] (ξ a))
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ a, StronglyAdapted ℱ (K a))
    (hKc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => K a t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto hB ℱ hBa hind
        (finiteLinearProcess c (fun a t ω => ξ a ω * K a t ω))
        (finiteLinearProcess_adapted ℱ c _
          (fun a => initial_mul_adapted ℱ (ξ a) (hξ a) (K a) (hKa a)))
        (finiteLinearProcess_continuous c _
          (fun a => initial_mul_continuous (ξ a) (K a) (hKc a))) T ω =
        ∑ a, c a * (ξ a ω * continuousLocalIto hB ℱ hBa hind (K a) (hKa a) (hKc a) T ω) := by
  have hl := continuousLocalIto_finite_linear hB ℱ hBa hind c
    (fun a t ω => ξ a ω * K a t ω)
    (fun a => initial_mul_adapted ℱ (ξ a) (hξ a) (K a) (hKa a))
    (fun a => initial_mul_continuous (ξ a) (K a) (hKc a))
  have hp a := continuousLocalIto_initial_mul hB ℱ hBa hind (ξ a) (hξ a)
    (K a) (hKa a) (hKc a)
  filter_upwards [hl, ae_all_iff.mpr hp] with ω hl hp
  intro T
  exact (hl T).trans (Finset.sum_congr rfl fun a _ => congrArg (fun x => c a*x) (hp a T))

/-- Literal real or imaginary matrix coordinate as a continuous scalar map. -/
noncomputable def entry (r : Bool) (i j : n) (A : Matrix n n ℂ) : ℝ :=
  if r then (A i j).im else (A i j).re

theorem continuous_entry (r : Bool) (i j : n) : Continuous (entry r i j) := by
  cases r <;> unfold entry <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem entry_product_expansion [Fintype n] (C A : Matrix n n ℂ)
    (r : Bool) (i j : n) :
    entry r i j (C*A) = ∑ p : n × Bool × Bool,
      complexMulCoeff r p.2.1 p.2.2 * (entry p.2.1 i p.1 C * entry p.2.2 p.1 j A) := by
  cases r <;>
    simp only [entry, Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply,
      Complex.re_sum, Complex.im_sum, Fintype.sum_prod_type, complexMulCoeff,
      Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, neg_one_mul,
      zero_add, add_zero, Complex.mul_re, Complex.mul_im]
  · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  · simp only [Bool.true_eq_false, ↓reduceIte, one_mul, Finset.sum_add_distrib]; ring

theorem left_adapted [Fintype n] (ℱ : Filtration ℝ≥0 mΩ) (C : Ω → Matrix n n ℂ)
    (hC : StronglyMeasurable[ℱ 0] C) (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) : StronglyAdapted ℱ (fun t ω => C ω * K t ω) :=
  fun t => (hC.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le))).mul (hKa t)

theorem right_adapted [Fintype n] (ℱ : Filtration ℝ≥0 mΩ) (C : Ω → Matrix n n ℂ)
    (hC : StronglyMeasurable[ℱ 0] C) (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) : StronglyAdapted ℱ (fun t ω => K t ω * C ω) :=
  fun t => (hKa t).mul (hC.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le)))

omit [IsProbabilityMeasure P] in
theorem left_continuous [Fintype n] (C : Ω → Matrix n n ℂ) (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => C ω * K t ω) :=
  hKc.mono fun _ hc => continuous_const.mul hc

omit [IsProbabilityMeasure P] in
theorem right_continuous [Fintype n] (C : Ω → Matrix n n ℂ) (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => K t ω * C ω) :=
  hKc.mono fun _ hc => hc.mul continuous_const

section Integral

variable [Fintype n] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

/-- Entrywise reconstruction of the actual matrix-valued local integral. -/
noncomputable def matrixLocalIto (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ℝ≥0 → Ω → Matrix n n ℂ :=
  asComplexMatrix fun r i j => continuousLocalIto hB ℱ hBa hind
    (matrixEntryCoordinate K r i j)
    (MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ K hKa r i j)
    (MatrixProcessItoProduct.matrixEntryCoordinate_continuous K hKc r i j)

omit [Fintype n] in
theorem entry_matrixLocalIto (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (r : Bool) (i j : n) (T : ℝ≥0) (ω : Ω) :
    entry r i j (matrixLocalIto hB ℱ hBa hind K hKa hKc T ω) =
      continuousLocalIto hB ℱ hBa hind (matrixEntryCoordinate K r i j)
        (MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ K hKa r i j)
        (MatrixProcessItoProduct.matrixEntryCoordinate_continuous K hKc r i j) T ω := by
  cases r <;> rfl

/-- Genuine left matrix pullout, retaining the matrix multiplication order. -/
theorem matrixLocalIto_initial_left (C : Ω → Matrix n n ℂ)
    (hC : StronglyMeasurable[ℱ 0] C) (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixLocalIto hB ℱ hBa hind (fun t ω => C ω * K t ω)
        (left_adapted ℱ C hC K hKa) (left_continuous C K hKc) T ω =
      C ω * matrixLocalIto hB ℱ hBa hind K hKa hKc T ω := by
  let ξ := fun (i : n) (p : n × Bool × Bool) ω => entry p.2.1 i p.1 (C ω)
  let F := fun (j : n) (p : n × Bool × Bool) => matrixEntryCoordinate K p.2.2 p.1 j
  have hξ i p : StronglyMeasurable[ℱ 0] (ξ i p) :=
    (continuous_entry p.2.1 i p.1).comp_stronglyMeasurable hC
  have hFa j p : StronglyAdapted ℱ (F j p) :=
    MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ K hKa p.2.2 p.1 j
  have hFc j p : ∀ᵐ ω ∂P, Continuous (fun t => F j p t ω) :=
    MatrixProcessItoProduct.matrixEntryCoordinate_continuous K hKc p.2.2 p.1 j
  let c := fun r (p : n × Bool × Bool) => complexMulCoeff r p.2.1 p.2.2
  have hl r i j := initial_finite_linear_ito hB ℱ hBa hind (c r) (ξ i) (hξ i) (F j) (hFa j) (hFc j)
  have heq r i j : finiteLinearProcess (c r) (fun p t ω => ξ i p ω * F j p t ω) =
      matrixEntryCoordinate (fun t ω => C ω * K t ω) r i j := by
    funext t ω
    exact (entry_product_expansion (C ω) (K t ω) r i j).symm
  have hi r i j := continuousLocalIto_eq_of_integrand_eq hB ℱ hBa hind _ _
    (finiteLinearProcess_adapted ℱ (c r) _
      (fun p => initial_mul_adapted ℱ (ξ i p) (hξ i p) (F j p) (hFa j p)))
    (MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ _ (left_adapted ℱ C hC K hKa) r i j)
    (finiteLinearProcess_continuous (c r) _
      (fun p => initial_mul_continuous (ξ i p) (F j p) (hFc j p)))
    (MatrixProcessItoProduct.matrixEntryCoordinate_continuous _ (left_continuous C K hKc) r i j)
    (heq r i j)
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (hl r i)] with ω hl
  intro T
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · have h := hl false i j T
    rw [hi false i j] at h
    have hex := entry_product_expansion (C ω) (matrixLocalIto hB ℱ hBa hind K hKa hKc T ω) false i j
    simp only [entry_matrixLocalIto] at hex
    exact h.trans hex.symm
  · have h := hl true i j T
    rw [hi true i j] at h
    have hex := entry_product_expansion (C ω) (matrixLocalIto hB ℱ hBa hind K hKa hKc T ω) true i j
    simp only [entry_matrixLocalIto] at hex
    exact h.trans hex.symm

/-- The real expansion arranged with the right initial matrix coefficient
first in each scalar product; matrix order is still K*C. -/
theorem entry_right_product_expansion (C A : Matrix n n ℂ)
    (r : Bool) (i j : n) :
    entry r i j (A*C) = ∑ p : n × Bool × Bool,
      complexMulCoeff r p.2.1 p.2.2 * (entry p.2.2 p.1 j C * entry p.2.1 i p.1 A) := by
  rw [entry_product_expansion]
  exact Finset.sum_congr rfl fun p _ => by rw [mul_comm (entry p.2.1 i p.1 A)]

/-- Genuine right matrix pullout, with the random coefficient remaining on
the right. It is not commuted past the matrix-valued integral. -/
theorem matrixLocalIto_initial_right (C : Ω → Matrix n n ℂ)
    (hC : StronglyMeasurable[ℱ 0] C) (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixLocalIto hB ℱ hBa hind (fun t ω => K t ω * C ω)
        (right_adapted ℱ C hC K hKa) (right_continuous C K hKc) T ω =
      matrixLocalIto hB ℱ hBa hind K hKa hKc T ω * C ω := by
  let ξ := fun (j : n) (p : n × Bool × Bool) ω => entry p.2.2 p.1 j (C ω)
  let F := fun (i : n) (p : n × Bool × Bool) => matrixEntryCoordinate K p.2.1 i p.1
  have hξ j p : StronglyMeasurable[ℱ 0] (ξ j p) :=
    (continuous_entry p.2.2 p.1 j).comp_stronglyMeasurable hC
  have hFa i p : StronglyAdapted ℱ (F i p) :=
    MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ K hKa p.2.1 i p.1
  have hFc i p : ∀ᵐ ω ∂P, Continuous (fun t => F i p t ω) :=
    MatrixProcessItoProduct.matrixEntryCoordinate_continuous K hKc p.2.1 i p.1
  let c := fun r (p : n × Bool × Bool) => complexMulCoeff r p.2.1 p.2.2
  have hl r i j := initial_finite_linear_ito hB ℱ hBa hind (c r) (ξ j) (hξ j) (F i) (hFa i) (hFc i)
  have heq r i j : finiteLinearProcess (c r) (fun p t ω => ξ j p ω * F i p t ω) =
      matrixEntryCoordinate (fun t ω => K t ω * C ω) r i j := by
    funext t ω
    exact (entry_right_product_expansion (C ω) (K t ω) r i j).symm
  have hi r i j := continuousLocalIto_eq_of_integrand_eq hB ℱ hBa hind _ _
    (finiteLinearProcess_adapted ℱ (c r) _
      (fun p => initial_mul_adapted ℱ (ξ j p) (hξ j p) (F i p) (hFa i p)))
    (MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ _ (right_adapted ℱ C hC K hKa) r i j)
    (finiteLinearProcess_continuous (c r) _
      (fun p => initial_mul_continuous (ξ j p) (F i p) (hFc i p)))
    (MatrixProcessItoProduct.matrixEntryCoordinate_continuous _ (right_continuous C K hKc) r i j)
    (heq r i j)
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (hl r i)] with ω hl
  intro T
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · have h := hl false i j T
    rw [hi false i j] at h
    have hex := entry_right_product_expansion (C ω) (matrixLocalIto hB ℱ hBa hind K hKa hKc T ω) false i j
    simp only [entry_matrixLocalIto] at hex
    exact h.trans hex.symm
  · have h := hl true i j T
    rw [hi true i j] at h
    have hex := entry_right_product_expansion (C ω) (matrixLocalIto hB ℱ hBa hind K hKa hKc T ω) true i j
    simp only [entry_matrixLocalIto] at hex
    exact h.trans hex.symm

end Integral

end MatrixBougerol.MatrixInitialCoefficientIto
