module

public import MatrixBougerol.ContinuousMatrixItoProduct

/-!
The actual continuous local Itô product rule for matrix-valued processes.
Two genuine canonical integral terms with the same real Brownian driver are
combined into the single literal matrix integrand `X * τ + σ * Y`.
No amplitude or moment hypothesis is imposed.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ComplexItoProduct MatrixBougerol.MatrixItoProduct
open MatrixBougerol.ContinuousMatrixItoProduct
open MatrixBougerol.ContinuousLocalItoLinearity MatrixBougerol.FiniteLinearItoAssembly

namespace MatrixBougerol.MatrixProcessItoProduct

lemma asComplexMatrix_coordinates {n m Ω : Type*}
    (X : ℝ≥0 → Ω → Matrix n m ℂ) :
    asComplexMatrix (fun r i k => matrixEntryCoordinate X r i k) = X := by
  funext t ω i k
  rfl

lemma matrixCoordinate_add {n m Ω : Type*}
    (X Y : ℝ≥0 → Ω → Matrix n m ℂ) (r : Bool) (i : n) (k : m) :
    matrixEntryCoordinate (fun t ω => X t ω + Y t ω) r i k =
      fun t ω => matrixEntryCoordinate X r i k t ω + matrixEntryCoordinate Y r i k t ω := by
  cases r <;> rfl

lemma matrixEntryCoordinate_adapted {n m Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Matrix n m ℂ)
    (hXa : StronglyAdapted ℱ X) (r : Bool) (i : n) (k : m) :
    StronglyAdapted ℱ (matrixEntryCoordinate X r i k) := by
  have hc : Continuous (fun A : Matrix n m ℂ => if r then (A i k).im else (A i k).re) := by
    cases r <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  exact fun t => hc.comp_stronglyMeasurable (hXa t)

lemma matrixEntryCoordinate_continuous {n m Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : ℝ≥0 → Ω → Matrix n m ℂ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (r : Bool) (i : n) (k : m) :
    ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate X r i k t ω) := by
  have hc : Continuous (fun A : Matrix n m ℂ => if r then (A i k).im else (A i k).re) := by
    cases r <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  exact hXc.mono fun _ h => hc.comp h

lemma matrixProcess_product_adapted {n m p Ω : Type*} [Fintype m] [DecidableEq m]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Matrix n m ℂ) (Y : ℝ≥0 → Ω → Matrix m p ℂ)
    (hXa : ∀ r i k, StronglyAdapted ℱ (matrixEntryCoordinate X r i k))
    (hYa : ∀ r k l, StronglyAdapted ℱ (matrixEntryCoordinate Y r k l))
    (r : Bool) (i : n) (l : p) :
    StronglyAdapted ℱ (matrixEntryCoordinate (fun t ω => X t ω * Y t ω) r i l) := by
  simpa only [asComplexMatrix_coordinates] using
    matrixProductCoordinate_adapted ℱ (fun r i k => matrixEntryCoordinate X r i k)
      (fun r k l => matrixEntryCoordinate Y r k l) hXa hYa r i l

lemma matrixProcess_product_continuous {n m p Ω : Type*} [Fintype m] [DecidableEq m]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℝ≥0 → Ω → Matrix n m ℂ) (Y : ℝ≥0 → Ω → Matrix m p ℂ)
    (hXc : ∀ r i k, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate X r i k t ω))
    (hYc : ∀ r k l, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate Y r k l t ω))
    (r : Bool) (i : n) (l : p) :
    ∀ᵐ ω ∂P, Continuous (fun t =>
      matrixEntryCoordinate (fun t ω => X t ω * Y t ω) r i l t ω) := by
  simpa only [asComplexMatrix_coordinates] using
    matrixProductCoordinate_continuous (fun r i k => matrixEntryCoordinate X r i k)
      (fun r k l => matrixEntryCoordinate Y r k l) hXc hYc r i l

lemma matrixProcess_add_adapted {n m Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X Y : ℝ≥0 → Ω → Matrix n m ℂ)
    (hXa : ∀ r i k, StronglyAdapted ℱ (matrixEntryCoordinate X r i k))
    (hYa : ∀ r i k, StronglyAdapted ℱ (matrixEntryCoordinate Y r i k))
    (r : Bool) (i : n) (k : m) :
    StronglyAdapted ℱ (matrixEntryCoordinate (fun t ω => X t ω + Y t ω) r i k) := by
  rw [matrixCoordinate_add]
  exact fun t => (hXa r i k t).add (hYa r i k t)

lemma matrixProcess_add_continuous {n m Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X Y : ℝ≥0 → Ω → Matrix n m ℂ)
    (hXc : ∀ r i k, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate X r i k t ω))
    (hYc : ∀ r i k, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate Y r i k t ω))
    (r : Bool) (i : n) (k : m) :
    ∀ᵐ ω ∂P, Continuous (fun t =>
      matrixEntryCoordinate (fun t ω => X t ω + Y t ω) r i k t ω) := by
  rw [matrixCoordinate_add]
  filter_upwards [hXc r i k, hYc r i k] with ω hx hy
  exact hx.add hy

set_option backward.isDefEq.respectTransparency false in
/-- Additivity of the genuine canonical integral on one event for all times. -/
theorem continuousLocalIto_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBa hind (fun t ω => K t ω + L t ω)
        (fun t => (hKa t).add (hLa t))
        (by filter_upwards [hKc, hLc] with ω hk hl; exact hk.add hl) t ω =
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω +
        continuousLocalIto hB ℱ hBa hind L hLa hLc t ω := by
  let F : Bool → ℝ≥0 → Ω → ℝ := fun q => if q then K else L
  have hFa (q : Bool) : StronglyAdapted ℱ (F q) := by cases q <;> assumption
  have hFc (q : Bool) : ∀ᵐ ω ∂P, Continuous (fun t => F q t ω) := by cases q <;> assumption
  have heq : finiteLinearProcess (fun _ : Bool => (1 : ℝ)) F =
      fun t ω => K t ω + L t ω := by
    funext t ω
    simp [finiteLinearProcess, F]
  have hi := continuousLocalIto_finite_linear hB ℱ hBa hind (fun _ : Bool => (1 : ℝ)) F hFa hFc
  have he := continuousLocalIto_eq_of_integrand_eq hB ℱ hBa hind _ _
    (finiteLinearProcess_adapted ℱ _ F hFa) (fun t => (hKa t).add (hLa t))
    (finiteLinearProcess_continuous _ F hFc)
    (by filter_upwards [hKc, hLc] with ω hk hl; exact hk.add hl) heq
  filter_upwards [hi] with ω hω
  intro t
  rw [he] at hω
  convert! hω t using 1
  simp [F]

lemma matrixProductDiffusion_adapted {n m p Ω : Type*} [Fintype m] [DecidableEq m]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (X σ : ℝ≥0 → Ω → Matrix n m ℂ) (Y τ : ℝ≥0 → Ω → Matrix m p ℂ)
    (hXa : ∀ r i k, StronglyAdapted ℱ (matrixEntryCoordinate X r i k))
    (hYa : ∀ r k l, StronglyAdapted ℱ (matrixEntryCoordinate Y r k l))
    (hσa : ∀ r i k, StronglyAdapted ℱ (matrixEntryCoordinate σ r i k))
    (hτa : ∀ r k l, StronglyAdapted ℱ (matrixEntryCoordinate τ r k l))
    (r : Bool) (i : n) (l : p) :
    StronglyAdapted ℱ (matrixEntryCoordinate
      (fun t ω => X t ω * τ t ω + σ t ω * Y t ω) r i l) :=
  matrixProcess_add_adapted ℱ _ _
    (matrixProcess_product_adapted ℱ X τ hXa hτa)
    (matrixProcess_product_adapted ℱ σ Y hσa hYa) r i l

lemma matrixProductDiffusion_continuous {n m p Ω : Type*} [Fintype m] [DecidableEq m]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X σ : ℝ≥0 → Ω → Matrix n m ℂ) (Y τ : ℝ≥0 → Ω → Matrix m p ℂ)
    (hXc : ∀ r i k, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate X r i k t ω))
    (hYc : ∀ r k l, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate Y r k l t ω))
    (hσc : ∀ r i k, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate σ r i k t ω))
    (hτc : ∀ r k l, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate τ r k l t ω))
    (r : Bool) (i : n) (l : p) :
    ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate
      (fun t ω => X t ω * τ t ω + σ t ω * Y t ω) r i l t ω) :=
  matrixProcess_add_continuous _ _
    (matrixProcess_product_continuous X τ hXc hτc)
    (matrixProcess_product_continuous σ Y hσc hYc) r i l

set_option backward.isDefEq.respectTransparency false in
/-- Product rule for actual matrix-valued canonical SDE representations, with
one combined canonical integral for each shared real Brownian driver. -/
theorem matrix_process_product_ito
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
    (X a : ℝ≥0 → Ω → Matrix n m ℂ) (Y b : ℝ≥0 → Ω → Matrix m p ℂ)
    (hXa : ∀ r i k, StronglyAdapted ℱ (matrixEntryCoordinate X r i k))
    (hYa : ∀ r k l, StronglyAdapted ℱ (matrixEntryCoordinate Y r k l))
    (hXc : ∀ r i k, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate X r i k t ω))
    (hYc : ∀ r k l, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate Y r k l t ω))
    (hac : ∀ r i k, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate a r i k t ω))
    (hbc : ∀ r k l, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate b r k l t ω))
    (σ : ι → ℝ≥0 → Ω → Matrix n m ℂ) (τ : ι → ℝ≥0 → Ω → Matrix m p ℂ)
    (hσa : ∀ j r i k, StronglyAdapted ℱ (matrixEntryCoordinate (σ j) r i k))
    (hτa : ∀ j r k l, StronglyAdapted ℱ (matrixEntryCoordinate (τ j) r k l))
    (hσc : ∀ j r i k, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate (σ j) r i k t ω))
    (hτc : ∀ j r k l, ∀ᵐ ω ∂P, Continuous (fun t => matrixEntryCoordinate (τ j) r k l t ω))
    (hXI : ∀ r i k S, (fun ω => matrixEntryCoordinate X r i k S ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate a r i k u.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (matrixEntryCoordinate (σ j) r i k)
        (hσa j r i k) (hσc j r i k) S ω)
    (hYI : ∀ r k l S, (fun ω => matrixEntryCoordinate Y r k l S ω -
      matrixEntryCoordinate Y r k l 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate b r k l u.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (matrixEntryCoordinate (τ j) r k l)
        (hτa j r k l) (hτc j r k l) S ω) :
    ∀ᵐ ω ∂P, ∀ T r i l,
      matrixEntryCoordinate (fun t ω => X t ω * Y t ω) r i l T ω -
        matrixEntryCoordinate (fun t ω => X t ω * Y t ω) r i l 0 ω =
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω =>
        X t ω * b t ω + a t ω * Y t ω + ∑ j, σ j t ω * τ j t ω) r i l u.toNNReal ω) +
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (matrixEntryCoordinate (fun t ω => X t ω * τ j t ω + σ j t ω * Y t ω) r i l)
        (matrixProductDiffusion_adapted ℱ X (σ j) Y (τ j) hXa hYa (hσa j) (hτa j) r i l)
        (matrixProductDiffusion_continuous X (σ j) Y (τ j) hXc hYc (hσc j) (hτc j) r i l) T ω := by
  have ha (r i k) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun u : ℝ => matrixEntryCoordinate a r i k u.toNNReal ω) volume s t :=
    (hac r i k).mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  have hb (r k l) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun u : ℝ => matrixEntryCoordinate b r k l u.toNNReal ω) volume s t :=
    (hbc r k l).mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  have hp := continuous_matrix_product_ito B hB ℱ hBa hind hcross hjoint
    (fun r i k => matrixEntryCoordinate X r i k) (fun r i k => matrixEntryCoordinate a r i k)
    (fun r k l => matrixEntryCoordinate Y r k l) (fun r k l => matrixEntryCoordinate b r k l)
    hXa hYa hXc hYc ha hb
    (fun r i k j => matrixEntryCoordinate (σ j) r i k)
    (fun r k l j => matrixEntryCoordinate (τ j) r k l)
    (fun r i k j => hσa j r i k) (fun r k l j => hτa j r k l)
    (fun r i k j => hσc j r i k) (fun r k l j => hτc j r k l) hXI hYI
  simp only [asComplexMatrix_coordinates] at hp
  have hsum (j r i l) := continuousLocalIto_add (hB j) ℱ (hBa j) (hind j)
    (matrixEntryCoordinate (fun t ω => X t ω * τ j t ω) r i l)
    (matrixEntryCoordinate (fun t ω => σ j t ω * Y t ω) r i l)
    (matrixProcess_product_adapted ℱ X (τ j) hXa (hτa j) r i l)
    (matrixProcess_product_adapted ℱ (σ j) Y (hσa j) hYa r i l)
    (matrixProcess_product_continuous X (τ j) hXc (hτc j) r i l)
    (matrixProcess_product_continuous (σ j) Y (hσc j) hYc r i l)
  simp only [← matrixCoordinate_add] at hsum
  filter_upwards [hp, ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun r =>
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hsum j r i))))] with ω hpω hsω
  intro T r i l
  rw [Finset.sum_congr rfl (fun j _ => hsω j r i l T), Finset.sum_add_distrib]
  simpa only [add_assoc] using hpω T r i l

end MatrixBougerol.MatrixProcessItoProduct
