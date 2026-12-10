module

public import OrbitalBeta.Foundations.DunklAnalyticLinearity
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.MvPolynomial.Eval

/-! The actual global Dunkl operators on the span of constructed Taylor kernels.
The operators are restrictions of the derivative-plus-integral operator, not
spectrally defined substitutes. Their proved commutation constructs polynomial
evaluation in actual endomorphisms. No Bessel uniqueness or orbital claim follows. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators IsMulCommutative
namespace OrbitalBeta.Foundations
variable {σ ι : Type*} [Fintype σ] [DecidableEq σ]

/-- The actual complex span of a family of constructed Taylor kernels.
Every vector is a finite combination; finiteness of the indexing type is unnecessary. -/
def dunklKernelSpan (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ) :
    Submodule ℂ ((σ → ℂ) → ℂ) :=
  Submodule.span ℂ (Set.range fun s => dunklTaylorSum κ hκ (A s))

/-- An actual kernel, as an element of its generated function subspace. -/
def dunklKernelSpanGenerator (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ) (s : ι) :
    dunklKernelSpan κ hκ A :=
  ⟨dunklTaylorSum κ hκ (A s), Submodule.subset_span (Set.mem_range_self s)⟩

@[simp] lemma dunklKernelSpanGenerator_apply (κ : ℝ) (hκ : 0 ≤ κ)
    (A : ι → σ → ℝ) (s : ι) (z : σ → ℂ) :
    (dunklKernelSpanGenerator κ hκ A s : (σ → ℂ) → ℂ) z =
      dunklTaylorSum κ hκ (A s) z := rfl

/-- Every actual span element is complex differentiable with continuous ordinary derivative. -/
theorem dunklKernelSpan_regularity (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ)
    (f : (σ → ℂ) → ℂ) (hf : f ∈ dunklKernelSpan κ hκ A) :
    Differentiable ℂ f ∧ Continuous (fun z => fderiv ℂ f z) := by
  change f ∈ Submodule.span ℂ (Set.range fun s => dunklTaylorSum κ hκ (A s)) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨s,rfl⟩ := hf
      exact ⟨differentiable_dunklTaylorSum κ hκ (A s),
        continuous_fderiv_dunklTaylorSum κ hκ (A s)⟩
  | zero =>
      constructor
      · exact differentiable_const _
      · simpa only [fderiv_zero, Pi.zero_apply] using
          (continuous_const : Continuous (fun _ : σ → ℂ => (0 : (σ → ℂ) →L[ℂ] ℂ)))
  | add f g hf hg ihf ihg =>
      exact ⟨ihf.1.add ihg.1, continuous_fderiv_add f g ihf.1 ihg.1 ihf.2 ihg.2⟩
  | smul c f hf ih =>
      constructor
      · exact ih.1.const_smul c
      · have he : (fun z => fderiv ℂ (c • f) z) = fun z => c • fderiv ℂ f z := by
          exact congrArg (fun g => fun z => g z) (fderiv_const_smul_field (𝕜 := ℂ) (R := ℂ) (f := f) c)
        rw [he]
        exact (continuous_const : Continuous (fun _ : σ → ℂ => c)).smul ih.2

theorem differentiable_dunklKernelSpan (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ)
    (f : dunklKernelSpan κ hκ A) : Differentiable ℂ f.val :=
  (dunklKernelSpan_regularity κ hκ A f.val f.property).1

theorem continuous_fderiv_dunklKernelSpan (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ)
    (f : dunklKernelSpan κ hκ A) : Continuous (fun z => fderiv ℂ f.val z) :=
  (dunklKernelSpan_regularity κ hκ A f.val f.property).2

theorem continuous_dunklKernelSpan (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ)
    (f : dunklKernelSpan κ hκ A) : Continuous f.val :=
  (differentiable_dunklKernelSpan κ hκ A f).continuous

/-- Closure under the actual global integral Dunkl operator. -/
theorem dunklAnalytic_mem_dunklKernelSpan (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ)
    (i : σ) (f : (σ → ℂ) → ℂ) (hf : f ∈ dunklKernelSpan κ hκ A) :
    dunklAnalytic κ i f ∈ dunklKernelSpan κ hκ A := by
  change f ∈ Submodule.span ℂ (Set.range fun s => dunklTaylorSum κ hκ (A s)) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨s,rfl⟩ := hf
      have he : dunklAnalytic κ i (dunklTaylorSum κ hκ (A s)) =
          (A s i : ℂ) • dunklTaylorSum κ hκ (A s) :=
        funext fun z => dunklAnalytic_dunklTaylorSum κ hκ (A s) i z
      rw [he]
      exact (dunklKernelSpan κ hκ A).smul_mem _ (Submodule.subset_span (Set.mem_range_self s))
  | zero =>
      have he : dunklAnalytic κ i (0 : (σ → ℂ) → ℂ) = 0 :=
        funext fun z => dunklAnalytic_zero κ i z
      rw [he]
      exact (dunklKernelSpan κ hκ A).zero_mem
  | add f g hf hg ihf ihg =>
      obtain ⟨hfd,hfc⟩ := dunklKernelSpan_regularity κ hκ A f hf
      obtain ⟨hgd,hgc⟩ := dunklKernelSpan_regularity κ hκ A g hg
      have he : dunklAnalytic κ i (f+g) = dunklAnalytic κ i f+dunklAnalytic κ i g :=
        funext fun z => dunklAnalytic_add κ i f g hfd hgd hfc hgc z
      rw [he]
      exact (dunklKernelSpan κ hκ A).add_mem ihf ihg
  | smul c f hf ih =>
      have hfd := (dunklKernelSpan_regularity κ hκ A f hf).1
      have he : dunklAnalytic κ i (c • f) = c • dunklAnalytic κ i f := by
        funext z
        exact dunklAnalytic_const_mul κ i f hfd c z
      rw [he]
      exact (dunklKernelSpan κ hκ A).smul_mem c ih

/-- The actual global Dunkl operator restricted to its invariant kernel span. -/
def dunklKernelSpanOperator (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ) (i : σ) :
    dunklKernelSpan κ hκ A →ₗ[ℂ] dunklKernelSpan κ hκ A where
  toFun f := ⟨dunklAnalytic κ i f.val, dunklAnalytic_mem_dunklKernelSpan κ hκ A i f.val f.property⟩
  map_add' f g := by
    apply Subtype.ext
    exact funext fun z => dunklAnalytic_add κ i f.val g.val
      (dunklKernelSpan_regularity κ hκ A f.val f.property).1
      (dunklKernelSpan_regularity κ hκ A g.val g.property).1
      (dunklKernelSpan_regularity κ hκ A f.val f.property).2
      (dunklKernelSpan_regularity κ hκ A g.val g.property).2 z
  map_smul' c f := by
    apply Subtype.ext
    exact funext fun z => dunklAnalytic_const_mul κ i f.val
      (dunklKernelSpan_regularity κ hκ A f.val f.property).1 c z

@[simp] theorem dunklKernelSpanOperator_apply (κ : ℝ) (hκ : 0 ≤ κ)
    (A : ι → σ → ℝ) (i : σ) (f : dunklKernelSpan κ hκ A) :
    (dunklKernelSpanOperator κ hκ A i f : (σ → ℂ) → ℂ) = dunklAnalytic κ i f.val := rfl

@[simp] theorem dunklKernelSpanOperator_generator (κ : ℝ) (hκ : 0 ≤ κ)
    (A : ι → σ → ℝ) (i : σ) (s : ι) :
    dunklKernelSpanOperator κ hκ A i (dunklKernelSpanGenerator κ hκ A s) =
      (A s i : ℂ) • dunklKernelSpanGenerator κ hκ A s := by
  apply Subtype.ext
  exact funext fun z => dunklAnalytic_dunklTaylorSum κ hκ (A s) i z

/-- Actual restricted operators commute on the entire generated subspace. -/
theorem dunklKernelSpanOperator_comp_comm (κ : ℝ) (hκ : 0 ≤ κ)
    (A : ι → σ → ℝ) (i j : σ) :
    (dunklKernelSpanOperator κ hκ A i).comp (dunklKernelSpanOperator κ hκ A j) =
      (dunklKernelSpanOperator κ hκ A j).comp (dunklKernelSpanOperator κ hκ A i) := by
  let L := (dunklKernelSpanOperator κ hκ A i).comp (dunklKernelSpanOperator κ hκ A j)-
    (dunklKernelSpanOperator κ hκ A j).comp (dunklKernelSpanOperator κ hκ A i)
  have hz (f : dunklKernelSpan κ hκ A) : L f = 0 := by
    obtain ⟨f,hf⟩ := f
    change f ∈ Submodule.span ℂ (Set.range fun s => dunklTaylorSum κ hκ (A s)) at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨s,rfl⟩ := hf
        change L (dunklKernelSpanGenerator κ hκ A s) = 0
        simp only [L, LinearMap.sub_apply, LinearMap.comp_apply,
          dunklKernelSpanOperator_generator, map_smul, smul_smul]
        rw [mul_comm (A s j : ℂ) (A s i : ℂ), sub_self]
    | zero => exact map_zero L
    | add f g hf hg ihf ihg =>
        change L ((⟨f,hf⟩ : dunklKernelSpan κ hκ A)+⟨g,hg⟩) = 0
        rw [map_add, ihf, ihg, add_zero]
    | smul c f hf ih =>
        change L (c • (⟨f,hf⟩ : dunklKernelSpan κ hκ A)) = 0
        rw [map_smul, ih, smul_zero]
  apply LinearMap.ext
  intro f
  exact sub_eq_zero.mp (hz f)

/-- The commutative algebra generated by actual restricted Dunkl operators. -/
def dunklKernelSpanOperatorAlgebra (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ) :
    Subalgebra ℂ (Module.End ℂ (dunklKernelSpan κ hκ A)) :=
  Algebra.adjoin ℂ (Set.range (dunklKernelSpanOperator κ hκ A))

instance dunklKernelSpanOperatorAlgebra_isMulCommutative (κ : ℝ) (hκ : 0 ≤ κ)
    (A : ι → σ → ℝ) : IsMulCommutative (dunklKernelSpanOperatorAlgebra κ hκ A) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  exact dunklKernelSpanOperator_comp_comm κ hκ A i j

/-- Actual polynomial evaluation in the proved commuting restricted operators. -/
def dunklKernelSpanAction (κ : ℝ) (hκ : 0 ≤ κ) (A : ι → σ → ℝ) :
    MvPolynomial σ ℂ →ₐ[ℂ] Module.End ℂ (dunklKernelSpan κ hκ A) :=
  (dunklKernelSpanOperatorAlgebra κ hκ A).val.comp
    (MvPolynomial.aeval fun i : σ =>
      (⟨dunklKernelSpanOperator κ hκ A i,
        Algebra.subset_adjoin (Set.mem_range_self i)⟩ : dunklKernelSpanOperatorAlgebra κ hκ A))

@[simp] theorem dunklKernelSpanAction_X (κ : ℝ) (hκ : 0 ≤ κ)
    (A : ι → σ → ℝ) (i : σ) :
    dunklKernelSpanAction κ hκ A (X i) = dunklKernelSpanOperator κ hκ A i := by
  simp [dunklKernelSpanAction]

@[simp] theorem dunklKernelSpanAction_C (κ : ℝ) (hκ : 0 ≤ κ)
    (A : ι → σ → ℝ) (c : ℂ) :
    dunklKernelSpanAction κ hκ A (C c) =
      algebraMap ℂ (Module.End ℂ (dunklKernelSpan κ hκ A)) c := by
  simp [dunklKernelSpanAction]

lemma dunklKernelSpanAction_mul_apply (κ : ℝ) (hκ : 0 ≤ κ)
    (A : ι → σ → ℝ) (p q : MvPolynomial σ ℂ) (f : dunklKernelSpan κ hκ A) :
    dunklKernelSpanAction κ hκ A (p*q) f =
      dunklKernelSpanAction κ hκ A p (dunklKernelSpanAction κ hκ A q f) := by
  rw [map_mul]
  rfl

/-- Every polynomial acts spectrally on each actual generating function. -/
theorem dunklKernelSpanAction_generator (κ : ℝ) (hκ : 0 ≤ κ)
    (A : ι → σ → ℝ) (p : MvPolynomial σ ℂ) (s : ι) :
    dunklKernelSpanAction κ hκ A p (dunklKernelSpanGenerator κ hκ A s) =
      aeval (fun i => (A s i : ℂ)) p • dunklKernelSpanGenerator κ hκ A s := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_smul]
  | mul_X p i hp =>
      rw [dunklKernelSpanAction_mul_apply, dunklKernelSpanAction_X,
        dunklKernelSpanOperator_generator, map_smul, hp, map_mul, aeval_X, smul_smul]
      congr 1
      ring

end OrbitalBeta.Foundations
