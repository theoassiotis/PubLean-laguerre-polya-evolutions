module

public import HuaPickrell.Definitions
public import OrbitalBeta.Foundations.RowPolynomial
public import CauchyMoments.HermitianSpectralCoefficients
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Topology.Algebra.Star.Unitary

/-! # Finite Haar orbital laws on the Hua–Pickrell Hermitian carrier

The finite orbital construction follows `OV.HermitianSpaces`, `OV.HermitianOrbits`,
`OV.UnitaryHaar`, `OV.MatrixOrbital` and `OV.MatrixClassification` in the bundled `OV` modules. Here the
Hermitian carrier is Hua–Pickrell's and the decreasing spectrum is an Orbital Beta
row. The checked characteristic-coefficient maps provide the measurable
spectrum without making a measurable choice of eigenbasis.

-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Polynomial Set Finset TopologicalSpace
open scoped BigOperators Topology

namespace HuaPickrell.BoundaryMatrix

open OrbitalBeta.Draft
open OrbitalBeta.Foundations

abbrev UnitaryMatrix (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

/-- The native decreasing row, keeping all eigenvalue multiplicities. -/
def spectrum {n : ℕ} (A : Hermitian n) : Row n :=
  ⟨fun i => A.property.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i),
    fun _ _ h => A.property.eigenvalues₀_antitone h⟩

theorem prod_eigenvalues {n : ℕ} (A : Hermitian n) {R : Type*} [CommMonoid R]
    (f : ℝ → R) :
    (∏ i : Fin n, f (A.property.eigenvalues i)) = ∏ i : Fin n, f ((spectrum A).val i) := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  calc
    _ = ∏ i : Fin (Fintype.card (Fin n)), f (A.property.eigenvalues₀ i) :=
      Equiv.prod_comp e _
    _ = _ := (Equiv.prod_comp (finCongr (Fintype.card_fin n).symm)
      (fun i => f (A.property.eigenvalues₀ i))).symm

theorem charpoly_spectrum {n : ℕ} (A : Hermitian n) :
    (rowPolynomial (spectrum A)).map Complex.ofRealHom = A.val.charpoly := by
  calc
    _ = ∏ i : Fin n, (X - C ((spectrum A).val i : ℂ)) := by simp [rowPolynomial, Polynomial.map_prod]
    _ = ∏ i : Fin n, (X - C (A.property.eigenvalues i : ℂ)) :=
      (prod_eigenvalues A (fun t : ℝ => X - C (t : ℂ))).symm
    _ = _ := A.property.charpoly_eq.symm

theorem rowCoefficients_spectrum {n : ℕ} (A : Hermitian n) (d : ℕ) :
    rowCoefficients (spectrum A) d = (A.val.charpoly.coeff d).re := by
  rw [← charpoly_spectrum A]
  simp [rowCoefficients]

theorem measurable_spectrum (n : ℕ) : Measurable (@spectrum n) := by
  apply (measurableEmbedding_rowCoefficients n).measurable_comp_iff.mp
  apply measurable_pi_iff.mpr
  intro d
  simpa only [Function.comp_def, rowCoefficients_spectrum] using
    (Complex.continuous_re.comp
      ((CauchyMoments.continuous_matrix_charpoly_coeff n d).comp
        (continuous_subtype_val : Continuous (Subtype.val : Hermitian n → _)))).measurable

 
def diagonal {n : ℕ} (x : Fin n → ℝ) : Hermitian n :=
  ⟨Matrix.diagonal (fun i => (x i : ℂ)),
    Matrix.isHermitian_diagonal_iff.mpr (fun i => Complex.conj_ofReal (x i))⟩

theorem continuous_diagonal (n : ℕ) : Continuous (@diagonal n) := by
  apply Continuous.subtype_mk
  exact (continuous_pi (fun i => Complex.continuous_ofReal.comp (continuous_apply i))).matrix_diagonal

@[simp] theorem spectrum_diagonal {n : ℕ} (x : Row n) :
    spectrum (diagonal x.val) = x := by
  apply rowCoefficients_injective n
  funext d
  rw [rowCoefficients_spectrum]
  change ((Matrix.charpoly (Matrix.diagonal fun i => (x.val i : ℂ))).coeff d).re = _
  rw [Matrix.charpoly_diagonal]
  have h : (∏ i, (X - C (x.val i : ℂ))) = (rowPolynomial x).map Complex.ofRealHom := by
    simp [rowPolynomial, Polynomial.map_prod]
  rw [h]
  simp [rowCoefficients]

/-- Unitary conjugation preserves the Hermitian constraint. -/
def conjugate {n : ℕ} (U : UnitaryMatrix n) (A : Hermitian n) : Hermitian n :=
  ⟨(U : Matrix (Fin n) (Fin n) ℂ) * A.val * star (U : Matrix (Fin n) (Fin n) ℂ), by
    change star ((U : Matrix (Fin n) (Fin n) ℂ) * A.val *
      star (U : Matrix (Fin n) (Fin n) ℂ)) = _
    simp only [star_mul, star_star, A.property.star_eq, mul_assoc]⟩

theorem continuous_conjugate (n : ℕ) :
    Continuous (fun p : UnitaryMatrix n × Hermitian n => conjugate p.1 p.2) := by
  apply Continuous.subtype_mk
  have hU : Continuous (fun p : UnitaryMatrix n × Hermitian n =>
      (p.1 : Matrix (Fin n) (Fin n) ℂ)) := continuous_subtype_val.comp continuous_fst
  have hA : Continuous (fun p : UnitaryMatrix n × Hermitian n => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (hU.matrix_mul hA).matrix_mul hU.star

theorem measurable_conjugate {n : ℕ} (U : UnitaryMatrix n) : Measurable (conjugate U) :=
  ((continuous_conjugate n).comp (continuous_const.prodMk continuous_id)).measurable

theorem measurable_conjugate_right {n : ℕ} (A : Hermitian n) :
    Measurable (fun U : UnitaryMatrix n => conjugate U A) :=
  ((continuous_conjugate n).comp (continuous_id.prodMk continuous_const)).measurable

theorem charpoly_conjugate {n : ℕ} (U : UnitaryMatrix n) (A : Hermitian n) :
    (conjugate U A).val.charpoly = A.val.charpoly := by
  change ((U : Matrix (Fin n) (Fin n) ℂ) * A.val *
    star (U : Matrix (Fin n) (Fin n) ℂ)).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← mul_assoc]
  have hU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U
  rw [hU, one_mul]

@[simp] theorem spectrum_conjugate {n : ℕ} (U : UnitaryMatrix n) (A : Hermitian n) :
    spectrum (conjugate U A) = spectrum A := by
  apply rowCoefficients_injective n
  funext d
  simp only [rowCoefficients_spectrum, charpoly_conjugate]

theorem spectrum_eq_iff_conjugate {n : ℕ} (A B : Hermitian n) :
    spectrum A = spectrum B ↔ ∃ U : UnitaryMatrix n, conjugate U A = B := by
  constructor
  · intro h
    have hc : B.val.charpoly = A.val.charpoly := by
      rw [← charpoly_spectrum A, ← charpoly_spectrum B, h]
    obtain ⟨U, hU⟩ := CauchyMoments.unitary_similarity_of_isHermitian_charpoly_eq
      B.val A.val B.property A.property hc
    exact ⟨U, Subtype.ext hU.symm⟩
  · rintro ⟨U, rfl⟩
    exact (spectrum_conjugate U A).symm

theorem conjugate_mul {n : ℕ} (U V : UnitaryMatrix n) (A : Hermitian n) :
    conjugate (U * V) A = conjugate U (conjugate V A) := by
  apply Subtype.ext
  simp only [conjugate, Submonoid.coe_mul, star_mul, mul_assoc]

instance unitary_polishSpace (n : ℕ) : PolishSpace (UnitaryMatrix n) := by
  let _ : PolishSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (PolishSpace (Fin n → Fin n → ℂ))
  exact isClosed_unitary.polishSpace

theorem unitary_row_norm_sq {n : ℕ} (U : UnitaryMatrix n) (i : Fin n) :
    (∑ j : Fin n, ‖(U : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2) = 1 := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) (Unitary.coe_mul_star_self U)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
    Complex.mul_conj, Matrix.one_apply_eq] at h
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq]
    using congrArg Complex.re h

theorem unitary_entry_norm_le_one {n : ℕ} (U : UnitaryMatrix n) (i j : Fin n) :
    ‖(U : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
  have hj := Finset.single_le_sum (fun k (_ : k ∈ (univ : Finset (Fin n))) =>
    sq_nonneg ‖(U : Matrix (Fin n) (Fin n) ℂ) i k‖) (mem_univ j)
  rw [unitary_row_norm_sq] at hj
  nlinarith [norm_nonneg ((U : Matrix (Fin n) (Fin n) ℂ) i j)]

instance unitary_compactSpace (n : ℕ) : CompactSpace (UnitaryMatrix n) := by
  have hbox : IsCompact ((Metric.closedBall (0 : ℂ) 1).matrix : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    (isCompact_closedBall (0 : ℂ) 1).matrix
  have hu : IsCompact (unitary (Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    apply hbox.of_isClosed_subset isClosed_unitary
    intro U hU i j
    simpa only [Metric.mem_closedBall, dist_zero_right] using unitary_entry_norm_le_one ⟨U, hU⟩ i j
  exact isCompact_iff_compactSpace.mp hu

/-- Haar measure normalized to mass one on the full unitary group. -/
def unitaryHaar (n : ℕ) : Measure (UnitaryMatrix n) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (UnitaryMatrix n))

instance unitaryHaar_probability (n : ℕ) : IsProbabilityMeasure (unitaryHaar n) := by
  constructor
  change Measure.haarMeasure (⊤ : PositiveCompacts (UnitaryMatrix n)) univ = 1
  rw [← PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self

instance unitaryHaar_leftInvariant (n : ℕ) : Measure.IsMulLeftInvariant (unitaryHaar n) := by
  unfold unitaryHaar
  infer_instance

instance unitaryHaar_rightInvariant (n : ℕ) : Measure.IsMulRightInvariant (unitaryHaar n) := by
  constructor
  intro U
  have : IsProbabilityMeasure ((unitaryHaar n).map (fun V => V * U)) := inferInstance
  have he := Measure.haarMeasure_unique ((unitaryHaar n).map (fun V => V * U))
    (⊤ : PositiveCompacts (UnitaryMatrix n))
  simp only [PositiveCompacts.coe_top, measure_univ, one_smul] at he
  exact he

def orbitMap (n : ℕ) (p : Row n × UnitaryMatrix n) : Hermitian n :=
  conjugate p.2 (diagonal p.1.val)

theorem continuous_orbitMap (n : ℕ) : Continuous (orbitMap n) :=
  (continuous_conjugate n).comp (continuous_snd.prodMk
    ((continuous_diagonal n).comp (continuous_subtype_val.comp continuous_fst)))

/-- The uniform probability on the Hermitian unitary orbit of a spectral row. -/
def orbitalKernel (n : ℕ) : Kernel (Row n) (Hermitian n) :=
  ((Kernel.id : Kernel (Row n) (Row n)).prod (Kernel.const _ (unitaryHaar n))).map (orbitMap n)

instance orbitalKernel_markov (n : ℕ) : IsMarkovKernel (orbitalKernel n) := by
  exact Kernel.IsMarkovKernel.map _ (continuous_orbitMap n).measurable

theorem orbitalKernel_apply (n : ℕ) (x : Row n) :
    orbitalKernel n x = (unitaryHaar n).map (fun U => conjugate U (diagonal x.val)) := by
  rw [orbitalKernel, Kernel.map_apply _ (continuous_orbitMap n).measurable,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (continuous_orbitMap n).measurable measurable_prodMk_left]
  rfl

theorem orbitalKernel_spectrum (n : ℕ) (x : Row n) :
    (orbitalKernel n x).map spectrum = Measure.dirac x := by
  rw [orbitalKernel_apply, Measure.map_map (measurable_spectrum n) (measurable_conjugate_right _)]
  have h : spectrum ∘ (fun U : UnitaryMatrix n => conjugate U (diagonal x.val)) =
      fun _ => x := by
    funext U
    simp
  rw [h]
  simp

/-- Invariance under every deterministic unitary conjugation. -/
def UnitarilyInvariant {n : ℕ} (μ : Measure (Hermitian n)) : Prop :=
  ∀ U : UnitaryMatrix n, μ.map (conjugate U) = μ

theorem orbitalKernel_invariant (n : ℕ) (x : Row n) : UnitarilyInvariant (orbitalKernel n x) := by
  intro V
  have hm := measurable_conjugate_right (diagonal x.val)
  rw [orbitalKernel_apply, Measure.map_map (measurable_conjugate V) hm]
  have h : conjugate V ∘ (fun U : UnitaryMatrix n => conjugate U (diagonal x.val)) =
      (fun U => conjugate U (diagonal x.val)) ∘ (fun U => V * U) := by
    funext U
    exact (conjugate_mul V U (diagonal x.val)).symm
  rw [h, ← Measure.map_map hm (measurable_const_mul V), map_mul_left_eq_self]

theorem haar_conjugate_eq_orbital {n : ℕ} (A : Hermitian n) :
    (unitaryHaar n).map (fun U => conjugate U A) = orbitalKernel n (spectrum A) := by
  obtain ⟨V, hV⟩ := (spectrum_eq_iff_conjugate (diagonal (spectrum A).val) A).mp
    (spectrum_diagonal _)
  rw [← hV, orbitalKernel_apply]
  have hm := measurable_conjugate_right (diagonal (spectrum A).val)
  have he : (fun U : UnitaryMatrix n => conjugate U (conjugate V (diagonal (spectrum A).val))) =
      (fun U => conjugate U (diagonal (spectrum A).val)) ∘ (fun U => U * V) := by
    funext U
    exact (conjugate_mul U V _).symm
  rw [he, ← Measure.map_map hm (measurable_mul_const V), map_mul_right_eq_self]
  simp only [spectrum_conjugate, spectrum_diagonal]

/-- Haar averaging recovers an invariant matrix law from its spectral law. -/
theorem invariant_eq_spectral_mixture {n : ℕ} (μ : Measure (Hermitian n))
    [IsProbabilityMeasure μ] (hμ : UnitarilyInvariant μ) :
    orbitalKernel n ∘ₘ (μ.map spectrum) = μ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_spectrum n)]
  have hm : Measurable (fun p : Hermitian n × UnitaryMatrix n => conjugate p.2 p.1) :=
    ((continuous_conjugate n).comp continuous_swap).measurable
  have hp := hm hs
  calc
    _ = ∫⁻ A, (unitaryHaar n) ((fun U => conjugate U A) ⁻¹' s) ∂μ := by
      apply lintegral_congr
      intro A
      rw [← haar_conjugate_eq_orbital A, Measure.map_apply (measurable_conjugate_right A) hs]
    _ = (μ.prod (unitaryHaar n)) ((fun p => conjugate p.2 p.1) ⁻¹' s) :=
      (Measure.prod_apply hp).symm
    _ = ∫⁻ U, μ ((conjugate U) ⁻¹' s) ∂(unitaryHaar n) := Measure.prod_apply_symm hp
    _ = ∫⁻ _ : UnitaryMatrix n, μ s ∂(unitaryHaar n) := by
      apply lintegral_congr
      intro U
      rw [← Measure.map_apply (measurable_conjugate U) hs, hμ U]
    _ = μ s := by simp

theorem spectral_mixture_invariant {n : ℕ} (ν : Measure (Row n)) :
    UnitarilyInvariant (orbitalKernel n ∘ₘ ν) := by
  intro U
  rw [Measure.map_comp _ _ (measurable_conjugate U)]
  congr 1
  ext x : 1
  rw [Kernel.map_apply _ (measurable_conjugate U), orbitalKernel_invariant n x U]

theorem spectral_mixture_spectrum {n : ℕ} (ν : Measure (Row n)) :
    (orbitalKernel n ∘ₘ ν).map spectrum = ν := by
  rw [Measure.map_comp _ _ (measurable_spectrum n)]
  have he : (orbitalKernel n).map spectrum = Kernel.id := by
    ext x : 1
    rw [Kernel.map_apply _ (measurable_spectrum n), orbitalKernel_spectrum, Kernel.id_apply]
  rw [he, Measure.id_comp]

end HuaPickrell.BoundaryMatrix
