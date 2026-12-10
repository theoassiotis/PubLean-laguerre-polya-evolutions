module

public import InterlacingDiffusions.Analysis.C12IntegratedBlockBoundary
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Noncircular absolute envelopes from the actual determinant expansion.
Scalar density estimates and the actual normalized C-row flux estimate remain
explicit analytic inputs. No block positivity or submass is used. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators Topology

namespace InterlacingDiffusions.Analysis

/-- The elementary determinant envelope, valid also in dimension zero. -/
def determinantEnvelope (N : ℕ) (R : ℝ) : ℝ := (N.factorial : ℝ) * R ^ N

lemma determinantEnvelope_nonneg {N : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ determinantEnvelope N R := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR _)

/-- Leibniz expansion bounds the absolute determinant without any positivity. -/
lemma abs_det_le_determinantEnvelope {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) {R : ℝ} (_hR : 0 ≤ R) (hM : ∀ i j, |M i j| ≤ R) :
    |M.det| ≤ determinantEnvelope (Fintype.card I) R := by
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i| ≤
        ∑ σ : Equiv.Perm I, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm I, R ^ Fintype.card I := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        exact_mod_cast Equiv.Perm.sign_abs σ
      rw [abs_mul,hs,one_mul,Finset.abs_prod]
      simpa only [Finset.prod_const,Finset.card_univ] using
        Finset.prod_le_prod₀ (s := (Finset.univ : Finset I)) (fun i _ => abs_nonneg (M (σ i) i)) (fun i _ => hM (σ i) i)
    _ = determinantEnvelope (Fintype.card I) R := by
      simp [determinantEnvelope,Fintype.card_perm]

/-- Two probabilities in [0,1] differ in absolute value by at most one. -/
lemma abs_sub_le_one_of_mem_unitInterval {u v : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    |u-v| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩

/-- Actual full probability CDF values have the needed unit-interval bounds;
physical endpoint atoms are included and allowed. -/
lemma probabilityCDF_mem_unitInterval (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    μ.real (Iic u) ∈ Icc 0 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

/-- Scalar A,D bounds, terminal speed bounds and the exact normalized C flux
bound imply an absolute bound for the actual four-block density. The B block
uses |mhat(yp)|, not an incorrectly normalized unit bound. -/
lemma abs_diffusionBlockDensity_le {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ i j, |p (x i) (xp j)| ≤ R)
    (hCDF : ∀ i j, F (x i) (yp j) ∈ Icc 0 1)
    (hb : ∀ i j, b i j ∈ Icc 0 1)
    (hspeed : ∀ j, |mhat (yp j)| ≤ R)
    (hC : ∀ i j, |-(mhat (y i))⁻¹ * deriv (fun r => p r (xp j)) (y i)| ≤ R)
    (hD : ∀ i j, |phat (y i) (yp j)| ≤ R) :
    |diffusionBlockDensity b p F phat mhat x xp y yp| ≤ determinantEnvelope (nx+ny) R := by
  have hentry : ∀ i j, |diffusionBlockMatrix b p F phat mhat x xp y yp i j| ≤ R := by
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hA i j
      | inr j =>
        change |mhat (yp j) * (F (x i) (yp j) - b i j)| ≤ R
        rw [abs_mul]
        calc
          |mhat (yp j)| * |F (x i) (yp j) - b i j| ≤ |mhat (yp j)| * 1 :=
            mul_le_mul_of_nonneg_left (abs_sub_le_one_of_mem_unitInterval (hCDF i j) (hb i j)) (abs_nonneg _)
          _ ≤ R := by simpa only [mul_one] using hspeed j
    | inr i =>
      cases j with
      | inl j => exact hC i j
      | inr j => exact hD i j
  simpa only [diffusionBlockDensity,Fintype.card_sum,Fintype.card_fin] using
    abs_det_le_determinantEnvelope _ hR hentry

/-- The signed compact-terminal action has an L¹ absolute envelope from the
entrywise determinant bound, with no block positivity or semigroup estimate. -/
lemma signed_det_action_envelope {A I : Type*} [MeasurableSpace A]
    [Fintype I] [DecidableEq I] (μ : Measure A)
    (M : A → Matrix I I ℝ) (f : A → ℝ) (hf : Integrable f μ)
    {R : ℝ} (hR : 0 ≤ R) (hM : ∀ z i j, |M z i j| ≤ R) :
    |∫ z, f z * (M z).det ∂μ| ≤ determinantEnvelope (Fintype.card I) R * ∫ z, |f z| ∂μ := by
  have hi : Integrable (fun z => determinantEnvelope (Fintype.card I) R * |f z|) μ :=
    hf.norm.const_mul _
  have hb : ∀ᵐ z ∂μ, ‖f z * (M z).det‖ ≤ determinantEnvelope (Fintype.card I) R * |f z| :=
    ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_det_le_determinantEnvelope (M z) hR (hM z)) (abs_nonneg _)
  simpa only [Real.norm_eq_abs,integral_const_mul] using norm_integral_le_of_norm_le hi hb

/-- The same scalar envelope proves actual integrability whenever the actual
signed terminal integrand is AE strongly measurable. -/
lemma integrable_signed_det_action {A I : Type*} [MeasurableSpace A]
    [Fintype I] [DecidableEq I] (μ : Measure A)
    (M : A → Matrix I I ℝ) (f : A → ℝ) (hf : Integrable f μ)
    (hm : AEStronglyMeasurable (fun z => f z * (M z).det) μ)
    {R : ℝ} (hR : 0 ≤ R) (hM : ∀ z i j, |M z i j| ≤ R) :
    Integrable (fun z => f z * (M z).det) μ := by
  apply (hf.norm.const_mul (determinantEnvelope (Fintype.card I) R)).mono' hm
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_det_le_determinantEnvelope (M z) hR (hM z)) (abs_nonneg _)

/-- Explicit scalar bounds for the actual four block entries. This carrier
contains no bound on the block determinant, its mass or its test action. -/
structure ScalarBlockEnvelope {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ) (R : ℝ) : Prop where
  A : ∀ i j, |p (x i) (xp j)| ≤ R
  cumulative : ∀ i j, F (x i) (yp j) ∈ Icc 0 1
  indicator : ∀ i j, b i j ∈ Icc 0 1
  terminal_speed : ∀ j, |mhat (yp j)| ≤ R
  normalized_C_flux : ∀ i j, |-(mhat (y i))⁻¹ * deriv (fun r => p r (xp j)) (y i)| ≤ R
  D : ∀ i j, |phat (y i) (yp j)| ≤ R

lemma ScalarBlockEnvelope.abs_density_le {nx ny : ℕ} {b : Matrix (Fin nx) (Fin ny) ℝ}
    {p F phat : ℝ → ℝ → ℝ} {mhat : ℝ → ℝ}
    {x xp : Fin nx → ℝ} {y yp : Fin ny → ℝ} {R : ℝ}
    (h : ScalarBlockEnvelope b p F phat mhat x xp y yp R) (hR : 0 ≤ R) :
    |diffusionBlockDensity b p F phat mhat x xp y yp| ≤ determinantEnvelope (nx+ny) R :=
  abs_diffusionBlockDensity_le b p F phat mhat x xp y yp hR h.A h.cumulative h.indicator
    h.terminal_speed h.normalized_C_flux h.D

/-- The actual signed block test is bounded by scalar estimates and the L¹
norm of the terminal test, independently of block positivity or mass. -/
lemma signed_block_action_envelope {A : Type*} [MeasurableSpace A] {nx ny : ℕ}
    (μ : Measure A) (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (f : A → ℝ) (hf : Integrable f μ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z, ScalarBlockEnvelope b p F phat mhat x (xp z) y (yp z) R) :
    |∫ z, f z * diffusionBlockDensity b p F phat mhat x (xp z) y (yp z) ∂μ| ≤
      determinantEnvelope (nx+ny) R * ∫ z, |f z| ∂μ := by
  have hi : Integrable (fun z => determinantEnvelope (nx+ny) R * |f z|) μ := hf.norm.const_mul _
  have hb : ∀ᵐ z ∂μ, ‖f z * diffusionBlockDensity b p F phat mhat x (xp z) y (yp z)‖ ≤
      determinantEnvelope (nx+ny) R * |f z| := ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((h z).abs_density_le hR) (abs_nonneg _)
  simpa only [Real.norm_eq_abs,integral_const_mul] using norm_integral_le_of_norm_le hi hb

/-- Terminal compactness and continuity supply the actual L¹ hypothesis. The
scalar source bounds, especially the normalized C flux bound, remain explicit. -/
lemma compact_signed_block_action_envelope {A : Type*} [MetricSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] {nx ny : ℕ}
    (μ : Measure A) [IsFiniteMeasure μ] (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (f : A → ℝ) (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z, ScalarBlockEnvelope b p F phat mhat x (xp z) y (yp z) R) :
    |∫ z, f z * diffusionBlockDensity b p F phat mhat x (xp z) y (yp z) ∂μ| ≤
      determinantEnvelope (nx+ny) R * ∫ z, |f z| ∂μ := by
  have hf' : Integrable f μ := by
    simpa only [integrableOn_univ] using hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  exact signed_block_action_envelope μ b p F phat mhat x y xp yp f hf' hR h

end InterlacingDiffusions.Analysis
