module

public import MatrixBougerol.VariationCoefficients
import Mathlib.Tactic.FunProp

/-! Continuous matrix coefficient maps used in the actual two-product
variation-of-constants construction. The globally defined drift uses the real
trace; its restriction to Hermitian matrices is exactly the source drift. -/

@[expose] public section

open Matrix
open scoped BigOperators Topology
open MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.VariationCoefficients

namespace MatrixBougerol.VariationRegularity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The source drift on all complex matrices, with its trace scalar extended
by the real part. On the Hermitian state space the trace is real. -/
noncomputable def sourceDrift (ν μ : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (-2 * ν) • X + (Real.sqrt 2 * μ) • (1 : Matrix n n ℂ) +
    (Matrix.trace X).re • (1 : Matrix n n ℂ)

lemma continuous_sourceDrift (ν μ : ℝ) : Continuous (sourceDrift (n := n) ν μ) := by
  unfold sourceDrift
  fun_prop

lemma sourceDrift_eq_complex_trace (ν μ : ℝ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    sourceDrift ν μ X = (-2 * ν) • X + (Real.sqrt 2 * μ) • (1 : Matrix n n ℂ) +
      Matrix.trace X • (1 : Matrix n n ℂ) := by
  have hs : star (Matrix.trace X) = Matrix.trace X := by
    rw [← Matrix.trace_conjTranspose, hX.eq]
  have hi : (Matrix.trace X).im = 0 := by
    have h := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith only [h]
  have hr : ((Matrix.trace X).re : ℂ) = Matrix.trace X := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hi.symm
  unfold sourceDrift
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, hr]

lemma continuous_inverseCoefficient (q : Bool × (n × n × Bool)) :
    Continuous (fun K : Matrix n n ℂ => inverseCoefficient K q) := by
  rcases q with ⟨b,j⟩
  cases b <;> unfold inverseCoefficient <;> simp only [Bool.false_eq_true, ite_false,
    ite_true] <;> fun_prop

lemma continuous_forcingCoefficient (q : Bool × (n × n × Bool)) :
    Continuous (fun M : Matrix n n ℂ => forcingCoefficient M q) := by
  rcases q with ⟨b,j⟩
  cases b
  · exact continuous_forcingDiffusion j
  · exact continuous_const

lemma continuous_inverseAdjointCoefficient (q : Bool × (n × n × Bool)) :
    Continuous (fun K : Matrix n n ℂ => inverseAdjointCoefficient K q) := by
  rcases q with ⟨b,j⟩
  cases b <;> unfold inverseAdjointCoefficient <;> simp only [Bool.false_eq_true,
    ite_false, ite_true] <;> fun_prop

lemma continuous_firstProductDiffusion (q : Bool × (n × n × Bool)) :
    Continuous (fun z : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ =>
      firstProductDiffusion z.1 z.2.1 z.2.2 q) := by
  unfold firstProductDiffusion
  exact (continuous_fst.mul ((continuous_forcingCoefficient q).comp continuous_snd.fst)).add
    (((continuous_inverseCoefficient q).comp continuous_fst).mul continuous_snd.snd)

lemma continuous_firstProductDrift (ν μ : ℝ) :
    Continuous (fun z : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ =>
      firstProductDrift ν μ z.1 z.2.1 z.2.2) := by
  simp_rw [firstProductDrift_eq]
  exact (continuous_fst.mul ((continuous_forcingDrift μ).comp continuous_snd.fst)).add
    ((continuous_fst.mul continuous_snd.snd).const_smul (-ν))

lemma continuous_secondProductDiffusion (q : Bool × (n × n × Bool)) :
    Continuous (fun z : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ =>
      secondProductDiffusion z.1 z.2.1 z.2.2 q) := by
  unfold secondProductDiffusion
  exact ((continuous_fst.mul continuous_snd.snd).mul
    ((continuous_inverseAdjointCoefficient q).comp continuous_fst)).add
    ((continuous_firstProductDiffusion q).mul continuous_fst.matrix_conjTranspose)

lemma continuous_secondProductDrift (ν μ : ℝ) :
    Continuous (fun z : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ =>
      secondProductDrift ν μ z.1 z.2.1 z.2.2) := by
  unfold secondProductDrift
  exact (((continuous_fst.mul continuous_snd.snd).mul
    (continuous_fst.matrix_conjTranspose.const_smul (-ν))).add
    ((continuous_firstProductDrift ν μ).mul continuous_fst.matrix_conjTranspose)).add
    (continuous_finsetSum _ fun q _ => (continuous_firstProductDiffusion q).mul
      ((continuous_inverseAdjointCoefficient q).comp continuous_fst))

lemma continuous_sourceDiffusion (q : Bool × (n × n × Bool)) :
    Continuous (fun X : Matrix n n ℂ => sourceDiffusion X q) := by
  rcases q with ⟨b,j⟩
  cases b <;> unfold sourceDiffusion <;> simp only [Bool.false_eq_true, ite_false,
    ite_true] <;> fun_prop

/-- On the actual Hermitian forcing state the second product's coefficient
drift is the globally continuous real-trace extension above. -/
lemma secondProductDrift_eq_sourceDrift (ν μ : ℝ) (K M A : Matrix n n ℂ)
    (hKM : K * M = 1) (hA : A.IsHermitian) :
    secondProductDrift ν μ K M A = sourceDrift ν μ (K * A * Kᴴ) :=
  (secondProductDrift_eq_source ν μ K M A hKM).trans
    (sourceDrift_eq_complex_trace ν μ (K * A * Kᴴ)
      (Matrix.isHermitian_mul_mul_conjTranspose K hA)).symm

end MatrixBougerol.VariationRegularity
