module

public import MatrixBougerol.MultiplicativeCoordinates

/-!
Coordinates for the candidate inverse equation on page 4 of
arXiv:1707.09915v2: dK=−dW K/sqrt(2)−νK dt. A coupled (M,K) equation
can use the same Brownian drivers to prove MK=I and invertibility by a
product calculation. This file supplies deterministic coefficients only;
it does not assume or construct solutions or prove a stochastic inverse law.
-/

@[expose] public section

open Matrix
open scoped BigOperators NNReal
open MatrixBougerol.MultiplicativeCoordinates

namespace MatrixBougerol.MultiplicativeInverseCoordinates

variable {n : Type*} [Fintype n] [DecidableEq n]

def transposeCoordinates (z : n × n × Bool → ℝ) (c : n × n × Bool) : ℝ :=
  z (c.2.1, c.1, c.2.2)

def transposeDirection (a : n × n × Bool) : n × n × Bool := (a.2.1, a.1, a.2.2)

omit [Fintype n] [DecidableEq n] in
lemma transposeCoordinates_transpose (z : n × n × Bool → ℝ) :
    transposeCoordinates (transposeCoordinates z) = z := rfl

omit [Fintype n] [DecidableEq n] in
lemma matrixOfCoordinates_transpose (z : n × n × Bool → ℝ) :
    matrixOfCoordinates (transposeCoordinates z) = (matrixOfCoordinates z)ᵀ := rfl

omit [Fintype n] [DecidableEq n] in
lemma matrixOfCoordinates_neg (z : n × n × Bool → ℝ) :
    matrixOfCoordinates (-z) = -matrixOfCoordinates z := rfl

omit [Fintype n] in
lemma direction_transpose (a : n × n × Bool) :
    (NoiseAlgebra.direction (transposeDirection a))ᵀ = NoiseAlgebra.direction a := by
  simp [NoiseAlgebra.direction, transposeDirection, Matrix.transpose_single]
  rfl

omit [Fintype n] [DecidableEq n] in
lemma transposeCoordinates_sub (z w : n × n × Bool → ℝ) :
    transposeCoordinates (z - w) = transposeCoordinates z - transposeCoordinates w := rfl

omit [DecidableEq n] in
lemma norm_transposeCoordinates (z : n × n × Bool → ℝ) :
    ‖transposeCoordinates z‖ = ‖z‖ := by
  have hle (w : n × n × Bool → ℝ) : ‖transposeCoordinates w‖ ≤ ‖w‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun c => norm_le_pi_norm w _
  exact le_antisymm (hle z) (by simpa only [transposeCoordinates_transpose] using hle (transposeCoordinates z))

omit [DecidableEq n] in
lemma lipschitzWith_transposeCoordinates : LipschitzWith 1 (transposeCoordinates (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm, ← transposeCoordinates_sub, norm_transposeCoordinates,
    NNReal.coe_one, one_mul, le_refl]

/-- Transpose converts the right multiplication adapter into negative left multiplication. -/
noncomputable def inverseDiffusionCoordinates (a : n × n × Bool)
    (z : n × n × Bool → ℝ) : n × n × Bool → ℝ :=
  -transposeCoordinates (diffusionCoordinates (transposeDirection a) (transposeCoordinates z))

lemma matrixOfCoordinates_inverseDiffusion (a : n × n × Bool)
    (z : n × n × Bool → ℝ) :
    matrixOfCoordinates (inverseDiffusionCoordinates a z) =
      (-InverseAlgebra.noiseScale) • (NoiseAlgebra.direction a * matrixOfCoordinates z) := by
  rw [inverseDiffusionCoordinates, matrixOfCoordinates_neg, matrixOfCoordinates_transpose,
    matrixOfCoordinates_diffusion, Matrix.transpose_smul, Matrix.transpose_mul,
    direction_transpose, matrixOfCoordinates_transpose, Matrix.transpose_transpose,
    neg_smul]

lemma norm_inverseDiffusionCoordinates_le (a : n × n × Bool) (z : n × n × Bool → ℝ) :
    ‖inverseDiffusionCoordinates a z‖ ≤ |InverseAlgebra.noiseScale| * ‖z‖ := by
  rw [inverseDiffusionCoordinates, norm_neg, norm_transposeCoordinates]
  simpa only [norm_transposeCoordinates] using
    norm_diffusionCoordinates_le (transposeDirection a) (transposeCoordinates z)

omit [Fintype n] in
lemma inverseDiffusionCoordinates_sub (a : n × n × Bool) (z w : n × n × Bool → ℝ) :
    inverseDiffusionCoordinates a (z - w) =
      inverseDiffusionCoordinates a z - inverseDiffusionCoordinates a w := by
  simp only [inverseDiffusionCoordinates, transposeCoordinates_sub, diffusionCoordinates_sub]
  abel

lemma lipschitzWith_inverseDiffusionCoordinates (a : n × n × Bool) :
    LipschitzWith ‖InverseAlgebra.noiseScale‖₊ (inverseDiffusionCoordinates a) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [dist_eq_norm, ← inverseDiffusionCoordinates_sub, coe_nnnorm,
    Real.norm_eq_abs] using norm_inverseDiffusionCoordinates_le a (z - w)

/-- True selects M, false selects the candidate inverse K. -/
noncomputable def jointDriftCoordinates (ν : ℝ)
    (z : Bool → n × n × Bool → ℝ) (b : Bool) : n × n × Bool → ℝ :=
  driftCoordinates (if b then ν else -ν) (z b)

noncomputable def jointDiffusionCoordinates (a : n × n × Bool)
    (z : Bool → n × n × Bool → ℝ) (b : Bool) : n × n × Bool → ℝ :=
  if b then diffusionCoordinates a (z b) else inverseDiffusionCoordinates a (z b)

lemma matrixOfCoordinates_jointDiffusion_M (a : n × n × Bool)
    (z : Bool → n × n × Bool → ℝ) :
    matrixOfCoordinates (jointDiffusionCoordinates a z true) =
      InverseAlgebra.noiseScale • (matrixOfCoordinates (z true) * NoiseAlgebra.direction a) :=
  matrixOfCoordinates_diffusion a (z true)

lemma matrixOfCoordinates_jointDiffusion_K (a : n × n × Bool)
    (z : Bool → n × n × Bool → ℝ) :
    matrixOfCoordinates (jointDiffusionCoordinates a z false) =
      (-InverseAlgebra.noiseScale) • (NoiseAlgebra.direction a * matrixOfCoordinates (z false)) :=
  matrixOfCoordinates_inverseDiffusion a (z false)

omit [Fintype n] [DecidableEq n] in
lemma matrixOfCoordinates_jointDrift (ν : ℝ) (z : Bool → n × n × Bool → ℝ) (b : Bool) :
    matrixOfCoordinates (jointDriftCoordinates ν z b) =
      (if b then ν else -ν) • matrixOfCoordinates (z b) :=
  matrixOfCoordinates_drift _ _

lemma lipschitzWith_jointDiffusionCoordinates (a : n × n × Bool) :
    LipschitzWith ‖InverseAlgebra.noiseScale‖₊ (jointDiffusionCoordinates a) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm, coe_nnnorm, Real.norm_eq_abs]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  have hblock : ‖jointDiffusionCoordinates a z b - jointDiffusionCoordinates a w b‖ ≤
      |InverseAlgebra.noiseScale| * ‖z b - w b‖ := by
    cases b
    · simpa only [jointDiffusionCoordinates, Bool.false_eq_true, ↓reduceIte,
        dist_eq_norm, coe_nnnorm, Real.norm_eq_abs] using
        (lipschitzWith_inverseDiffusionCoordinates a).dist_le_mul (z false) (w false)
    · simpa only [jointDiffusionCoordinates, ↓reduceIte,
        dist_eq_norm, coe_nnnorm, Real.norm_eq_abs] using
        (lipschitzWith_diffusionCoordinates a).dist_le_mul (z true) (w true)
  exact hblock.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (z - w) b)
    (abs_nonneg InverseAlgebra.noiseScale))

lemma norm_jointDiffusionCoordinates_le (a : n × n × Bool) (z : Bool → n × n × Bool → ℝ) :
    ‖jointDiffusionCoordinates a z‖ ≤ |InverseAlgebra.noiseScale| * ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  have hblock : ‖jointDiffusionCoordinates a z b‖ ≤ |InverseAlgebra.noiseScale| * ‖z b‖ := by
    cases b
    · exact norm_inverseDiffusionCoordinates_le a (z false)
    · exact norm_diffusionCoordinates_le a (z true)
  exact hblock.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm z b)
    (abs_nonneg InverseAlgebra.noiseScale))

omit [DecidableEq n] in
lemma lipschitzWith_jointDriftCoordinates (ν : ℝ) :
    LipschitzWith ‖ν‖₊ (jointDriftCoordinates (n := n) ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm, coe_nnnorm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  have hblock : ‖jointDriftCoordinates ν z b - jointDriftCoordinates ν w b‖ ≤
      ‖ν‖ * ‖z b - w b‖ := by
    cases b
    · simpa only [jointDriftCoordinates, Bool.false_eq_true, ↓reduceIte,
        dist_eq_norm, coe_nnnorm, norm_neg] using
        (lipschitzWith_driftCoordinates (-ν)).dist_le_mul (z false) (w false)
    · simpa only [jointDriftCoordinates, ↓reduceIte, dist_eq_norm, coe_nnnorm] using
        (lipschitzWith_driftCoordinates ν).dist_le_mul (z true) (w true)
  exact hblock.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (z - w) b) (norm_nonneg ν))

omit [DecidableEq n] in
lemma norm_jointDriftCoordinates_le (ν : ℝ) (z : Bool → n × n × Bool → ℝ) :
    ‖jointDriftCoordinates ν z‖ ≤ |ν| * ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  have hb : ‖jointDriftCoordinates ν z b‖ = |ν| * ‖z b‖ := by
    cases b <;> simp only [jointDriftCoordinates, Bool.false_eq_true, ↓reduceIte,
      norm_driftCoordinates, abs_neg]
  rw [hb]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z b) (abs_nonneg ν)

/-- The quadratic coefficient in the joint product MK cancels exactly. -/
lemma joint_quadratic_cancellation (M K : Matrix n n ℂ) :
    ∑ a : n × n × Bool,
      (((InverseAlgebra.noiseScale : ℝ) : ℂ) • (M * NoiseAlgebra.direction a)) *
        ((-((InverseAlgebra.noiseScale : ℝ) : ℂ)) • (NoiseAlgebra.direction a * K)) = 0 :=
  InverseAlgebra.inverse_quadratic_product M K (InverseAlgebra.noiseScale : ℂ)

lemma lipschitzWith_jointDiffusionCoordinate (a c : n × n × Bool) (b : Bool) :
    LipschitzWith ‖InverseAlgebra.noiseScale‖₊
      (fun z : Bool → n × n × Bool → ℝ => jointDiffusionCoordinates a z b c) := by
  simpa only [one_mul, Function.comp_def] using
    (LipschitzWith.eval c).comp
      ((LipschitzWith.eval b).comp (lipschitzWith_jointDiffusionCoordinates a))

omit [DecidableEq n] in
lemma lipschitzWith_jointDriftCoordinate (ν : ℝ) (b : Bool) (c : n × n × Bool) :
    LipschitzWith ‖ν‖₊
      (fun z : Bool → n × n × Bool → ℝ => jointDriftCoordinates ν z b c) := by
  simpa only [one_mul, Function.comp_def] using
    (LipschitzWith.eval c).comp
      ((LipschitzWith.eval b).comp (lipschitzWith_jointDriftCoordinates ν))

omit [DecidableEq n] in
lemma card_joint_coordinates :
    Fintype.card (Bool × (n × n × Bool)) = 4 * Fintype.card n ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_bool]
  ring

end MatrixBougerol.MultiplicativeInverseCoordinates
