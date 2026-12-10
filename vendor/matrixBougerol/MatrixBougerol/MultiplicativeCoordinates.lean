module

public import MatrixBougerol.InverseAlgebra
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
Literal real coordinates for the multiplicative matrix equation on page 4 of
arXiv:1707.09915v2. The coefficient is M dW / sqrt(2), with multiplication
on the RIGHT by each Brownian matrix direction. These are deterministic
coordinate and regularity adapters; no SDE solution is assumed or defined.
-/

@[expose] public section

open Matrix
open scoped BigOperators NNReal

namespace MatrixBougerol.MultiplicativeCoordinates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- False records the real entry; true records the imaginary entry. -/
def matrixOfCoordinates (z : n × n × Bool → ℝ) : Matrix n n ℂ :=
  fun i j => ⟨z (i, j, false), z (i, j, true)⟩

def coordinatesOfMatrix (M : Matrix n n ℂ) (c : n × n × Bool) : ℝ :=
  if c.2.2 then (M c.1 c.2.1).im else (M c.1 c.2.1).re

omit [Fintype n] [DecidableEq n] in
lemma matrixOfCoordinates_coordinatesOfMatrix (M : Matrix n n ℂ) :
    matrixOfCoordinates (coordinatesOfMatrix M) = M := by
  rfl

omit [Fintype n] [DecidableEq n] in
lemma coordinatesOfMatrix_matrixOfCoordinates (z : n × n × Bool → ℝ) :
    coordinatesOfMatrix (matrixOfCoordinates z) = z := by
  funext ⟨i, j, b⟩
  cases b <;> rfl

noncomputable def driftCoordinates (ν : ℝ) (z : n × n × Bool → ℝ) :
    n × n × Bool → ℝ := ν • z

/-- The real coordinate coefficients of right multiplication by one complex matrix unit. -/
noncomputable def diffusionCoordinates (a : n × n × Bool)
    (z : n × n × Bool → ℝ) (c : n × n × Bool) : ℝ :=
  InverseAlgebra.noiseScale *
    (if a.2.1 = c.2.1 then
      if a.2.2 then
        if c.2.2 then z (c.1, a.1, false) else -z (c.1, a.1, true)
      else z (c.1, a.1, c.2.2)
    else 0)

omit [Fintype n] [DecidableEq n] in
lemma matrixOfCoordinates_drift (ν : ℝ) (z : n × n × Bool → ℝ) :
    matrixOfCoordinates (driftCoordinates ν z) = ν • matrixOfCoordinates z := by
  ext i j
  apply Complex.ext <;> simp [matrixOfCoordinates, driftCoordinates, Complex.real_smul]

lemma matrixOfCoordinates_diffusion (a : n × n × Bool)
    (z : n × n × Bool → ℝ) :
    matrixOfCoordinates (diffusionCoordinates a z) =
      InverseAlgebra.noiseScale • (matrixOfCoordinates z * NoiseAlgebra.direction a) := by
  rcases a with ⟨p, q, b⟩
  ext i j
  have he : (matrixOfCoordinates z * NoiseAlgebra.direction (p, q, b)) i j =
      if q = j then matrixOfCoordinates z i p * (if b then Complex.I else 1) else 0 := by
    by_cases h : q = j
    · subst j
      simp [NoiseAlgebra.direction]
    · rw [ite_eq_right h]
      exact Matrix.mul_single_apply_of_ne _ p q i j (Ne.symm h) _
  rw [Matrix.smul_apply, he]
  apply Complex.ext
  all_goals by_cases h : q = j <;> cases b <;>
    simp [matrixOfCoordinates, diffusionCoordinates, h, Complex.real_smul]

omit [Fintype n] in
lemma diffusionCoordinates_sub (a : n × n × Bool) (z w : n × n × Bool → ℝ) :
    diffusionCoordinates a (z - w) = diffusionCoordinates a z - diffusionCoordinates a w := by
  funext c
  rcases a with ⟨p, q, b⟩
  rcases c with ⟨i, j, d⟩
  by_cases h : q = j <;> cases b <;> cases d <;>
    simp [diffusionCoordinates, h, mul_sub]
  ring

lemma norm_diffusionCoordinate_le (a : n × n × Bool)
    (z : n × n × Bool → ℝ) (c : n × n × Bool) :
    ‖diffusionCoordinates a z c‖ ≤ |InverseAlgebra.noiseScale| * ‖z‖ := by
  rcases a with ⟨p, q, b⟩
  rcases c with ⟨i, j, d⟩
  by_cases h : q = j
  · cases b <;> cases d <;>
      simpa only [diffusionCoordinates, Prod.fst, Prod.snd, h, ite_eq_left, Bool.false_eq_true, ↓reduceIte,
        norm_mul, norm_neg, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left (norm_le_pi_norm z _) (abs_nonneg InverseAlgebra.noiseScale)
  · simp only [diffusionCoordinates, h, ↓reduceIte, mul_zero, norm_zero]
    positivity

lemma norm_diffusionCoordinates_le (a : n × n × Bool) (z : n × n × Bool → ℝ) :
    ‖diffusionCoordinates a z‖ ≤ |InverseAlgebra.noiseScale| * ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr (norm_diffusionCoordinate_le a z)

lemma lipschitzWith_diffusionCoordinates (a : n × n × Bool) :
    LipschitzWith ‖InverseAlgebra.noiseScale‖₊ (diffusionCoordinates a) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [dist_eq_norm, ← diffusionCoordinates_sub, coe_nnnorm, Real.norm_eq_abs] using
    norm_diffusionCoordinates_le a (z - w)

omit [DecidableEq n] in
lemma lipschitzWith_driftCoordinates (ν : ℝ) :
    LipschitzWith ‖ν‖₊ (driftCoordinates (n := n) ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [driftCoordinates, dist_eq_norm, ← smul_sub, norm_smul,
    coe_nnnorm, le_refl]

omit [DecidableEq n] in
lemma norm_driftCoordinates (ν : ℝ) (z : n × n × Bool → ℝ) :
    ‖driftCoordinates ν z‖ = |ν| * ‖z‖ := by
  simp only [driftCoordinates, norm_smul, Real.norm_eq_abs]

lemma lipschitzWith_diffusionCoordinate (a c : n × n × Bool) :
    LipschitzWith ‖InverseAlgebra.noiseScale‖₊
      (fun z : n × n × Bool → ℝ => diffusionCoordinates a z c) := by
  simpa only [one_mul, Function.comp_def] using
    (LipschitzWith.eval c).comp (lipschitzWith_diffusionCoordinates a)

/-- The whole diffusion family has a dimension-independent global Lipschitz bound. -/
lemma lipschitzWith_diffusionFamily :
    LipschitzWith ‖InverseAlgebra.noiseScale‖₊
      (fun z : n × n × Bool → ℝ => fun a => diffusionCoordinates a z) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm, coe_nnnorm, Real.norm_eq_abs]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  change ‖diffusionCoordinates a z - diffusionCoordinates a w‖ ≤ _
  rw [← diffusionCoordinates_sub]
  exact norm_diffusionCoordinates_le a (z - w)

/-- Homogeneous linear growth for the entire coordinate diffusion family. -/
lemma norm_diffusionFamily_le (z : n × n × Bool → ℝ) :
    ‖fun a => diffusionCoordinates a z‖ ≤ |InverseAlgebra.noiseScale| * ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => norm_diffusionCoordinates_le a z

lemma noiseScale_nonneg : 0 ≤ InverseAlgebra.noiseScale := by
  dsimp [InverseAlgebra.noiseScale]
  positivity

omit [DecidableEq n] in
lemma card_coordinates : Fintype.card (n × n × Bool) = 2 * Fintype.card n ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_bool]
  ring

end MatrixBougerol.MultiplicativeCoordinates
