module

public import MatrixBougerol.JointSourceMatrices
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Deterministic row-energy identities for the paper's right multiplicative
noise with scale 1/sqrt(2). No stochastic bracket or process is assumed. -/

@[expose] public section

open Matrix
open scoped BigOperators NNReal Matrix.Norms.L2Operator
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.InverseAlgebra
open MatrixBougerol.JointSourceMatrices

namespace MatrixBougerol.MultiplicativeRowEnergy

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def coordinateEnergy (z : n × Bool → ℝ) : ℝ := ∑ c, z c ^ 2

noncomputable def rowCoordinates (A : Matrix n n ℂ) (i : n) (c : n × Bool) : ℝ :=
  if c.2 then (A i c.1).im else (A i c.1).re

noncomputable def rowEnergy (A : Matrix n n ℂ) (i : n) : ℝ := coordinateEnergy (rowCoordinates A i)

noncomputable def rowDiffusion (a : n × n × Bool) (z : n × Bool → ℝ) (c : n × Bool) : ℝ :=
  noiseScale * (if a.2.1 = c.1 then
    if a.2.2 then (if c.2 then z (a.1,false) else -z (a.1,true)) else z (a.1,c.2) else 0)

noncomputable def rowEnergyNoise (a : n × n × Bool) (z : n × Bool → ℝ) : ℝ :=
  2 * ∑ c, z c * rowDiffusion a z c

omit [DecidableEq n] in
theorem coordinateEnergy_eq_sum (z : n × Bool → ℝ) :
    coordinateEnergy z = ∑ j, (z (j,false)^2 + z (j,true)^2) := by
  simp only [coordinateEnergy, Fintype.sum_prod_type, Fintype.sum_bool]
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

omit [DecidableEq n] in
theorem rowEnergy_eq_sum_normSq (A : Matrix n n ℂ) (i : n) :
    rowEnergy A i = ∑ j, Complex.normSq (A i j) := by
  rw [rowEnergy, coordinateEnergy_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [rowCoordinates, Bool.false_eq_true, ↓reduceIte, Complex.normSq_apply]
  ring

omit [DecidableEq n] in
theorem coordinateEnergy_nonneg (z : n × Bool → ℝ) : 0 ≤ coordinateEnergy z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq n] in
theorem rowEnergy_nonneg (A : Matrix n n ℂ) (i : n) : 0 ≤ rowEnergy A i :=
  coordinateEnergy_nonneg _

omit [DecidableEq n] in
theorem continuous_coordinateEnergy : Continuous (coordinateEnergy (n := n)) :=
  continuous_finsetSum _ fun c _ => (continuous_apply c).pow 2

omit [Fintype n] [DecidableEq n] in
theorem continuous_rowCoordinates (i : n) : Continuous (fun A : Matrix n n ℂ => rowCoordinates A i) := by
  apply continuous_pi
  intro c
  rcases c with ⟨j,b⟩
  cases b <;> simp only [rowCoordinates, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

omit [DecidableEq n] in
theorem continuous_rowEnergy (i : n) : Continuous (fun A : Matrix n n ℂ => rowEnergy A i) :=
  continuous_coordinateEnergy.comp (continuous_rowCoordinates i)

omit [Fintype n] in
theorem continuous_rowDiffusion (a : n × n × Bool) (c : n × Bool) :
    Continuous (fun z : n × Bool → ℝ => rowDiffusion a z c) := by
  unfold rowDiffusion
  split_ifs <;> fun_prop

theorem continuous_rowEnergyNoise (a : n × n × Bool) :
    Continuous (rowEnergyNoise (n := n) a) :=
  continuous_const.mul (continuous_finsetSum _ fun c _ =>
    (continuous_apply c).mul (continuous_rowDiffusion a c))

theorem rowDiffusion_eq_forward (a : n × n × Bool) (A : Matrix n n ℂ) (i : n) (c : n × Bool) :
    rowDiffusion a (rowCoordinates A i) c = rowCoordinates (forwardDiffusion a A) i c := by
  change diffusionCoordinates a (coordinatesOfMatrix A) (i,c.1,c.2) =
    coordinatesOfMatrix (forwardDiffusion a A) (i,c.1,c.2)
  have h := congrArg (fun M : Matrix n n ℂ => coordinatesOfMatrix M (i,c.1,c.2))
    (matrixOfCoordinates_diffusion a (coordinatesOfMatrix A))
  simpa only [coordinatesOfMatrix_matrixOfCoordinates, matrixOfCoordinates_coordinatesOfMatrix,
    forwardDiffusion] using h

theorem rowDiffusion_energy (a : n × n × Bool) (z : n × Bool → ℝ) :
    (∑ c, rowDiffusion a z c ^ 2) = noiseScale ^ 2 * (z (a.1,false)^2 + z (a.1,true)^2) := by
  rcases a with ⟨p,q,b⟩
  cases b <;>
    simp [rowDiffusion, Fintype.sum_prod_type, mul_pow, mul_ite]
  all_goals ring

theorem rowDiffusion_total_energy (z : n × Bool → ℝ) :
    (∑ c : n × Bool, ∑ a : n × n × Bool, rowDiffusion a z c ^ 2) =
      (Fintype.card n : ℝ) * coordinateEnergy z := by
  rw [Finset.sum_comm]
  simp_rw [rowDiffusion_energy]
  simp only [Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat]
  have hp (x : ℝ) : (Fintype.card n : ℝ) * 2 * (noiseScale^2 * x) =
      (Fintype.card n : ℝ) * x := by
    calc
      _ = (Fintype.card n : ℝ) * ((2 * noiseScale^2) * x) := by ring
      _ = _ := by rw [twice_noiseScale_sq, one_mul]
  simp_rw [hp]
  rw [← Finset.mul_sum, coordinateEnergy_eq_sum]

theorem rowEnergy_drift_identity (ν : ℝ) (z : n × Bool → ℝ) :
    (∑ c : n × Bool, (z c * (-ν * z c) + z c * (-ν * z c) +
      ∑ a : n × n × Bool, rowDiffusion a z c * rowDiffusion a z c)) =
      ((Fintype.card n : ℝ) - 2 * ν) * coordinateEnergy z := by
  have ht c : z c * (-ν * z c) + z c * (-ν * z c) = (-2 * ν) * z c ^ 2 := by ring
  simp_rw [ht, ← pow_two]
  rw [Finset.sum_add_distrib, rowDiffusion_total_energy, ← Finset.mul_sum]
  dsimp only [coordinateEnergy]
  ring

theorem rowEnergyNoise_false (p q : n) (z : n × Bool → ℝ) :
    rowEnergyNoise (p,q,false) z =
      2 * noiseScale * (z (q,false)*z (p,false) + z (q,true)*z (p,true)) := by
  simp [rowEnergyNoise, rowDiffusion, Fintype.sum_prod_type, mul_ite]
  ring

theorem rowEnergyNoise_true (p q : n) (z : n × Bool → ℝ) :
    rowEnergyNoise (p,q,true) z =
      2 * noiseScale * (-z (q,false)*z (p,true) + z (q,true)*z (p,false)) := by
  simp [rowEnergyNoise, rowDiffusion, Fintype.sum_prod_type, mul_ite]
  ring

theorem rowEnergyNoise_pair_sq (p q : n) (z : n × Bool → ℝ) :
    rowEnergyNoise (p,q,true) z ^ 2 + rowEnergyNoise (p,q,false) z ^ 2 =
      2 * ((z (q,false)^2 + z (q,true)^2) * (z (p,false)^2 + z (p,true)^2)) := by
  rw [rowEnergyNoise_true, rowEnergyNoise_false]
  calc
    _ = (2 * noiseScale^2) *
      (2 * ((z (q,false)^2 + z (q,true)^2) * (z (p,false)^2 + z (p,true)^2))) := by ring
    _ = _ := by rw [twice_noiseScale_sq, one_mul]

theorem rowEnergyNoise_sum_sq (z : n × Bool → ℝ) :
    (∑ a : n × n × Bool, rowEnergyNoise a z ^ 2) = 2 * coordinateEnergy z ^ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, rowEnergyNoise_pair_sq]
  let E := fun j => z (j,false)^2 + z (j,true)^2
  change (∑ p, ∑ q, 2 * (E q * E p)) = _
  have hi p : (∑ q, 2 * (E q * E p)) = (2 * ∑ q, E q) * E p := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hi]
  rw [← Finset.mul_sum, coordinateEnergy_eq_sum]
  dsimp only [E]
  ring

theorem rowEnergy_pos_of_rightInverse (A K : Matrix n n ℂ) (hAK : A * K = 1) (i : n) :
    0 < rowEnergy A i := by
  by_contra hp
  have hzero : rowEnergy A i = 0 := le_antisymm (le_of_not_gt hp) (rowEnergy_nonneg A i)
  have hz (c : n × Bool) : rowCoordinates A i c = 0 := by
    have hc : rowCoordinates A i c ^ 2 ≤ rowEnergy A i :=
      Finset.single_le_sum (fun k _ => sq_nonneg (rowCoordinates A i k)) (Finset.mem_univ c)
    rw [hzero] at hc
    exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))
  have hr j : A i j = 0 := Complex.ext (hz (j,false)) (hz (j,true))
  have hm : (A*K) i i = 0 := by simp [Matrix.mul_apply, hr]
  have h := congrArg (fun M : Matrix n n ℂ => M i i) hAK
  rw [hm] at h
  simp at h

theorem rowEnergy_pos_of_isUnit (A : Matrix n n ℂ) (hA : IsUnit A) (i : n) : 0 < rowEnergy A i := by
  rcases hA with ⟨u,rfl⟩
  exact rowEnergy_pos_of_rightInverse _ (↑u⁻¹) (by simp) i

end MatrixBougerol.MultiplicativeRowEnergy
