import ISDE.Intertwiners.PositivePureMatrixSeries
import Mathlib.Analysis.Matrix.Order

/-! Finite unitary equivariance and positivity of the concrete rank-one model.

The Gaussian-vector isometry argument follows `OV.StandardGaussianVectors`
and `OV.RankOneInvariance` in the bundled `OV` library. Here the coefficients are
nonnegative and the scalar diagonal is the remaining mass. 
-/

open Matrix MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology ComplexOrder

namespace ISDE

open OV.MatrixModel

private noncomputable def scaledGaussianVector (N : ℕ) :
    Measure (EuclideanSpace ℂ (Fin N)) :=
  (stdGaussian (EuclideanSpace ℂ (Fin N))).map (fun v => (Real.sqrt 2)⁻¹ • v)

private theorem map_toLp_positiveGaussianVector (N : ℕ) :
    (Measure.infinitePi (fun _ : Fin N => positiveStandardComplexGaussian)).map (toLp 2) =
      scaledGaussianVector N := by
  have he := Measure.pi_map_pi (μ := fun _ : Fin N => stdGaussian ℂ)
    (f := fun _ (z : ℂ) => (Real.sqrt 2)⁻¹ • z) (fun _ => by fun_prop)
  change (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map
    (fun x i => (Real.sqrt 2)⁻¹ • x i) =
      Measure.pi (fun _ : Fin N => positiveStandardComplexGaussian) at he
  rw [Measure.infinitePi_eq_pi, ← he, Measure.map_map (by fun_prop) (by fun_prop),
    scaledGaussianVector, ← stdGaussian_complex_pi, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

private theorem scaledGaussianVector_map_unitary {N : ℕ} (U : UnitaryMatrix N) :
    (scaledGaussianVector N).map (unitaryVectorEquiv U) = scaledGaussianVector N := by
  rw [scaledGaussianVector, Measure.map_map (unitaryVectorEquiv U).continuous.measurable
    (by fun_prop)]
  have he : (unitaryVectorEquiv U) ∘ (fun v => (Real.sqrt 2)⁻¹ • v) =
      (fun v => (Real.sqrt 2)⁻¹ • v) ∘ (unitaryVectorEquiv U) := by
    funext v
    exact (unitaryVectorRealEquiv U).map_smul _ _
  rw [he, ← Measure.map_map (by fun_prop) (unitaryVectorEquiv U).continuous.measurable,
    stdGaussian_unitary_invariant]

private theorem gaussianColumn_map_mulVec {N : ℕ} (U : UnitaryMatrix N) :
    (Measure.infinitePi (fun _ : Fin N => positiveStandardComplexGaussian)).map
      ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ ·) =
      Measure.infinitePi (fun _ : Fin N => positiveStandardComplexGaussian) := by
  let F : (Fin N → ℂ) → (Fin N → ℂ) := ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ ·)
  have hF : Measurable F := by
    dsimp [F]
    fun_prop
  have hLp : MeasurableEmbedding (toLp 2 : (Fin N → ℂ) → EuclideanSpace ℂ (Fin N)) :=
    (PiLp.continuous_toLp 2 _).measurable.measurableEmbedding (WithLp.toLp_injective 2)
  apply hLp.map_injective
  rw [Measure.map_map hLp.measurable hF, map_toLp_positiveGaussianVector]
  have he : toLp 2 ∘ F = unitaryVectorEquiv U ∘ toLp 2 := rfl
  rw [he, ← Measure.map_map (unitaryVectorEquiv U).continuous.measurable hLp.measurable,
    map_toLp_positiveGaussianVector, scaledGaussianVector_map_unitary]

theorem positiveGaussianArrayLaw_map_unitary {N : ℕ} (U : UnitaryMatrix N) :
    (positiveGaussianArrayLaw (Fin N)).map
      (fun ξ m => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ ξ m) =
      positiveGaussianArrayLaw (Fin N) := by
  unfold positiveGaussianArrayLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => by fun_prop)]
  simp_rw [gaussianColumn_map_mulVec U]

/-- Whole-matrix partial sums with the residual scalar diagonal. -/
noncomputable def positivePureFinitePartial {N : ℕ} (w : OmegaPlus)
    (ξ : ℕ → Fin N → ℂ) (n : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (positivePureResidualMass w : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    ∑ m ∈ Finset.range n, (particles w).val m • Matrix.vecMulVec (ξ m) (star (ξ m))

private theorem positivePureFinitePartial_apply {N : ℕ} (w : OmegaPlus)
    (ξ : ℕ → Fin N → ℂ) (n : ℕ) (i j : Fin N) :
    positivePureFinitePartial w ξ n i j =
      (if i = j then (positivePureResidualMass w : ℂ) else 0) +
        ∑ m ∈ Finset.range n, positivePureRankOneTerm w ξ m i j := by
  simp [positivePureFinitePartial, positivePureRankOneTerm, Matrix.one_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Complex.real_smul]

theorem positivePureFinitePartial_posSemidef {N : ℕ} (w : OmegaPlus)
    (ξ : ℕ → Fin N → ℂ) (n : ℕ) :
    (positivePureFinitePartial w ξ n).PosSemidef :=
  ((Matrix.PosSemidef.one).smul (positivePureResidualMass_nonneg w)).add <|
    Matrix.posSemidef_sum _ fun m _ =>
      (Matrix.posSemidef_vecMulVec_self_star (ξ m)).smul ((particles w).property.2 m)

private theorem tendsto_positivePureFinitePartial {N : ℕ} (w : OmegaPlus)
    (ξ : ℕ → Fin N → ℂ)
    (hξ : ∀ i j : Fin N, Summable (fun m => ‖positivePureRankOneTerm w ξ m i j‖)) :
    Tendsto (positivePureFinitePartial w ξ) atTop (𝓝 (positivePureFiniteMatrix w ξ).val) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [positivePureFinitePartial_apply]
  exact ((hξ i j).of_norm.hasSum.tendsto_sum_nat).const_add _

theorem ae_positivePureFinite_posSemidef (N : ℕ) (w : OmegaPlus) :
    ∀ᵐ ξ ∂positiveGaussianArrayLaw (Fin N), (positivePureFiniteMatrix w ξ).val.PosSemidef := by
  filter_upwards [ae_summable_positivePureRankOneTerm (Fin N) w] with ξ hξ
  exact posSemidef_is_closed.mem_of_tendsto (tendsto_positivePureFinitePartial w ξ hξ)
    (Eventually.of_forall (positivePureFinitePartial_posSemidef w ξ))

private theorem positivePureFinitePartial_unitary {N : ℕ} (U : UnitaryMatrix N)
    (w : OmegaPlus) (ξ : ℕ → Fin N → ℂ) (n : ℕ) :
    positivePureFinitePartial w (fun ξn => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ ξ ξn) n =
      (U : Matrix (Fin N) (Fin N) ℂ) * positivePureFinitePartial w ξ n *
        star (U : Matrix (Fin N) (Fin N) ℂ) := by
  have hU := Unitary.coe_mul_star_self U
  simp only [Unitary.coe_star] at hU
  unfold positivePureFinitePartial
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rfl

/-- The explicit finite model is unitarily invariant. Both sides are limits
of exactly equivariant partial sums on one joint full-measure event. -/
theorem positivePureFiniteMatrixLaw_invariant (N : ℕ) (w : OmegaPlus) :
    UnitarilyInvariant (positivePureFiniteMatrixLaw N w) := by
  intro U
  let G : (ℕ → Fin N → ℂ) → (ℕ → Fin N → ℂ) :=
    fun ξ m => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ ξ m
  have hG : Measurable G := by
    dsimp [G]
    fun_prop
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  have hM := measurable_positivePureFiniteMatrix N w
  have hmap : (positiveGaussianArrayLaw (Fin N)).map G = positiveGaussianArrayLaw (Fin N) :=
    positiveGaussianArrayLaw_map_unitary U
  have hpres : MeasurePreserving G (positiveGaussianArrayLaw (Fin N))
      (positiveGaussianArrayLaw (Fin N)) := ⟨hG, hmap⟩
  rw [positivePureFiniteMatrixLaw, Measure.map_map hU hM]
  conv_rhs => rw [← hmap, Measure.map_map hM hG]
  apply Measure.map_congr
  have hae := ae_summable_positivePureRankOneTerm (Fin N) w
  filter_upwards [hae, hpres.quasiMeasurePreserving.ae hae] with ξ hξ hGξ
  apply Subtype.ext
  have hcont : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ =>
      (U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) := by
    fun_prop
  have h₁ := (hcont.tendsto (positivePureFiniteMatrix w ξ).val).comp
    (tendsto_positivePureFinitePartial w ξ hξ)
  have h₂ := tendsto_positivePureFinitePartial w (G ξ) hGξ
  exact tendsto_nhds_unique h₁ (h₂.congr fun n => positivePureFinitePartial_unitary U w ξ n)

end ISDE
