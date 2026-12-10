import ISDE.Finite.PhysicalSymmetricDynkin
import ISDE.Intertwiners.FellerNormContinuity

/-! The symmetric generator-domain assertion of Proposition 3.7 in
arXiv:2408.00717v2. After the localized strict-start Dynkin identity, the
Feller action extends it to the closed chamber and gives norm convergence
of the generator difference quotient. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE.Finite

variable {N : ℕ}

/-- Restriction of a compactly supported ambient continuous test to the
closed chamber as a C₀ function. -/
noncomputable def finiteSymmetricTestC0 (f : (Fin N → ℝ) → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) : C₀(WFin N, ℝ) where
  toFun x := f x.val
  continuous_toFun := hf.comp continuous_subtype_val
  zero_at_infty' := hc.is_zero_at_infty.comp
    ((isProperMap_iff_tendsto_cocompact.mp
      isClosed_orderedNonnegative.isClosedEmbedding_subtypeVal.isProperMap).2)

private theorem dense_simplePositive (N : ℕ) :
    Dense {x : WFin N | StrictAnti x.val ∧ ∀ i, 0 < x.val i} := by
  intro x
  let y (m : ℕ) (i : Fin N) := x.val i + ((m : ℝ) + 1)⁻¹ * ((N : ℝ) - (i.val : ℝ))
  have hε (m : ℕ) : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
  have hy (m : ℕ) : StrictAnti (y m) ∧ ∀ i, 0 < y m i := by
    refine ⟨?_, fun i => ?_⟩
    · intro i j hij
      have hi : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      exact add_lt_add_of_le_of_lt (x.property.1 hij.le)
        (mul_lt_mul_of_pos_left (sub_lt_sub_left hi _) (hε m))
    · have hi : (i.val : ℝ) < (N : ℝ) := by exact_mod_cast i.isLt
      exact add_pos_of_nonneg_of_pos (x.property.2 i) (mul_pos (hε m) (sub_pos.mpr hi))
  let row (m : ℕ) : WFin N := ⟨y m, (hy m).1.antitone, fun i => (hy m).2 i |>.le⟩
  have hεlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim : Tendsto row atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [row, y] using (hεlim.mul_const ((N : ℝ) - (i.val : ℝ))).const_add (x.val i)
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hy)

private noncomputable def evalC0 (x : WFin N) : C₀(WFin N, ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun u => u x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : C₀(WFin N, ℝ) →ₗ[ℝ] ℝ).mkContinuous 1
    fun u => by
      change ‖u.toBCF x‖ ≤ 1 * ‖u‖
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact u.toBCF.norm_coe_le_norm x

private theorem eval_integral_operator (η : ℝ) (g : C₀(WFin N, ℝ)) (x : WFin N) (T : ℝ≥0) :
    (∫ r in 0..(T:ℝ), (isFeller_finiteMatrixEigenvalueSemigroup η N).operator r.toNNReal g) x =
      ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ y, g y ∂(finiteMatrixEigenvalueSemigroup η N).kernel r.toNNReal x := by
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  let u (r : ℝ) := F.operator r.toNNReal g
  have hu : Continuous u := (F.continuous_operator g).comp continuous_real_toNNReal
  change evalC0 x (∫ r in 0..(T:ℝ), u r) = _
  rw [← (evalC0 x).intervalIntegral_comp_comm (hu.intervalIntegrable _ _),
    intervalIntegral.integral_of_le T.coe_nonneg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  exact F.operator_apply r.toNNReal g x

set_option maxHeartbeats 1200000 in
/-- The Dynkin identity as an equality in C₀ on the actual closed chamber. -/
theorem finiteMatrixEigenvalueSemigroup_operator_dynkin_symmetric (η : ℝ) (T : ℝ≥0)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ), f (z ∘ σ) = f z)
    (hK : HasCompactSupport f) :
    let F := isFeller_finiteMatrixEigenvalueSemigroup η N
    let v := finiteSymmetricTestC0 f hf.continuous hK
    let g := symmetricGeneratorC0 η f (hf.of_le (by norm_num)) hsym hK
    F.operator T v = v + ∫ r in 0..(T:ℝ), F.operator r.toNNReal g := by
  dsimp only
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  let v := finiteSymmetricTestC0 f hf.continuous hK
  let g := symmetricGeneratorC0 η f (hf.of_le (by norm_num)) hsym hK
  let a := F.operator T v
  let b := v + ∫ r in 0..(T:ℝ), F.operator r.toNNReal g
  have hclosed : IsClosed {x : WFin N | a x = b x} := isClosed_eq a.continuous b.continuous
  have hs : {x : WFin N | StrictAnti x.val ∧ ∀ i, 0 < x.val i} ⊆ {x | a x = b x} := by
    intro x hx
    let p : strictPositiveFiniteChamber N := ⟨x.val, hx⟩
    have h := finiteMatrixEigenvalueSemigroup_dynkin_symmetric_strict η p T hf hsym hK
    change a x = b x
    rw [show a x = ∫ y, f y.val ∂(finiteMatrixEigenvalueSemigroup η N).kernel T x from
      F.operator_apply T v x]
    change _ = v x + (∫ r in 0..(T:ℝ), F.operator r.toNNReal g) x
    rw [eval_integral_operator]
    exact h
  change a = b
  ext x
  exact closure_minimal hs hclosed (dense_simplePositive N x)

/-- The pointwise identity at every closed start, with all ties and zero
coordinates included. -/
theorem finiteMatrixEigenvalueSemigroup_dynkin_symmetric (η : ℝ) (x : WFin N) (T : ℝ≥0)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ), f (z ∘ σ) = f z)
    (hK : HasCompactSupport f) :
    (∫ y, f y.val ∂(finiteMatrixEigenvalueSemigroup η N).kernel T x) =
      f x.val + ∫ r in Ioc (0:ℝ) (T:ℝ),
        ∫ y, symmetricGeneratorExtension η f y.val ∂(finiteMatrixEigenvalueSemigroup η N).kernel
          r.toNNReal x := by
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  let v := finiteSymmetricTestC0 f hf.continuous hK
  let g := symmetricGeneratorC0 η f (hf.of_le (by norm_num)) hsym hK
  have h := DFunLike.congr_fun
    (finiteMatrixEigenvalueSemigroup_operator_dynkin_symmetric (N := N) η T hf hsym hK) x
  change F.operator T v x = v x + (∫ r in 0..(T:ℝ), F.operator r.toNNReal g) x at h
  rw [F.operator_apply, eval_integral_operator] at h
  exact h

/-- The actual generator in the C₀ norm agrees with the formal continuous
extension on each smooth, compactly supported symmetric ambient test. -/
theorem finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric (η : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ), f (z ∘ σ) = f z)
    (hK : HasCompactSupport f) :
    HasGeneratorValue (isFeller_finiteMatrixEigenvalueSemigroup η N).operator
      (finiteSymmetricTestC0 f hf.continuous hK)
      (symmetricGeneratorC0 η f (hf.of_le (by norm_num)) hsym hK) := by
  let F := isFeller_finiteMatrixEigenvalueSemigroup η N
  let v := finiteSymmetricTestC0 f hf.continuous hK
  let g := symmetricGeneratorC0 η f (hf.of_le (by norm_num)) hsym hK
  let u (r : ℝ) := F.operator r.toNNReal g
  have hu : Continuous u := (F.continuous_operator g).comp continuous_real_toNNReal
  have hu₀ : u 0 = g := by simp [u, F.operator_zero]
  have hPrim := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
    (hu.intervalIntegrable _ _) hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have hMean := hPrim.tendsto_slope_zero_right
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, hu₀] at hMean
  change Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹ • (F.operator t v - v)) (𝓝[>] 0) (𝓝 g)
  refine (hMean.comp tendsto_coe_time_zero_right).congr' ?_
  filter_upwards with t
  have h : F.operator t v = v + ∫ r in 0..(t:ℝ), u r :=
    finiteMatrixEigenvalueSemigroup_operator_dynkin_symmetric η t hf hsym hK
  change (t:ℝ)⁻¹ • (∫ r in 0..(t:ℝ), u r) = (t:ℝ)⁻¹ • (F.operator t v - v)
  rw [h, add_sub_cancel_left]


theorem finiteMatrixEigenvalueSemigroup_mem_generatorDomain_symmetric (η : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ), f (z ∘ σ) = f z)
    (hK : HasCompactSupport f) :
    finiteSymmetricTestC0 f hf.continuous hK ∈
      generatorDomain (isFeller_finiteMatrixEigenvalueSemigroup η N).operator :=
  mem_generatorDomain_iff.mpr ⟨_, finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric η hf hsym hK⟩

end ISDE.Finite
