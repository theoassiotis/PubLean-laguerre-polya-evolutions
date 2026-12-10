import ISDE.Approximation.AngularFourier
import ISDE.Approximation.WeakDeterminant




open Filter MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators FourierTransform LineDeriv SchwartzMap Topology

namespace ISDE.Approximation

private noncomputable def tupleCoordinates (K : ℕ) :
    EuclideanSpace ℝ (Fin K) ≃L[ℝ] (Fin K → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ _

private noncomputable def euclideanTest {K : ℕ} (g : 𝓢(Fin K → ℝ, ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin K), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (tupleCoordinates K)
    (g.postcompCLM Complex.ofRealCLM)

private theorem euclideanTest_apply {K : ℕ} (g : 𝓢(Fin K → ℝ, ℝ))
    (x : EuclideanSpace ℝ (Fin K)) : euclideanTest g x = (g (tupleCoordinates K x) : ℂ) := rfl

private theorem euclideanTest_lineDeriv {K : ℕ} (v : Fin K → ℝ) (g : 𝓢(Fin K → ℝ, ℝ)) :
    euclideanTest (∂_{v} g) = ∂_{(tupleCoordinates K).symm v} (euclideanTest g) := by
  have hp : (∂_{v} g : 𝓢(Fin K → ℝ, ℝ)).postcompCLM Complex.ofRealCLM =
      ∂_{v} (g.postcompCLM Complex.ofRealCLM) := by
    ext x
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change Complex.ofRealCLM (fderiv ℝ (g : (Fin K → ℝ) → ℝ) x v) =
      fderiv ℝ (Complex.ofRealCLM ∘ (g : (Fin K → ℝ) → ℝ)) x v
    rw [fderiv_comp _ Complex.ofRealCLM.differentiableAt g.differentiable.differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  unfold euclideanTest
  rw [hp, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The normalized transform of a real tuple test, using the
Lebesgue-preserving identification with a Euclidean space. -/
noncomputable def angularTupleTest {K : ℕ} (h : 𝓢(Fin K → ℝ, ℝ)) (z : Fin K → ℝ) : ℂ :=
  angularFourierTest (euclideanTest h) ((tupleCoordinates K).symm z)

/-- The positive angular phase in tuple coordinates. -/
noncomputable def tupleAngularPhase {K : ℕ} (z x : Fin K → ℝ) : ℂ :=
  Complex.exp ((∑ i, (z i : ℂ) * (x i : ℂ)) * Complex.I)

theorem continuous_tupleAngularPhase {K : ℕ} :
    Continuous (fun p : (Fin K → ℝ) × (Fin K → ℝ) => tupleAngularPhase p.1 p.2) := by
  unfold tupleAngularPhase
  fun_prop

@[simp] theorem norm_tupleAngularPhase {K : ℕ} (z x : Fin K → ℝ) :
    ‖tupleAngularPhase z x‖ = 1 := by
  unfold tupleAngularPhase
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
    Complex.norm_exp_ofReal_mul_I (∑ i, z i * x i)

theorem integral_tupleAngularPhase_mul_angularTupleTest {K : ℕ}
    (g : 𝓢(Fin K → ℝ, ℝ)) (x : Fin K → ℝ) :
    (∫ z, tupleAngularPhase z x * angularTupleTest g z) = (g x : ℂ) := by
  let e := tupleCoordinates K
  have h := integral_angularPhase_mul_angularFourierTest (euclideanTest g) (e.symm x)
  have hvol := (PiLp.volume_preserving_toLp (Fin K)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurableEmbedding
    (fun z => angularPhase z (e.symm x) * angularFourierTest (euclideanTest g) z)
  rw [← hvol] at h
  have hx : euclideanTest g (e.symm x) = (g x : ℂ) := by simp [euclideanTest_apply, e]
  rw [hx] at h
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans h
  change tupleAngularPhase z x * angularTupleTest g z =
    angularPhase (e.symm z) (e.symm x) * angularTupleTest g z
  congr 1
  unfold tupleAngularPhase angularPhase
  have hi : inner ℝ (e.symm z) (e.symm x) = ∑ i, z i * x i := by
    simp [e, tupleCoordinates, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]
  rw [hi, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]

private theorem angularTupleTest_applyDirections {K : ℕ}
    (L : List (Fin K → ℝ)) (h : 𝓢(Fin K → ℝ, ℝ)) (z : Fin K → ℝ) :
    angularTupleTest (applyDirections L h) z =
      (L.map (fun v => Complex.I *
        (inner ℝ ((tupleCoordinates K).symm z) ((tupleCoordinates K).symm v) : ℝ))).prod *
        angularTupleTest h z := by
  induction L with
  | nil => simp
  | cons v vs ih =>
    simp only [angularTupleTest, applyDirections_cons, euclideanTest_lineDeriv,
      angularFourierTest_lineDeriv, List.map_cons, List.prod_cons, mul_assoc]
    rw [show angularFourierTest (euclideanTest (applyDirections vs h)) ((tupleCoordinates K).symm z) =
      _ from ih]
    rfl

theorem angularTupleTest_integrable {K : ℕ} (g : 𝓢(Fin K → ℝ, ℝ)) :
    Integrable (angularTupleTest g) := by
  have he := PiLp.volume_preserving_toLp (Fin K)
  have h := integrable_angularFourierTest (euclideanTest g)
  exact (he.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurableEmbedding).mpr h

private theorem charFun_map_tupleCoordinates {K : ℕ} (ν : Fin K → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] (z : Fin K → ℝ) :
    charFun ((Measure.pi ν).map (tupleCoordinates K).symm) ((tupleCoordinates K).symm z) =
      ∏ i, charFun (ν i) (z i) := by
  rw [charFun_apply, integral_map (tupleCoordinates K).symm.continuous.measurable.aemeasurable
    (by fun_prop)]
  simp_rw [charFun_apply_real]
  rw [← integral_fintype_prod_eq_prod]
  apply integral_congr_ae
  filter_upwards with y
  have hi : inner ℝ ((tupleCoordinates K).symm y) ((tupleCoordinates K).symm z) =
      ∑ i, z i * y i := by
    simp [tupleCoordinates, EuclideanSpace.inner_toLp_toLp, dotProduct]
  rw [hi, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp only [Complex.ofReal_mul]

/-- Fourier pairing with a product of scalar probability laws. -/
theorem integral_tupleTest_eq_fourier_product {K : ℕ} (ν : Fin K → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] (g : 𝓢(Fin K → ℝ, ℝ)) :
    ((∫ y, g y ∂Measure.pi ν : ℝ) : ℂ) =
      ∫ z, (∏ i, charFun (ν i) (z i)) * angularTupleTest g z := by
  let e := tupleCoordinates K
  let ρ := (Measure.pi ν).map e.symm
  have h := integral_charFun_mul_angularFourierTest ρ (euclideanTest g)
  have hρ : (∫ y, euclideanTest g y ∂ρ) =
      ((∫ y, g y ∂Measure.pi ν : ℝ) : ℂ) := by
    dsimp only [ρ]
    rw [integral_map e.symm.continuous.measurable.aemeasurable
      (euclideanTest g).continuous.measurable.aestronglyMeasurable]
    have hg (x : Fin K → ℝ) : euclideanTest g (e.symm x) = (g x : ℂ) := by
      rw [euclideanTest_apply]
      change (g (e (e.symm x)) : ℂ) = _
      rw [e.apply_symm_apply]
    simp_rw [hg]
    exact integral_complex_ofReal
  rw [hρ] at h
  have hvol := (PiLp.volume_preserving_toLp (Fin K)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurableEmbedding
    (fun z => charFun ρ z * angularFourierTest (euclideanTest g) z)
  rw [← hvol] at h
  exact h.symm.trans (integral_congr_ae (Eventually.of_forall fun z => by
    change charFun ((Measure.pi ν).map e.symm) (e.symm z) * angularTupleTest g z = _
    rw [charFun_map_tupleCoordinates ν z]))

/-- The polynomial multiplier from differentiating the determinant
test. Its indices agree with the row-to-coordinate permutation. -/
noncomputable def determinantFourierWeight {K : ℕ} (σ : Equiv.Perm (Fin K))
    (g : 𝓢(Fin K → ℝ, ℝ)) (z : Fin K → ℝ) : ℂ :=
  (∏ i, (Complex.I * (z (σ i) : ℂ)) ^ i.val) * angularTupleTest g z

private theorem prod_flatMap {ι κ : Type*} (l : List ι)
    (f : ι → List κ) (a : κ → ℂ) :
    ((l.flatMap f).map a).prod = (l.map fun i => ((f i).map a).prod).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, ih]

theorem angularTupleTest_determinantDirections {K : ℕ} (σ : Equiv.Perm (Fin K))
    (g : 𝓢(Fin K → ℝ, ℝ)) :
    angularTupleTest (applyDirections (determinantDirections σ).reverse g) =
      determinantFourierWeight σ g := by
  funext z
  rw [angularTupleTest_applyDirections, determinantFourierWeight, List.map_reverse,
    List.prod_reverse]
  congr 1
  unfold determinantDirections
  have he (j : Fin K) :
      inner ℝ ((tupleCoordinates K).symm z) ((tupleCoordinates K).symm (Pi.single j 1)) = z j := by
    change inner ℝ (toLp 2 z) (EuclideanSpace.single j 1) = z j
    rw [EuclideanSpace.inner_single_right]
    simp
  simp only [prod_flatMap, List.map_replicate, List.prod_replicate, he,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply]

theorem integrable_determinantFourierWeight {K : ℕ} (σ : Equiv.Perm (Fin K))
    (g : 𝓢(Fin K → ℝ, ℝ)) : Integrable (determinantFourierWeight σ g) :=
  angularTupleTest_determinantDirections σ g ▸ angularTupleTest_integrable _

/-- The weak determinant is the sum of the product Fourier pairings with
the scalar laws, as in Proposition 2.43. -/
theorem weakSplineDeterminant_eq_fourier {K : ℕ} (ν : Fin K → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] (g : 𝓢(Fin K → ℝ, ℝ)) :
    (weakSplineDeterminant ν g : ℂ) =
      ((fullDeterminantPrefactor K : ℂ) * (-1) ^ (K * (K - 1) / 2)) *
        ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∫ z, (∏ i, charFun (ν (σ.symm i)) (z i)) * determinantFourierWeight σ g z := by
  unfold weakSplineDeterminant
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  letI (i : Fin K) : IsFiniteMeasure ((ν ∘ σ.symm) i) :=
    inferInstanceAs (IsFiniteMeasure (ν (σ.symm i)))
  rw [integral_tupleTest_eq_fourier_product (ν ∘ σ.symm),
    angularTupleTest_determinantDirections]
  rfl

/-- The characteristic functions and polynomial multipliers are the rows of
the determinant in the Fourier form of Proposition 2.43. -/
noncomputable def splineFourierMatrix {K : ℕ} (ν : Fin K → Measure ℝ)
    (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j => (Complex.I * (z j : ℂ)) ^ i.val * charFun (ν i) (z j)

theorem det_splineFourierMatrix_mul_test {K : ℕ} (ν : Fin K → Measure ℝ)
    (g : 𝓢(Fin K → ℝ, ℝ)) (z : Fin K → ℝ) :
    (splineFourierMatrix ν z).det * angularTupleTest g z =
      ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((∏ i, charFun (ν (σ.symm i)) (z i)) * determinantFourierWeight σ g z) := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  have hprod :=
    Equiv.prod_comp σ.symm (fun i => charFun (ν i) (z (σ i)))
  simp only [Equiv.apply_symm_apply] at hprod
  simp only [splineFourierMatrix, Matrix.transpose_apply, Matrix.of_apply,
    Finset.prod_mul_distrib, ← hprod, determinantFourierWeight]
  ac_rfl

theorem weakSplineDeterminant_eq_integral_fourierMatrix {K : ℕ} (ν : Fin K → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (g : 𝓢(Fin K → ℝ, ℝ)) :
    (weakSplineDeterminant ν g : ℂ) =
      ((fullDeterminantPrefactor K : ℂ) * (-1) ^ (K * (K - 1) / 2)) *
        ∫ z, (splineFourierMatrix ν z).det * angularTupleTest g z := by
  rw [weakSplineDeterminant_eq_fourier]
  simp_rw [det_splineFourierMatrix_mul_test]
  have hp (σ : Equiv.Perm (Fin K)) :
      Integrable (fun z => (∏ i, charFun (ν (σ.symm i)) (z i)) * determinantFourierWeight σ g z) := by
    apply (integrable_determinantFourierWeight σ g).bdd_mul
    · exact (Finset.measurable_fun_prod _ fun i _ =>
        measurable_charFun.comp (measurable_pi_apply i)).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_charFun_le_one (z i))
  congr 1
  rw [integral_finsetSum _ (fun σ _ => (hp σ).const_mul _)]
  simp only [integral_const_mul]

end ISDE.Approximation
