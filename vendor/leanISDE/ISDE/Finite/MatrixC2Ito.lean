import ISDE.Finite.MatrixSDE
import MatrixBougerol.GeneralContinuousVectorIto
import MatrixBougerol.ContinuousLocalItoLinearity

/-! The actual multi-driver Itô formula for (74), with the derivatives
contracted with each full noise direction. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.GeneralContinuousVectorIto
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ContinuousLocalItoLocality

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem linearMap_apply_eq_sum {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (L : (I → ℝ) →L[ℝ] E) (x : I → ℝ) :
    L x = ∑ i, x i • L (Pi.single i 1) := by
  have h (i : I) : Pi.single i (x i) = x i • Pi.single i (1:ℝ) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  conv_lhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum, h, map_smul]

/-- The first derivative evaluated in one complete matrix noise direction. -/
noncomputable def matrixCoordinateTestNoise (f : MatrixCoordinates N → ℝ)
    (z : MatrixCoordinates N) (u : MatrixDriverIndex N) : ℝ :=
  fderiv ℝ f z (fun i => noiseCoordinate z i u)

/-- The Fréchet derivatives applied to the matrix drift and all noise directions. -/
noncomputable def matrixCoordinateTestGenerator (η : ℝ) (f : MatrixCoordinates N → ℝ)
    (z : MatrixCoordinates N) : ℝ :=
  fderiv ℝ f z (driftCoordinate η z) +
    (1 / 2 : ℝ) * ∑ u : MatrixDriverIndex N,
      fderiv ℝ (fderiv ℝ f) z (fun i => noiseCoordinate z i u) (fun i => noiseCoordinate z i u)

theorem continuous_matrixCoordinateTestNoise (f : MatrixCoordinates N → ℝ)
    (hf : ContDiff ℝ 2 f) (u : MatrixDriverIndex N) :
    Continuous (fun z => matrixCoordinateTestNoise f z u) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply (continuous_pi fun i => continuous_noiseCoordinate i u)

theorem continuous_matrixCoordinateTestGenerator (η : ℝ) (f : MatrixCoordinates N → ℝ)
    (hf : ContDiff ℝ 2 f) : Continuous (matrixCoordinateTestGenerator η f) := by
  have h₂ : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  apply Continuous.add
    ((hf.continuous_fderiv (by norm_num)).clm_apply (continuous_pi fun i => continuous_driftCoordinate η i))
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro u _
  exact (h₂.clm_apply (continuous_pi fun i => continuous_noiseCoordinate i u)).clm_apply
    (continuous_pi fun i => continuous_noiseCoordinate i u)

private theorem matrixCoordinateTestGenerator_eq_sums (η : ℝ) (f : MatrixCoordinates N → ℝ)
    (z : MatrixCoordinates N) :
    matrixCoordinateTestGenerator η f z =
      (∑ i, vectorPartial f i z * driftCoordinate η z i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, vectorSecondPartial f i j z *
          ∑ u : MatrixDriverIndex N, noiseCoordinate z i u * noiseCoordinate z j u := by
  unfold matrixCoordinateTestGenerator
  congr 1
  · rw [linearMap_apply_eq_sum]
    simp only [vectorPartial, smul_eq_mul, mul_comm]
  congr 1
  calc
    _ = ∑ u : MatrixDriverIndex N, ∑ i, ∑ j,
        vectorSecondPartial f i j z * (noiseCoordinate z i u * noiseCoordinate z j u) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [linearMap_apply_eq_sum (fderiv ℝ (fderiv ℝ f) z)]
      simp only [_root_.sum_apply, _root_.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [linearMap_apply_eq_sum (fderiv ℝ (fderiv ℝ f) z (Pi.single i 1))]
      simp only [smul_eq_mul, Finset.mul_sum, vectorSecondPartial]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, ∑ u : MatrixDriverIndex N,
        vectorSecondPartial f i j z * (noiseCoordinate z i u * noiseCoordinate z j u) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

set_option maxHeartbeats 1500000 in
/-- Apply the checked Itô formula to any globally C² observable of the
actual Hermitian solution, with one local integral per original Brownian driver. -/
theorem MatrixSDESolution.ito_C2_fixedTime
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} {H₀ : Hermitian N} (X : MatrixSDESolution D η H₀)
    (f : MatrixCoordinates N → ℝ) (hf : ContDiff ℝ 2 f) (T : ℝ≥0) :
    (fun w => f (X.X T w) - f (X.X 0 w)) =ᵐ[P] fun w =>
      (∑ u : MatrixDriverIndex N,
        continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
          (fun t w' => matrixCoordinateTestNoise f (X.X t w') u)
          (fun t => (continuous_matrixCoordinateTestNoise f hf u).comp_stronglyMeasurable (X.adapted t))
          (X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise f hf u).comp hc) T w) +
      ∫ r in Ioc (0 : ℝ) (T : ℝ), matrixCoordinateTestGenerator η f (X.X r.toNNReal w) := by
  let Y := X.X
  let b (t : ℝ≥0) (w : Ω) := driftCoordinate η (Y t w)
  let K (i : MatrixCoordinate N) (u : MatrixDriverIndex N) (t : ℝ≥0) (w : Ω) :=
    noiseCoordinate (Y t w) i u
  have hb (i : MatrixCoordinate N) : ∀ᵐ w ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => b r.toNNReal w i) volume s t :=
    X.continuous.mono fun w hc s t =>
      ((continuous_driftCoordinate η i).comp (hc.comp continuous_real_toNNReal)).intervalIntegrable s t
  have hKa i u : StronglyAdapted D.filtration (K i u) :=
    fun t => (continuous_noiseCoordinate i u).comp_stronglyMeasurable (X.adapted t)
  have hKc i u : ∀ᵐ w ∂P, Continuous (fun t => K i u t w) :=
    X.continuous.mono fun _ hc => (continuous_noiseCoordinate i u).comp hc
  have hSDE (i : MatrixCoordinate N) (t : ℝ≥0) :
      (fun w => Y t w i - Y 0 w i - (∫ r in Ioc (0:ℝ) (t:ℝ), b r.toNNReal w i)) =ᵐ[P]
        fun w => ∑ u, continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
          (K i u) (hKa i u) (hKc i u) t w := by
    filter_upwards [X.equation, X.initial] with w heq hz
    change Y 0 w = matrixCoordinates N H₀ at hz
    have h := heq t i
    change Y t w i = matrixCoordinates N H₀ i +
        (∫ r in Ioc (0:ℝ) (t:ℝ), b r.toNNReal w i) +
        ∑ u, continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
          (K i u) (hKa i u) (hKc i u) t w at h
    rw [h, hz]
    abel
  have hIto := continuous_vector_ito_C2_fixedTime D.B D.brownian D.filtration D.adapted D.independent
    D.cross D.joint Y b K X.adapted X.continuous hb hKa hKc hSDE f hf T
  let W (u : MatrixDriverIndex N) (i : MatrixCoordinate N) (t : ℝ≥0) (w : Ω) :=
    vectorPartial f i (Y t w) * K i u t w
  have hWa (u : MatrixDriverIndex N) (i : MatrixCoordinate N) : StronglyAdapted D.filtration (W u i) :=
    fun t => ((vectorPartial_continuous f hf i).comp_stronglyMeasurable (X.adapted t)).mul (hKa i u t)
  have hWc (u : MatrixDriverIndex N) (i : MatrixCoordinate N) :
      ∀ᵐ w ∂P, Continuous (fun t => W u i t w) :=
    X.continuous.mono fun _ hc => ((vectorPartial_continuous f hf i).comp hc).mul
      ((continuous_noiseCoordinate i u).comp hc)
  have hWsum (u : MatrixDriverIndex N) :
      finiteLinearProcess (fun _ : MatrixCoordinate N => 1) (W u) =
        fun t w => matrixCoordinateTestNoise f (Y t w) u := by
    funext t w
    rw [matrixCoordinateTestNoise, linearMap_apply_eq_sum]
    simp [finiteLinearProcess, W, K, vectorPartial, mul_comm]
  have hLin (u : MatrixDriverIndex N) :=
    continuousLocalIto_finite_linear (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (fun _ => 1) (W u) (hWa u) (hWc u)
  have hAgree (u : MatrixDriverIndex N) :=
    continuousLocalIto_indistinguishable (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (finiteLinearProcess (fun _ => 1) (W u)) (fun t w => matrixCoordinateTestNoise f (Y t w) u)
      (finiteLinearProcess_adapted D.filtration _ _ (hWa u))
      (fun t => (continuous_matrixCoordinateTestNoise f hf u).comp_stronglyMeasurable (X.adapted t))
      (finiteLinearProcess_continuous _ _ (hWc u))
      (X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise f hf u).comp hc)
      (Eventually.of_forall fun w t => congrFun (congrFun (hWsum u) t) w)
  filter_upwards [hIto, X.continuous, ae_all_iff.mpr hLin, ae_all_iff.mpr hAgree]
    with w hw hcont hlin hagree
  rw [hw, Finset.sum_comm]
  have hstoch (u : MatrixDriverIndex N) :
      (∑ i, partialIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
        Y X.adapted X.continuous (K i u) (hKa i u) (hKc i u) f hf i T w) =
        continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
          (fun t w' => matrixCoordinateTestNoise f (Y t w') u)
          (fun t => (continuous_matrixCoordinateTestNoise f hf u).comp_stronglyMeasurable (X.adapted t))
          (X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise f hf u).comp hc) T w := by
    rw [← hagree u T, hlin u T]
    simp only [one_mul]
    rfl
  simp_rw [hstoch]
  have hInt {g : MatrixCoordinates N → ℝ} (hg : Continuous g) :
      IntegrableOn (fun r : ℝ => g (Y r.toNNReal w)) (Ioc (0:ℝ) (T:ℝ)) :=
    ((hg.comp (hcont.comp continuous_real_toNNReal)).intervalIntegrable 0 (T:ℝ)).1
  have hg₁ (i : MatrixCoordinate N) : Continuous (fun z : MatrixCoordinates N =>
      vectorPartial f i z * driftCoordinate η z i) :=
    (vectorPartial_continuous f hf i).mul (continuous_driftCoordinate η i)
  have hg₂ (i j : MatrixCoordinate N) : Continuous (fun z : MatrixCoordinates N =>
      vectorSecondPartial f i j z * ∑ u : MatrixDriverIndex N, noiseCoordinate z i u * noiseCoordinate z j u) :=
    (vectorSecondPartial_continuous f hf i j).mul
      (continuous_finsetSum _ fun u _ => (continuous_noiseCoordinate i u).mul (continuous_noiseCoordinate j u))
  change _ = _ + ∫ r in Ioc (0:ℝ) (T:ℝ), matrixCoordinateTestGenerator η f (Y r.toNNReal w)
  simp only [matrixCoordinateTestGenerator_eq_sums]
  rw [integral_add, integral_const_mul, integral_finsetSum]
  · rw [integral_finsetSum]
    · simp_rw [integral_finsetSum _ (fun j _ => hInt (hg₂ _ j))]
      ring
    · intro i _
      exact hInt (continuous_finsetSum _ fun j _ => hg₂ i j)
  · intro i _
    exact hInt (hg₁ i)
  · exact hInt (continuous_finsetSum _ fun i _ => hg₁ i)
  · exact hInt ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hg₂ i j).const_mul _)

/-- The matrix Itô identity holds at all times on one event of full measure. -/
theorem MatrixSDESolution.ito_C2
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} {H₀ : Hermitian N} (X : MatrixSDESolution D η H₀)
    (f : MatrixCoordinates N → ℝ) (hf : ContDiff ℝ 2 f) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0, f (X.X T w) - f (X.X 0 w) =
      (∑ u : MatrixDriverIndex N,
        continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
          (fun t w' => matrixCoordinateTestNoise f (X.X t w') u)
          (fun t => (continuous_matrixCoordinateTestNoise f hf u).comp_stronglyMeasurable (X.adapted t))
          (X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise f hf u).comp hc) T w) +
        ∫ r in Ioc (0 : ℝ) (T : ℝ), matrixCoordinateTestGenerator η f (X.X r.toNNReal w) := by
  let h (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal
  have hd : DenseRange h :=
    (show DenseRange Real.toNNReal from
      (show Function.Surjective Real.toNNReal from fun t => ⟨(t : ℝ), Real.toNNReal_coe⟩).denseRange).comp
      Rat.denseRange_cast continuous_real_toNNReal
  let I (u : MatrixDriverIndex N) :=
    continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (fun t w' => matrixCoordinateTestNoise f (X.X t w') u)
      (fun t => (continuous_matrixCoordinateTestNoise f hf u).comp_stronglyMeasurable (X.adapted t))
      (X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise f hf u).comp hc)
  have hIc (u : MatrixDriverIndex N) : ∀ᵐ w ∂P, Continuous (fun t => I u t w) :=
    (continuousLocalIto_spec (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (fun t w' => matrixCoordinateTestNoise f (X.X t w') u)
      (fun t => (continuous_matrixCoordinateTestNoise f hf u).comp_stronglyMeasurable (X.adapted t))
      (X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise f hf u).comp hc)).2.1
  filter_upwards [X.continuous, ae_all_iff.mpr hIc,
    ae_all_iff.mpr (fun q => X.ito_C2_fixedTime f hf (h q))] with w hXw hIw hEq
  let G (r : ℝ) := matrixCoordinateTestGenerator η f (X.X r.toNNReal w)
  have hG : Continuous G :=
    (continuous_matrixCoordinateTestGenerator η f hf).comp (hXw.comp continuous_real_toNNReal)
  have hD : Continuous (fun t : ℝ≥0 => ∫ r in Ioc (0:ℝ) (t:ℝ), G r) := by
    have hc : Continuous (fun t : ℝ≥0 => ∫ r in (0:ℝ)..(t:ℝ), G r) :=
      (intervalIntegral.differentiable_integral_of_continuous hG).continuous.comp continuous_subtype_val
    convert hc using 1
    funext t
    exact (intervalIntegral.integral_of_le t.coe_nonneg).symm
  have hL : Continuous (fun t : ℝ≥0 => f (X.X t w) - f (X.X 0 w)) :=
    (hf.continuous.comp hXw).sub continuous_const
  have hR : Continuous (fun t : ℝ≥0 => (∑ u, I u t w) + ∫ r in Ioc (0:ℝ) (t:ℝ), G r) :=
    (continuous_finsetSum _ fun u _ => hIw u).add hD
  have hLR := Continuous.ext_on hd hL hR (by
    rintro _ ⟨q, rfl⟩
    exact hEq q)
  intro T
  exact congrFun hLR T

end ISDE.Finite
