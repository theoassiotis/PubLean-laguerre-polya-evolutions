import ISDE.Finite.MatrixAffineParameterLaw
import ISDE.Finite.MatrixMultiplicativeRestart
import MatrixBougerol.MultiplicativeReversalLaw
import MatrixBougerol.OrdinaryTimeReversal

/-! Fixed-horizon multiplicative reversal and the zero-start matrix law
in (88)–(90) of arXiv:2408.00717v2. -/

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix.Norms.L2Operator

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.OrdinaryTimeReversal

variable {N : ℕ} {Ω : Type*}

/-- The fixed-horizon ratio on the paper's reversed time interval. -/
def reversedMultiplicativeRatio (M K : ℝ≥0 → Ω → ComplexMatrix N)
    (T u : ℝ≥0) (ω : Ω) : ComplexMatrix N :=
  K T ω * M (T - u) ω

/-- The literal time substitution in (89), for every continuous forward path.
The coefficient (1/2) and the original horizon are exactly preserved. -/
theorem matrixAffineRepresentation_eq_reversedGram
    (M K : ℝ≥0 → Ω → ComplexMatrix N) (H₀ : Hermitian N)
    (T : ℝ≥0) (ω : Ω) (hM : Continuous (fun t => M t ω)) :
    matrixAffineRepresentation M K H₀ T ω =
      K T ω * (H₀ : ComplexMatrix N) * (K T ω)ᴴ +
        (1 / 2 : ℝ) • ∫ r in Ioc (0 : ℝ) (T : ℝ),
          reversedMultiplicativeRatio M K T r.toNNReal ω *
            (reversedMultiplicativeRatio M K T r.toNNReal ω)ᴴ := by
  let C := K T ω
  let f (r : ℝ) := M r.toNNReal ω * (M r.toNNReal ω)ᴴ
  let L : ComplexMatrix N →L[ℝ] ComplexMatrix N :=
    ((mulRightLinearMap (Fin N) ℝ Cᴴ).comp
      (mulLeftLinearMap (Fin N) ℝ C)).toContinuousLinearMap
  have hi : IntegrableOn f (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hM.mul hM.matrix_conjTranspose).comp continuous_real_toNNReal).intervalIntegrable _ _)
  have hL (A : ComplexMatrix N) : L A = C * A * Cᴴ := rfl
  have hIntegral := (L.integral_comp_comm hi).symm
  simp only [hL] at hIntegral
  unfold matrixAffineRepresentation
  change C * ((H₀ : ComplexMatrix N) + (1 / 2 : ℝ) • ∫ r in Ioc (0 : ℝ) (T : ℝ), f r) * Cᴴ = _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hIntegral]
  congr 2
  let g (u : ℝ≥0) := (C * M u ω) * (C * M u ω)ᴴ
  calc
    _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), g r.toNNReal := by
      apply integral_congr_ae
      filter_upwards with r
      simp only [g, f, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), g (T - r.toNNReal) :=
      (integral_reverse_nnreal g T).symm
    _ = _ := rfl

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- At zero start the affine formula is exactly the reversed Gram integral
in (90) on the common Brownian space. -/
theorem matrixSDESolution_eq_zeroReversedGram
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} (X : MatrixSDESolution D η (0 : Hermitian N))
    (S : MatrixMultiplicativeSolution D (-1 / 2) ((η + (N : ℝ)) / 4)) :
    ∀ᵐ ω ∂P, ∀ T, (X.matrix T ω : ComplexMatrix N) =
      (1 / 2 : ℝ) • ∫ r in Ioc (0 : ℝ) (T : ℝ),
        reversedMultiplicativeRatio S.forward (fun u w => (S.forward u w)⁻¹) T r.toNNReal ω *
          (reversedMultiplicativeRatio S.forward (fun u w => (S.forward u w)⁻¹) T r.toNNReal ω)ᴴ := by
  filter_upwards [matrixSDESolution_eq_affineRepresentation X S, S.forward_continuous] with ω hω hc
  intro T
  rw [hω T, matrixAffineRepresentation_eq_reversedGram _ _ _ _ _ hc]
  simp


private noncomputable def halfClockFiltration (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    Filtration ℝ≥0 ‹MeasurableSpace Ω› where
  seq t := ℱ (t / 2)
  mono' _ _ _ := ℱ.mono (by gcongr)
  le' t := ℱ.le (t / 2)

private noncomputable def halfClockDriver (a : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  a * B (t / 2) ω

omit [IsProbabilityMeasure P] in
private theorem halfClockDriver_isBrownian (a : ℝ) (ha : a ^ 2 = 2)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) : IsBrownianReal (halfClockDriver a B) P := by
  constructor
  · apply HasIndepIncrements.isPreBrownianReal_of_hasLaw
    · intro t
      have h := gaussianReal_const_mul (hB.toIsPreBrownianReal.hasLaw_eval (t / 2)) a
      have hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * (t / (2 : ℝ≥0)) = t := by
        apply NNReal.eq
        change a ^ 2 * ((t : ℝ) / 2) = (t : ℝ)
        rw [ha]
        ring
      change HasLaw (fun ω => a * B (t / 2) ω) (gaussianReal 0 t) P
      simpa only [hvar, mul_zero] using h
    · intro n t ht
      have hm : Monotone (fun i => t i / 2) := fun i j hij => by
        change t i / 2 ≤ t j / 2
        gcongr
        exact ht hij
      convert (hB.toIsPreBrownianReal.hasIndepIncrements n (fun i => t i / 2) hm).comp
        (fun (_ : Fin n) (x : ℝ) => a * x) (fun _ => measurable_const.mul measurable_id) using 1
      funext i ω
      simp [halfClockDriver, mul_sub]
  · exact hB.cont.mono fun _ hc => continuous_const.mul
      (hc.comp (continuous_id.div_const (2 : ℝ≥0)))

omit [IsProbabilityMeasure P] in
private theorem halfClockDriver_increment_indep {d : ℕ} (D : SourceBrownianBasis d Ω P)
    (a : ℝ) (u : Fin d) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω => halfClockDriver a (D.B u) t ω - halfClockDriver a (D.B u) s ω)
      inferInstance) (halfClockFiltration D.filtration s) P := by
  let f ω := D.B u (t / 2) ω - D.B u (s / 2) ω
  have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
  have hh := D.independent u (s / 2) (t / 2) (by gcongr)
  have he : (fun ω => halfClockDriver a (D.B u) t ω - halfClockDriver a (D.B u) s ω) =
      fun ω => a * f ω := by funext ω; simp [halfClockDriver, f, mul_sub]
  rw [he]
  exact indep_of_indep_of_le_left hh ((measurable_const.mul measurable_id).comp hf).comap_le

/-- A half-clock Brownian basis with exact original real variance restored
by a common real multiplier of square two. -/
noncomputable def halfClockSourceBrownianBasis {d : ℕ} (D : SourceBrownianBasis d Ω P)
    (a : ℝ) (ha : a ^ 2 = 2) : SourceBrownianBasis d Ω P where
  B u := halfClockDriver a (D.B u)
  brownian u := halfClockDriver_isBrownian a ha (D.brownian u)
  filtration := halfClockFiltration D.filtration
  adapted u t := (D.adapted u (t / 2)).const_mul a
  independent u := halfClockDriver_increment_indep D a u
  cross := fun u v huv s t hst => by
    have hh := (D.cross u v huv (s / 2) (t / 2) (by gcongr)).comp
      (φ := fun x : ℝ => a * x) (ψ := fun x : ℝ => a * x)
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    simpa only [Function.comp_def, mul_sub, halfClockDriver] using hh
  joint := fun u v huv s t hst => by
    let f (ω : Ω) := (D.B u (t / 2) ω - D.B u (s / 2) ω,
      D.B v (t / 2) ω - D.B v (s / 2) ω)
    have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
    have hh := D.joint u v huv (s / 2) (t / 2) (by gcongr)
    have hg : Measurable (fun x : ℝ × ℝ => (a * x.1, a * x.2)) :=
      (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
    have he : (fun ω => (halfClockDriver a (D.B u) t ω - halfClockDriver a (D.B u) s ω,
        halfClockDriver a (D.B v) t ω - halfClockDriver a (D.B v) s ω)) =
        fun ω => (a * (f ω).1, a * (f ω).2) := by
      funext ω
      simp [halfClockDriver, f, mul_sub]
    rw [he]
    exact indep_of_indep_of_le_left hh (hg.comp hf).comap_le

omit [IsProbabilityMeasure P] in
theorem halfClockSourceBrownianBasis_pathIndependent {d : ℕ} (D : SourceBrownianBasis d Ω P)
    (a : ℝ) (ha : a ^ 2 = 2) (hD : iIndepFun (fun u ω t => D.B u t ω) P) :
    iIndepFun (fun u ω t => (halfClockSourceBrownianBasis D a ha).B u t ω) P :=
  hD.comp (fun _ p t => a * p (t / 2))
    (fun _ => Measurable.of_eval fun t => measurable_const.mul (measurable_pi_apply (t / 2)))


open MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.InitiallyKnownItoReversal

private theorem uniformItoTime_half (T : ℝ≥0) (n i : ℕ) :
    uniformItoTime T n i / 2 = uniformItoTime (T / 2) n i := by
  simp only [uniformItoTime, div_eq_mul_inv]
  ring

private theorem halfClockLocalIto_fixed {d : ℕ} (D : SourceBrownianBasis d Ω P)
    (a : ℝ) (ha : a ^ 2 = 2) (u : Fin d)
    (F : ℝ≥0 → Ω → ℝ) (hFa : StronglyAdapted D.filtration F)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (T : ℝ≥0) :
    let E := halfClockSourceBrownianBasis D a ha
    continuousLocalIto (E.brownian u) E.filtration (E.adapted u) (E.independent u)
      (fun t ω => a⁻¹ * F (t / 2) ω) (fun t => (hFa (t / 2)).const_mul a⁻¹)
      (hFc.mono fun _ hc => continuous_const.mul (hc.comp (continuous_id.div_const (2 : ℝ≥0)))) T =ᵐ[P]
    continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u) F hFa hFc (T / 2) := by
  dsimp only
  let E := halfClockSourceBrownianBasis D a ha
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz] at ha
    norm_num at ha
  have hClock := continuousLocalIto_leftSum_tendstoInMeasure (E.brownian u) E.filtration (E.adapted u)
    (E.independent u) (fun t ω => a⁻¹ * F (t / 2) ω) (fun t => (hFa (t / 2)).const_mul a⁻¹)
    (hFc.mono fun _ hc => continuous_const.mul (hc.comp (continuous_id.div_const (2 : ℝ≥0)))) T
  have hOriginal := continuousLocalIto_leftSum_tendstoInMeasure (D.brownian u) D.filtration
    (D.adapted u) (D.independent u) F hFa hFc (T / 2)
  have hMesh : randomLeftSum (E.B u) (fun t ω => a⁻¹ * F (t / 2) ω) T =
      randomLeftSum (D.B u) F (T / 2) := by
    funext n ω
    simp only [randomLeftSum, simpleItoSum, E, halfClockSourceBrownianBasis, halfClockDriver,
      uniformItoTime_half]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub]
    field_simp [ha0]
  rw [hMesh] at hClock
  exact tendstoInMeasure_ae_unique hClock hOriginal

private theorem halfClockIntegral (F : ℝ≥0 → ℝ) (T : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), (1 / 2 : ℝ) * F (r.toNNReal / 2)) =
      ∫ r in Ioc (0 : ℝ) ((T / 2 : ℝ≥0) : ℝ), F r.toNNReal := by
  have htime (r : ℝ) : (r / 2).toNNReal = r.toNNReal / 2 := by
    by_cases hr : 0 ≤ r
    · apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_div, Real.coe_toNNReal _ hr]
      norm_num
    · have h := le_of_not_ge hr
      rw [Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg h (by norm_num)),
        Real.toNNReal_of_nonpos h, zero_div]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le T.coe_nonneg,
    ← intervalIntegral.integral_of_le (T / 2 : ℝ≥0).coe_nonneg]
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := (T : ℝ)) (fun r : ℝ => F r.toNNReal) (1 / 2 : ℝ)
  simpa only [smul_eq_mul, htime, mul_zero, NNReal.coe_div, NNReal.coe_ofNat,
    one_div_mul_eq_div] using h


open MatrixBougerol.ComplexItoProduct MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.VariationIto
open MatrixBougerol.ContinuousMatrixItoProduct (continuousLocalIto_eq_of_integrand_eq)

omit [MeasurableSpace Ω] in
private theorem matrixEntryCoordinate_real_smul (c : ℝ)
    (M : ℝ≥0 → Ω → ComplexMatrix N) (r : Bool) (i j : Fin N) :
    matrixEntryCoordinate (fun t ω => c • M t ω) r i j =
      fun t ω => c * matrixEntryCoordinate M r i j t ω := by
  funext t ω
  cases r <;>
    simp [matrixEntryCoordinate, complexCoordinate, Matrix.smul_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Exact half-clock transport of the actual forward multiplicative SDE.
The real driver is multiplied by `a`, so the right noise coefficient is
divided by `a`, while the drift is halved. -/
noncomputable def MatrixForwardSolution.halfClock
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}
    (S : MatrixForwardSolution D c ν) (a : ℝ) (ha : a ^ 2 = 2) :
    MatrixForwardSolution (halfClockSourceBrownianBasis D a ha) (c / a) (ν / 2) := by
  let E := halfClockSourceBrownianBasis D a ha
  let X (t : ℝ≥0) (ω : Ω) := S.M (t / 2) ω
  have hXa : StronglyAdapted E.filtration X := fun t => S.adapted (t / 2)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    S.continuous.mono fun _ hc => hc.comp (continuous_id.div_const (2 : ℝ≥0))
  refine ⟨X, hXa, hXc, ?_, ?_⟩
  · simpa only [X, zero_div] using S.initial
  · intro r i j T
    let F (u : MatrixDriverIndex N) := matrixEntryCoordinate
      (fun t ω => forwardMatrixNoise c u (S.M t ω)) r i j
    have hFa (u : MatrixDriverIndex N) : StronglyAdapted D.filtration (F u) :=
      matrixEntryCoordinate_adapted _ _
        (fun t => (continuous_forwardMatrixNoise c u).comp_stronglyMeasurable (S.adapted t)) r i j
    have hFc (u : MatrixDriverIndex N) : ∀ᵐ ω ∂P, Continuous (fun t => F u t ω) :=
      matrixEntryCoordinate_continuous _
        (S.continuous.mono fun _ hc => (continuous_forwardMatrixNoise c u).comp hc) r i j
    let G (u : MatrixDriverIndex N) := matrixEntryCoordinate
      (fun t ω => forwardMatrixNoise (c / a) u (X t ω)) r i j
    have hGa (u : MatrixDriverIndex N) : StronglyAdapted E.filtration (G u) :=
      matrixEntryCoordinate_adapted _ _
        (fun t => (continuous_forwardMatrixNoise (c / a) u).comp_stronglyMeasurable (hXa t)) r i j
    have hGc (u : MatrixDriverIndex N) : ∀ᵐ ω ∂P, Continuous (fun t => G u t ω) :=
      matrixEntryCoordinate_continuous _
        (hXc.mono fun _ hc => (continuous_forwardMatrixNoise (c / a) u).comp hc) r i j
    have hCoeff (u : MatrixDriverIndex N) : G u = fun t ω => a⁻¹ * F u (t / 2) ω := by
      have hMat : (fun t ω => forwardMatrixNoise (c / a) u (X t ω)) =
          fun t ω => a⁻¹ • forwardMatrixNoise c u (S.M (t / 2) ω) := by
        funext t ω
        simp only [forwardMatrixNoise, X, smul_smul, div_eq_mul_inv, mul_comm c]
      change matrixEntryCoordinate (fun t ω => forwardMatrixNoise (c / a) u (X t ω)) r i j = _
      rw [hMat, matrixEntryCoordinate_real_smul]
      rfl
    have hIto (u : MatrixDriverIndex N) :=
      (congrArg (fun I => I T) (continuousLocalIto_eq_of_integrand_eq (E.brownian u)
        E.filtration (E.adapted u) (E.independent u) (G u)
        (fun t ω => a⁻¹ * F u (t / 2) ω) (hGa u)
        (fun t => (hFa u (t / 2)).const_mul a⁻¹) (hGc u)
        ((hFc u).mono fun _ hc => continuous_const.mul (hc.comp (continuous_id.div_const (2 : ℝ≥0))))
        (hCoeff u))).eventuallyEq.trans (halfClockLocalIto_fixed D a ha u (F u) (hFa u) (hFc u) T)
    filter_upwards [S.equation r i j (T / 2), ae_all_iff.mpr hIto] with ω hω hi
    have hD (v : ℝ) : matrixEntryCoordinate (fun t w => (ν / 2) • X t w) r i j v.toNNReal ω =
        (1 / 2 : ℝ) * matrixEntryCoordinate (fun t w => ν • S.M t w) r i j (v.toNNReal / 2) ω := by
      rw [matrixEntryCoordinate_real_smul, matrixEntryCoordinate_real_smul]
      change (ν / 2) * matrixEntryCoordinate S.M r i j (v.toNNReal / 2) ω =
        (1 / 2 : ℝ) * (ν * matrixEntryCoordinate S.M r i j (v.toNNReal / 2) ω)
      ring
    simp only [coordinateItoSum] at hω ⊢
    have hz : matrixEntryCoordinate X r i j 0 ω = matrixEntryCoordinate S.M r i j 0 ω := by
      cases r <;> simp [X, matrixEntryCoordinate, complexCoordinate]
    rw [Finset.sum_congr rfl (fun u _ => hi u), hz]
    simp_rw [hD]
    rw [halfClockIntegral (fun t => matrixEntryCoordinate (fun v w => ν • S.M v w) r i j t ω) T]
    exact hω


open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.JointSourceMatrices (matrixIntegralValue forwardDiffusion continuous_forwardDiffusion)
open MatrixBougerol.WNaturalVariationConstructionMatrices (native_increment_indep)

noncomputable def indexedNativeBasis
    (W : MatrixDriver N → ℝ≥0 → Ω → ℝ) (hW : ∀ u, IsBrownianReal (W u) P)
    (mW : ∀ u t, Measurable (W u t)) (hWpath : iIndepFun (fun u ω t => W u t ω) P) :
    SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P where
  B u := W (matrixDriver N u)
  brownian u := hW (matrixDriver N u)
  filtration := naturalFiltration mW
  adapted u := stronglyAdapted_coordinate mW (matrixDriver N u)
  independent u := native_increment_indep W hW mW hWpath (matrixDriver N u)
  cross u v huv s t _ := distinct_increment_indepFun hWpath (matrixDriver N u) (matrixDriver N v)
    ((matrixDriver N).injective.ne huv) s t
  joint u v _ _ _ hst := pair_increment_indep_past
    (fun a => (hW a).toIsPreBrownianReal) mW hWpath (matrixDriver N u) (matrixDriver N v) hst

set_option backward.isDefEq.respectTransparency false in
noncomputable def forwardSolutionOfNative
    (W : MatrixDriver N → ℝ≥0 → Ω → ℝ) (hW : ∀ u, IsBrownianReal (W u) P)
    (mW : ∀ u t, Measurable (W u t)) (hPath : iIndepFun (fun u ω t => W u t ω) P)
    (ν : ℝ) (M : ℝ≥0 → Ω → ComplexMatrix N)
    (hMa : StronglyAdapted (naturalFiltration mW) M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω -
      ∫ v in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j v.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW (naturalFiltration mW) (stronglyAdapted_coordinate mW)
        (native_increment_indep W hW mW hPath) forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) :
    MatrixForwardSolution (indexedNativeBasis W hW mW hPath) MatrixBougerol.InverseAlgebra.noiseScale ν where
  M := M
  adapted := hMa
  continuous := hMc
  initial := hM0
  equation := by
    intro r i j T
    refine (hMI r i j T).trans (Eventually.of_forall ?_)
    intro ω
    let J (u : MatrixDriver N) := continuousLocalIto (hW u) (naturalFiltration mW)
      (stronglyAdapted_coordinate mW u) (native_increment_indep W hW mW hPath u)
      (matrixEntryCoordinate (fun t w => forwardDiffusion u (M t w)) r i j)
      (matrixEntryCoordinate_adapted _ _ (fun t =>
        (continuous_forwardDiffusion u).comp_stronglyMeasurable (hMa t)) r i j)
      (matrixEntryCoordinate_continuous _ (hMc.mono fun _ hc =>
        (continuous_forwardDiffusion u).comp hc) r i j) T ω
    change (∑ u : MatrixDriver N, J u) = ∑ u : MatrixDriverIndex N, J (matrixDriver N u)
    exact ((matrixDriver N).sum_comp J).symm

theorem forwardPath_identDistrib_of_coefficients
    {D E : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {c c' ν ν' : ℝ} (S : MatrixForwardSolution D c ν) (R : MatrixForwardSolution E c' ν')
    (hc : c = c') (hν : ν = ν')
    (hD : iIndepFun (fun a ω t => D.B a t ω) P) (hE : iIndepFun (fun a ω t => E.B a t ω) P) :
    IdentDistrib (fun ω t => S.M t ω) (fun ω t => R.M t ω) P P := by
  subst c'
  subst ν'
  exact S.path_identDistrib R hD hE


private noncomputable def reversePrefixOfPath (T : ℝ≥0)
    (p : ℝ≥0 → ComplexMatrix N) (u : Iic T) : ComplexMatrix N :=
  (p T)⁻¹ * p (T - u.val)

private theorem measurable_reversePrefixOfPath (T : ℝ≥0) :
    Measurable (reversePrefixOfPath (N := N) T) := by
  apply Measurable.of_eval
  intro u
  exact (measurable_matrixParametersAt (N := N) T).fst.mul (measurable_pi_apply (T - u.val))

private theorem half_tsub (T : ℝ≥0) (u : Iic T) :
    (T - u.val) / 2 = T / 2 - u.val / 2 := by
  have hu : u.val / 2 ≤ T / 2 := by gcongr; exact u.property
  apply NNReal.eq
  rw [NNReal.coe_div, NNReal.coe_sub u.property, NNReal.coe_sub hu,
    NNReal.coe_div, NNReal.coe_div]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The normalized multiplicative ratio has the reverse-drift forward
law on the full fixed prefix. The native reversal uses the auxiliary
half-clock, with exact transport back to the horizon and noise in (86). -/
theorem halfNormalizedMultiplicative_prefix_identDistrib
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} (ν : ℝ)
    (S : MatrixMultiplicativeSolution D (-1 / 2) ν)
    (Q : MatrixMultiplicativeHalfSolution D (-ν))
    (hD : iIndepFun (fun a ω t => D.B a t ω) P) (T : ℝ≥0) :
    IdentDistrib (fun ω (u : Iic T) => (S.forward T ω)⁻¹ * S.forward (T - u.val) ω)
      (fun ω (u : Iic T) => Q.forward u.val ω) P P := by
  let W (u : MatrixDriver N) := D.B ((matrixDriver N).symm u)
  have hW (u : MatrixDriver N) : IsBrownianReal (W u) P := D.brownian ((matrixDriver N).symm u)
  have mW (u : MatrixDriver N) (t : ℝ≥0) : Measurable (W u t) :=
    ((D.adapted ((matrixDriver N).symm u) t).mono (D.filtration.le t)).measurable
  have hWPath : iIndepFun (fun u ω t => W u t ω) P :=
    iIndepFun.precomp (matrixDriver N).symm.injective hD
  obtain ⟨M, K, _Mhat, Mminus, hMa, _hKa, _hMhata, hMminusa, hMc, _hMhatc, hMminusc,
    h0, hinv, hMI, _hMhatI, hMminusI, _heq, _hlaw, hPrefix⟩ :=
      MatrixBougerol.MultiplicativeReversalLaw.exists_multiplicative_reversal W hW mW hWPath (2 * ν) (T / 2)
  let Mp := forwardSolutionOfNative W hW mW hWPath (2 * ν) M hMa hMc (h0.mono fun _ h => h.1) hMI
  let Mm := forwardSolutionOfNative W hW mW hWPath (-(2 * ν)) Mminus hMminusa hMminusc
    (h0.mono fun _ h => h.2.2.2) hMminusI
  have hWidx : iIndepFun (fun u ω t => (indexedNativeBasis W hW mW hWPath).B u t ω) P :=
    iIndepFun.precomp (matrixDriver N).injective hWPath
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnsqrt : (-Real.sqrt 2) ^ 2 = 2 := by rw [neg_sq, hsqrt]
  have hscale : MatrixBougerol.InverseAlgebra.noiseScale / Real.sqrt 2 = 1 / 2 := by
    unfold MatrixBougerol.InverseAlgebra.noiseScale
    rw [div_div, Real.mul_self_sqrt (by norm_num)]
  have hsn : (-1 / 2 : ℝ) = MatrixBougerol.InverseAlgebra.noiseScale / (-Real.sqrt 2) := by
    rw [div_neg, hscale, neg_div]
  have hp : IdentDistrib (fun ω t => S.forward t ω) (fun ω t => M (t / 2) ω) P P :=
    forwardPath_identDistrib_of_coefficients S.asForwardSolution (Mp.halfClock _ hnsqrt)
      hsn (by ring) hD (halfClockSourceBrownianBasis_pathIndependent _ _ _ hWidx)
  have hm : IdentDistrib (fun ω t => Mminus (t / 2) ω) (fun ω t => Q.forward t ω) P P :=
    forwardPath_identDistrib_of_coefficients (Mm.halfClock _ hsqrt) Q.asForwardSolution
      hscale (by ring) (halfClockSourceBrownianBasis_pathIndependent _ _ _ hWidx) hD
  let halfPrefix (u : Iic T) : Iic (T / 2) := ⟨u.val / 2, by
    change u.val / 2 ≤ T / 2
    gcongr
    exact u.property⟩
  have hR := hp.comp (measurable_reversePrefixOfPath T)
  have hP := hPrefix.comp (show Measurable
      (fun p : Iic (T / 2) → ComplexMatrix N => fun u : Iic T => p (halfPrefix u)) from
    Measurable.of_eval fun u => measurable_pi_apply (halfPrefix u))
  have hA : (reversePrefixOfPath T ∘ (fun ω t => M (t / 2) ω)) =ᵐ[P]
      fun ω (u : Iic T) => K (T / 2) ω * M (T / 2 - (halfPrefix u).val) ω := by
    filter_upwards [hinv] with ω hω
    funext u
    change (M (T / 2) ω)⁻¹ * M ((T - u.val) / 2) ω =
      K (T / 2) ω * M (T / 2 - u.val / 2) ω
    rw [half_tsub, (hω (T / 2)).2.2.2]
  have hMconst := hm.comp (show Measurable (fun p : ℝ≥0 → ComplexMatrix N => fun u : Iic T => p u.val) from
    Measurable.of_eval fun u => measurable_pi_apply u.val)
  exact hR.trans ((IdentDistrib.of_ae_eq hR.aemeasurable_snd hA).trans (hP.trans hMconst))


noncomputable def halfGramOfPrefix (T : ℝ≥0) (p : Iic T → ComplexMatrix N) : ComplexMatrix N :=
  ((matrixParametersAt T (fun t => p ⟨min t T, by
    change min t T ≤ T
    exact min_le_right _ _⟩)).2.val : ComplexMatrix N)

theorem measurable_halfGramOfPrefix (T : ℝ≥0) :
    Measurable (halfGramOfPrefix (N := N) T) := by
  have hv : Measurable (fun H : PositiveHermitian N => (H.val : ComplexMatrix N)) :=
    (continuous_subtype_val.comp continuous_subtype_val).measurable
  have he : Measurable (fun p : Iic T → ComplexMatrix N => fun t : ℝ≥0 =>
      p ⟨min t T, by
        change min t T ≤ T
        exact min_le_right _ _⟩) :=
    Measurable.of_eval fun t => measurable_pi_apply _
  exact hv.comp ((measurable_matrixParametersAt T).snd.comp he)

theorem halfGramOfPrefix_eq (T : ℝ≥0) (M : ℝ≥0 → ComplexMatrix N)
    (hM : Continuous M) (hU : ∀ t, IsUnit (M t)) :
    halfGramOfPrefix T (fun u : Iic T => M u.val) =
      (1 / 2 : ℝ) • ∫ r in Ioc (0 : ℝ) (T : ℝ), M r.toNNReal * (M r.toNNReal)ᴴ := by
  let p (t : ℝ≥0) := M (min t T)
  have hp : Continuous p := hM.comp (continuous_id.min continuous_const)
  change ((matrixParametersAt T p).2.val : ComplexMatrix N) = _
  rw [matrixParametersAt_offset_eq_integral p hp (fun t => hU (min t T)) T]
  apply congrArg ((1 / 2 : ℝ) • ·)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change M (min r.toNNReal T) * (M (min r.toNNReal T))ᴴ = _
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

/-- Proposition 3.13, equation (88), at any fixed horizon, for the
actual zero-start solution and a normalized right multiplicative
matrix of drift `-(η + N)/4`. -/
theorem matrixSDESolution_zero_identDistrib_halfGram
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} (X : MatrixSDESolution D η (0 : Hermitian N))
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a ω t => D.B a t ω) P) (T : ℝ≥0) :
    IdentDistrib (fun ω => (X.matrix T ω : ComplexMatrix N))
      (fun ω => (1 / 2 : ℝ) • ∫ r in Ioc (0 : ℝ) (T : ℝ),
        Q.forward r.toNNReal ω * (Q.forward r.toNNReal ω)ᴴ) P P := by
  obtain ⟨S⟩ := exists_matrixMultiplicativeSolution D (-1 / 2) ((η + (N : ℝ)) / 4)
  have hp := halfNormalizedMultiplicative_prefix_identDistrib _ S Q hD T
  have h := hp.comp (measurable_halfGramOfPrefix T)
  have hleft : halfGramOfPrefix T ∘ (fun ω (u : Iic T) =>
      (S.forward T ω)⁻¹ * S.forward (T - u.val) ω) =ᵐ[P]
        fun ω => (X.matrix T ω : ComplexMatrix N) := by
    filter_upwards [matrixSDESolution_eq_zeroReversedGram X S,
      S.forward_continuous, S.inverse_eq_inv] with ω hX hc hu
    let R (t : ℝ≥0) := (S.forward T ω)⁻¹ * S.forward (T - t) ω
    have hRc : Continuous R := continuous_const.matrix_mul
      (hc.comp (continuous_const.sub continuous_id))
    have hRu (t : ℝ≥0) : IsUnit (R t) :=
      (Matrix.isUnit_nonsing_inv_iff.mpr (hu T).1).mul (hu (T - t)).1
    change halfGramOfPrefix T (fun u : Iic T => R u.val) = _
    rw [halfGramOfPrefix_eq T R hRc hRu, hX T]
    rfl
  have hright : halfGramOfPrefix T ∘ (fun ω (u : Iic T) => Q.forward u.val ω) =ᵐ[P]
      (fun ω => (1 / 2 : ℝ) • ∫ r in Ioc (0 : ℝ) (T : ℝ),
        Q.forward r.toNNReal ω * (Q.forward r.toNNReal ω)ᴴ) := by
    filter_upwards [Q.forward_continuous, Q.inverse_eq_inv] with ω hc hu
    exact halfGramOfPrefix_eq T (fun t => Q.forward t ω) hc (fun t => (hu t).1)
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst hleft).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd hright))

/-- Equation (88) on the project's faithful finite product Brownian space. -/
theorem matrixSDESolution_zero_identDistrib_halfGram_faithful
    {η : ℝ}
    (X : MatrixSDESolution (faithfulFilteredBrownianBasis (Fintype.card (MatrixDriver N))) η
      (0 : Hermitian N))
    (Q : MatrixMultiplicativeHalfSolution (faithfulFilteredBrownianBasis (Fintype.card (MatrixDriver N)))
      (-((η + (N : ℝ)) / 4))) (T : ℝ≥0) :
    IdentDistrib (fun ω => (X.matrix T ω : ComplexMatrix N))
      (fun ω => (1 / 2 : ℝ) • ∫ r in Ioc (0 : ℝ) (T : ℝ),
        Q.forward r.toNNReal ω * (Q.forward r.toNNReal ω)ᴴ)
      (faithfulBrownianMeasure (Fintype.card (MatrixDriver N)))
      (faithfulBrownianMeasure (Fintype.card (MatrixDriver N))) := by
  have hm : Measurable (fun ω t => ScalarBrownianConstruction.process t ω) :=
    Measurable.of_eval ScalarBrownianConstruction.measurable_process
  exact matrixSDESolution_zero_identDistrib_halfGram X Q
    (iIndepFun_pi (fun _ : Fin (Fintype.card (MatrixDriver N)) => hm.aemeasurable)) T

end ISDE.Finite
