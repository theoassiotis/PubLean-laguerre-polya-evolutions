import ISDE.Finite.MatrixMultiplicativeHalf
import ISDE.Finite.MatrixRestartBasis
import MatrixBougerol.MultiplicativeRestart
import MatrixBougerol.MultiplicativeLawTransport

/-! Time-shift and law comparison for the particular multiplicative matrix
coefficient of (86). The scale is carried in the coefficients. -/

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift
open MatrixBougerol.MultiplicativeRestart
open MatrixBougerol.MultiplicativeRestartShift
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeLawTransport (flattenMatrix unflatten unflatten_flattenMatrix
  continuous_flattenMatrix flattenedDrift flattenedDiffusion lipschitzWith_flattenedDrift
  lipschitzWith_flattenedDiffusion flattenedDrift_growth flattenedDiffusion_growth)
open MatrixBougerol.ComplexItoProduct MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.VariationIto
open MatrixBougerol.ContinuousMatrixItoProduct MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.MatrixInitialCoefficientIto
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.ContinuousLocalItoLocality

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The right-multiplicative part of (86) with the literal real noise scale. -/
noncomputable def forwardMatrixNoise (c : ℝ) (u : MatrixDriverIndex N)
    (H : ComplexMatrix N) : ComplexMatrix N :=
  c • (H * matrixDirection (matrixDriver N u))

theorem continuous_forwardMatrixNoise (c : ℝ) (u : MatrixDriverIndex N) :
    Continuous (forwardMatrixNoise c u) :=
  (continuous_id.matrix_mul continuous_const).const_smul c

/-- The original canonical integrals with the right-multiplicative coefficients. -/
structure MatrixForwardSolution (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (c ν : ℝ) where
  M : ℝ≥0 → Ω → ComplexMatrix N
  adapted : StronglyAdapted D.filtration M
  continuous : ∀ᵐ w ∂P, Continuous (fun t => M t w)
  initial : M 0 =ᵐ[P] fun _ => 1
  equation : ∀ (r : Bool) i j T, (fun w =>
      matrixEntryCoordinate M r i j T w - matrixEntryCoordinate M r i j 0 w -
        ∫ v in Ioc (0:ℝ) (T:ℝ), matrixEntryCoordinate (fun t w' => ν • M t w') r i j v.toNNReal w) =ᵐ[P]
      coordinateItoSum D.brownian D.filtration D.adapted D.independent
        (fun u t w => forwardMatrixNoise c u (M t w))
        (fun u t => (continuous_forwardMatrixNoise c u).comp_stronglyMeasurable (adapted t))
        (fun u => continuous.mono fun _ hc => (continuous_forwardMatrixNoise c u).comp hc) r i j T

set_option backward.isDefEq.respectTransparency false in
noncomputable def MatrixMultiplicativeSolution.asForwardSolution
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}
    (S : MatrixMultiplicativeSolution D c ν) : MatrixForwardSolution D c ν where
  M := S.forward
  adapted := S.forward_adapted
  continuous := S.forward_continuous
  initial := S.initial.mono fun _ h => h true
  equation := by
    intro r i j T
    have he := coordinateItoSum_congr D.brownian D.filtration D.adapted D.independent
      (S.noise true) (fun u t w => forwardMatrixNoise c u (S.forward t w))
      (S.noise_adapted true)
      (fun u t => (continuous_forwardMatrixNoise c u).comp_stronglyMeasurable (S.forward_adapted t))
      (S.noise_continuous true)
      (fun u => S.forward_continuous.mono fun _ hc => (continuous_forwardMatrixNoise c u).comp hc)
      (Eventually.of_forall fun w t u => S.noise_forward u t w)
    have h := S.matrixEquation true r i j T
    have hd : S.drift true = fun t w => ν • S.forward t w :=
      funext fun t => funext fun w => S.drift_forward t w
    rw [hd] at h
    exact h.trans (he.mono fun _ hw => hw T r i j)

private noncomputable def forwardFlatNoise (c : ℝ) (z : MatrixDriverIndex N → ℝ)
    (i u : MatrixDriverIndex N) : ℝ :=
  (c / MatrixBougerol.InverseAlgebra.noiseScale) * flattenedDiffusion z i u

private noncomputable def forwardNoiseBound (c : ℝ) : ℝ≥0 :=
  ‖c / MatrixBougerol.InverseAlgebra.noiseScale‖₊ * ‖MatrixBougerol.InverseAlgebra.noiseScale‖₊

private theorem lipschitzWith_forwardFlatNoise (c : ℝ) (i u : MatrixDriverIndex N) :
    LipschitzWith (forwardNoiseBound c) (fun z => forwardFlatNoise c z i u) :=
  (lipschitzWith_smul (c / MatrixBougerol.InverseAlgebra.noiseScale) (β := ℝ)).comp
    (lipschitzWith_flattenedDiffusion i u)

private theorem forwardFlatNoise_growth (c : ℝ) (z : MatrixDriverIndex N → ℝ)
    (i u : MatrixDriverIndex N) :
    ‖forwardFlatNoise c z i u‖ ≤ (forwardNoiseBound c : ℝ) * (1 + ‖z‖) := by
  rw [forwardFlatNoise, norm_mul, forwardNoiseBound, NNReal.coe_mul]
  have h := mul_le_mul_of_nonneg_left (flattenedDiffusion_growth z i u)
    (norm_nonneg (c / MatrixBougerol.InverseAlgebra.noiseScale))
  simpa only [coe_nnnorm, mul_assoc] using h

private theorem forwardFlatNoise_of_matrix (c : ℝ) (A : ComplexMatrix N)
    (i u : MatrixDriverIndex N) :
    forwardFlatNoise c (flattenMatrix A) i u =
      coordinatesOfMatrix (forwardMatrixNoise c u A) (matrixDriver N i) := by
  have hn : MatrixBougerol.InverseAlgebra.noiseScale ≠ 0 := by
    unfold MatrixBougerol.InverseAlgebra.noiseScale
    positivity
  have hm : matrixOfCoordinates
      ((c / MatrixBougerol.InverseAlgebra.noiseScale) •
        diffusionCoordinates (matrixDriver N u) (coordinatesOfMatrix A)) =
      forwardMatrixNoise c u A := by
    change matrixOfCoordinates (driftCoordinates _ _) = _
    rw [matrixOfCoordinates_drift, matrixOfCoordinates_diffusion,
      matrixOfCoordinates_coordinatesOfMatrix, smul_smul, div_mul_cancel₀ _ hn]
    rfl
  have he := congrArg (fun H => coordinatesOfMatrix H (matrixDriver N i)) hm
  change coordinatesOfMatrix (matrixOfCoordinates _) (matrixDriver N i) = _ at he
  rw [coordinatesOfMatrix_matrixOfCoordinates] at he
  simpa only [forwardFlatNoise, flattenedDiffusion, unflatten_flattenMatrix, Pi.smul_apply,
    smul_eq_mul, MatrixBougerol.MultiplicativeLawTransport.coordinateEquiv, matrixDriver] using he

private theorem flattenedDrift_of_matrix (ν : ℝ) (A : ComplexMatrix N) (i : MatrixDriverIndex N) :
    flattenedDrift ν (flattenMatrix A) i = coordinatesOfMatrix (ν • A) (matrixDriver N i) := by
  rw [flattenedDrift, unflatten_flattenMatrix]
  have h (x : MatrixDriver N) :
      driftCoordinates ν (coordinatesOfMatrix A) x = coordinatesOfMatrix (ν • A) x := by
    have hd := congrArg (fun H => coordinatesOfMatrix H x)
      (matrixOfCoordinates_drift ν (coordinatesOfMatrix A))
    simpa only [coordinatesOfMatrix_matrixOfCoordinates, matrixOfCoordinates_coordinatesOfMatrix] using hd
  exact h _

set_option maxHeartbeats 1000000 in
private theorem MatrixForwardSolution.flatEquation
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}
    (S : MatrixForwardSolution D c ν) :
    let X := fun t w => flattenMatrix (S.M t w)
    let hXa := fun t => continuous_flattenMatrix.comp_stronglyMeasurable (S.adapted t)
    let hXc := S.continuous.mono fun _ hc => continuous_flattenMatrix.comp hc
    ∀ i T, (fun w => X T w i) =ᵐ[P] fun w => flattenMatrix (1 : ComplexMatrix N) i +
      (∫ r in Ioc (0:ℝ) (T:ℝ), flattenedDrift ν (X r.toNNReal w) i) +
      ∑ u : MatrixDriverIndex N, continuousLocalIto (D.brownian u) D.filtration (D.adapted u)
        (D.independent u) (fun t w' => forwardFlatNoise c (X t w') i u)
        (fun t => (lipschitzWith_forwardFlatNoise c i u).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (lipschitzWith_forwardFlatNoise c i u).continuous.comp hc) T w := by
  dsimp only
  intro i T
  rcases hindex : matrixDriver N i with ⟨p,q,r⟩
  have he := S.equation r p q T
  have hnoise (u : MatrixDriverIndex N) :
      (fun t w => forwardFlatNoise c (flattenMatrix (S.M t w)) i u) =
        matrixEntryCoordinate (fun t w => forwardMatrixNoise c u (S.M t w)) r p q := by
    funext t w
    rw [forwardFlatNoise_of_matrix, hindex]
    rfl
  have hIto (u : MatrixDriverIndex N) :=
    continuousLocalIto_indistinguishable (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (fun t w => forwardFlatNoise c (flattenMatrix (S.M t w)) i u)
      (matrixEntryCoordinate (fun t w => forwardMatrixNoise c u (S.M t w)) r p q)
      (fun t => (lipschitzWith_forwardFlatNoise c i u).continuous.comp_stronglyMeasurable
        (continuous_flattenMatrix.comp_stronglyMeasurable (S.adapted t)))
      (matrixEntryCoordinate_adapted D.filtration _ (fun t =>
        (continuous_forwardMatrixNoise c u).comp_stronglyMeasurable (S.adapted t)) r p q)
      (S.continuous.mono fun _ hc => (lipschitzWith_forwardFlatNoise c i u).continuous.comp
        (continuous_flattenMatrix.comp hc))
      (matrixEntryCoordinate_continuous _ (S.continuous.mono fun _ hc =>
        (continuous_forwardMatrixNoise c u).comp hc) r p q)
      (Eventually.of_forall fun w t => congrFun (congrFun (hnoise u) t) w)
  filter_upwards [he, S.initial, ae_all_iff.mpr hIto] with w hw h0 hI
  have hd (v : ℝ) : flattenedDrift ν (flattenMatrix (S.M v.toNNReal w)) i =
      matrixEntryCoordinate (fun t w' => ν • S.M t w') r p q v.toNNReal w := by
    rw [flattenedDrift_of_matrix, hindex]
    rfl
  simp_rw [hd]
  have hX (t : ℝ≥0) : flattenMatrix (S.M t w) i = matrixEntryCoordinate S.M r p q t w := by
    change coordinatesOfMatrix (S.M t w) (matrixDriver N i) = _
    rw [hindex]
    rfl
  have hX0 : flattenMatrix (1 : ComplexMatrix N) i = matrixEntryCoordinate S.M r p q 0 w := by
    rw [← hX, show S.M 0 w = 1 from h0]
  rw [hX, hX0]
  simp_rw [fun u => hI u T]
  unfold coordinateItoSum at hw
  linarith only [hw]

private theorem flattenMatrix_injective : Function.Injective (flattenMatrix (n := Fin N)) := by
  intro A B h
  have he := congrArg (fun z => matrixOfCoordinates (unflatten z)) h
  simpa only [unflatten_flattenMatrix, matrixOfCoordinates_coordinatesOfMatrix] using he

/-- Strong uniqueness for the normalized forward blocks, without an
inverse or moment assumption on the compared solutions. -/
theorem MatrixForwardSolution.pathwise_unique
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}
    (S R : MatrixForwardSolution D c ν) :
    ∀ᵐ w ∂P, ∀ t, S.M t w = R.M t w := by
  have h := MatrixBougerol.GeneralLocalSDEUniqueness.globally_lipschitz_pathwise_unique
    (Fintype.card (MatrixDriver N)) (Fintype.card (MatrixDriver N))
    D.B D.brownian D.filtration D.adapted D.independent D.cross D.joint
    (flattenedDrift ν) (forwardFlatNoise c) ‖ν‖₊ (forwardNoiseBound c)
    (lipschitzWith_flattenedDrift ν) (lipschitzWith_forwardFlatNoise c)
    (fun _ => flattenMatrix (1 : ComplexMatrix N))
    (fun t w => flattenMatrix (S.M t w)) (fun t w => flattenMatrix (R.M t w))
    (fun t => continuous_flattenMatrix.comp_stronglyMeasurable (S.adapted t))
    (fun t => continuous_flattenMatrix.comp_stronglyMeasurable (R.adapted t))
    (S.continuous.mono fun _ hc => continuous_flattenMatrix.comp hc)
    (R.continuous.mono fun _ hc => continuous_flattenMatrix.comp hc)
    S.flatEquation R.flatEquation
  exact h.mono fun _ hEq t => flattenMatrix_injective (hEq t)

/-- The law of the whole forward multiplicative path is determined by the
actual jointly independent Brownian drivers and the two coefficients. -/
theorem MatrixForwardSolution.path_identDistrib
    {D E : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}
    (S : MatrixForwardSolution D c ν) (R : MatrixForwardSolution E c ν)
    (hD : iIndepFun (fun a w t => D.B a t w) P) (hE : iIndepFun (fun a w t => E.B a t w) P) :
    IdentDistrib (fun w t => S.M t w) (fun w t => R.M t w) P P := by
  let d := Fintype.card (MatrixDriver N)
  have h := MatrixBougerol.GeneralSDELawTransport.globally_lipschitz_solution_joint_identDistrib
    d d D.B D.brownian D.filtration D.adapted D.independent hD D.cross D.joint
    E.B E.brownian E.filtration E.adapted E.independent hE E.cross E.joint
    (flattenedDrift ν) (forwardFlatNoise c)
    ‖ν‖₊ (forwardNoiseBound c) ‖ν‖₊ (forwardNoiseBound c)
    (lipschitzWith_flattenedDrift ν) (lipschitzWith_forwardFlatNoise c)
    (flattenedDrift_growth ν) (forwardFlatNoise_growth c)
    (flattenMatrix (1 : ComplexMatrix N))
    (fun t w => flattenMatrix (S.M t w)) (fun t w => flattenMatrix (R.M t w))
    (fun t => continuous_flattenMatrix.comp_stronglyMeasurable (S.adapted t))
    (fun t => continuous_flattenMatrix.comp_stronglyMeasurable (R.adapted t))
    (S.continuous.mono fun _ hc => continuous_flattenMatrix.comp hc)
    (R.continuous.mono fun _ hc => continuous_flattenMatrix.comp hc)
    S.flatEquation R.flatEquation
  let F (p : (ℝ≥0 → Fin d → ℝ) × (Fin d × ℝ≥0 → ℝ)) (t : ℝ≥0) :=
    matrixOfCoordinates (unflatten (n := Fin N) (p.1 t))
  have hF : Measurable F :=
    Measurable.of_eval fun t => (MatrixBougerol.JointSourceMatrices.continuous_matrixOfCoordinates.comp
      MatrixBougerol.MultiplicativeLawTransport.lipschitzWith_unflatten.continuous).measurable.comp
        ((measurable_pi_apply t).comp measurable_fst)
  simpa only [F, Function.comp_def, unflatten_flattenMatrix, matrixOfCoordinates_coordinatesOfMatrix]
    using h.comp hF

set_option backward.isDefEq.respectTransparency false in
/-- Canonical integrals of the natural solution agree in the containing
source filtration, provided the same driver increments are independent. -/
noncomputable def MatrixForwardSolution.transferNatural
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P) {c ν : ℝ}
    (mB : ∀ a t, Measurable (D.B a t)) (hB : iIndepFun (fun a w t => D.B a t w) P)
    (S : MatrixForwardSolution (naturalFiniteSourceBrownianBasis D.B D.brownian mB hB) c ν) :
    MatrixForwardSolution D c ν where
  M := S.M
  adapted := stronglyAdapted_transfer mB D.filtration D.adapted S.M S.adapted
  continuous := S.continuous
  initial := S.initial
  equation := by
    intro r i j T
    have he := finite_sum_transfer D.brownian mB D.filtration D.adapted D.independent
      (fun u => matrixEntryCoordinate (fun t w => forwardMatrixNoise c u (S.M t w)) r i j)
      (fun u => matrixEntryCoordinate_adapted _ _ (fun t =>
        (continuous_forwardMatrixNoise c u).comp_stronglyMeasurable (S.adapted t)) r i j)
      (fun u => matrixEntryCoordinate_continuous _ (S.continuous.mono fun _ hc =>
        (continuous_forwardMatrixNoise c u).comp hc) r i j)
    exact (S.equation r i j T).trans (he.mono fun _ hw => hw T)

set_option maxHeartbeats 1200000 in
/-- The literal ratio of the original forward path to its value at the
cut solves the same forward equation in the shifted original filtration. -/
noncomputable def MatrixForwardSolution.restart
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}
    (S : MatrixForwardSolution D c ν) (K : ℝ≥0 → Ω → ComplexMatrix N)
    (hKa : StronglyAdapted D.filtration K) (s : ℝ≥0)
    (hKM : ∀ᵐ w ∂P, K s w * S.M s w = 1) :
    MatrixForwardSolution (shiftedSourceBrownianBasis D s) c ν := by
  let Q := MatrixBougerol.MultiplicativeRestart.restart S.M K s
  have hQa := restart_adapted D.filtration S.M K S.adapted hKa s
  have hQc := restart_continuous S.M K S.continuous s
  refine ⟨Q, hQa, hQc, restart_zero S.M K s hKM, ?_⟩
  let σ := fun u t w => forwardMatrixNoise c u (S.M t w)
  have hσa u : StronglyAdapted D.filtration (σ u) :=
    fun t => (continuous_forwardMatrixNoise c u).comp_stronglyMeasurable (S.adapted t)
  have hσc u : ∀ᵐ w ∂P, Continuous (fun t => σ u t w) :=
    S.continuous.mono fun _ hc => (continuous_forwardMatrixNoise c u).comp hc
  have hbc : ∀ᵐ w ∂P, Continuous (fun t => ν • S.M t w) :=
    S.continuous.mono fun _ hc => hc.const_smul ν
  have hShift := matrix_sde_timeShift D.brownian D.filtration D.adapted D.independent
    σ hσa hσc S.M (fun t w => ν • S.M t w) hbc S.equation s
  let E := shiftedSourceBrownianBasis D s
  have hK0 : StronglyMeasurable[E.filtration 0] (K s) := by
    change StronglyMeasurable[D.filtration (s+0)] (K s)
    rw [add_zero]
    exact hKa s
  let τ := fun u t w => K s w * shiftMatrix (σ u) s t w
  have hτa u : StronglyAdapted E.filtration (τ u) :=
    left_adapted E.filtration (K s) hK0 (shiftMatrix (σ u) s)
      (shiftMatrix_adapted D.filtration (σ u) (hσa u) s)
  have hτc u : ∀ᵐ w ∂P, Continuous (fun t => τ u t w) :=
    left_continuous (K s) (shiftMatrix (σ u) s) (shiftMatrix_continuous (σ u) (hσc u) s)
  have hLeft := matrix_initial_left_sde E.brownian E.filtration E.adapted E.independent
    (fun u => shiftMatrix (σ u) s)
    (fun u => shiftMatrix_adapted D.filtration (σ u) (hσa u) s)
    (fun u => shiftMatrix_continuous (σ u) (hσc u) s)
    (K s) hK0 (shiftMatrix S.M s) (shiftMatrix (fun t w => ν • S.M t w) s)
    (shiftMatrix_continuous _ hbc s) hShift
  let ρ := fun u t w => forwardMatrixNoise c u (Q t w)
  have hρa u : StronglyAdapted E.filtration (ρ u) :=
    fun t => (continuous_forwardMatrixNoise c u).comp_stronglyMeasurable (hQa t)
  have hρc u : ∀ᵐ w ∂P, Continuous (fun t => ρ u t w) :=
    hQc.mono fun _ hc => (continuous_forwardMatrixNoise c u).comp hc
  have hIto := coordinateItoSum_congr E.brownian E.filtration E.adapted E.independent
    τ ρ hτa hρa hτc hρc
    (Eventually.of_forall fun w t u => by
      change K s w * (c • (S.M (s+t) w * matrixDirection (matrixDriver N u))) =
        c • ((K s w * S.M (s+t) w) * matrixDirection (matrixDriver N u))
      rw [Matrix.mul_smul, Matrix.mul_assoc])
  intro r i j T
  filter_upwards [hLeft r i j T, hIto] with w hL hE
  have hd : (fun t w => K s w * shiftMatrix (fun t w' => ν • S.M t w') s t w) =
      (fun t w => ν • Q t w) := by
    funext t w
    simp only [Q, MatrixBougerol.MultiplicativeRestart.restart, shiftMatrix, Matrix.mul_smul]
  rw [hd] at hL
  exact hL.trans (hE T r i j)

/-- A new actual matrix pair in the future-natural filtration is the
future multiplicative factor of the original forward path. -/
theorem MatrixMultiplicativeSolution.exists_natural_restart
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}
    (S : MatrixMultiplicativeSolution D c ν)
    (hD : iIndepFun (fun a w t => D.B a t w) P) (s : ℝ≥0) :
    let E := shiftedSourceBrownianBasis D s
    let mE := fun a t => ((E.adapted a t).mono (E.filtration.le t)).measurable
    let hE := shiftedSource_independent_paths D hD s
    ∃ V : MatrixMultiplicativeSolution (naturalFiniteSourceBrownianBasis E.B E.brownian mE hE) c ν,
      (∀ᵐ w ∂P, ∀ t, S.forward (s+t) w = S.forward s w * V.forward t w) ∧
      IdentDistrib (fun w t => V.forward t w) (fun w t => S.forward t w) P P := by
  dsimp only
  let E := shiftedSourceBrownianBasis D s
  let mE := fun a t => ((E.adapted a t).mono (E.filtration.le t)).measurable
  let hE := shiftedSource_independent_paths D hD s
  let F := naturalFiniteSourceBrownianBasis E.B E.brownian mE hE
  obtain ⟨V⟩ := exists_matrixMultiplicativeSolution F c ν
  have hKM : ∀ᵐ w ∂P, S.inverse s w * S.forward s w = 1 :=
    S.forward_mul_inverse.mono fun _ h => mul_eq_one_comm.mp (h s)
  let Q := S.asForwardSolution.restart S.inverse S.inverse_adapted s hKM
  let X := V.asForwardSolution.transferNatural E mE hE
  have h := Q.pathwise_unique X
  refine ⟨V, ?_, ?_⟩
  · filter_upwards [h, S.forward_mul_inverse] with w hEq hInv
    intro t
    have ht : S.inverse s w * S.forward (s+t) w = V.forward t w := hEq t
    rw [← ht, ← Matrix.mul_assoc, hInv s, one_mul]
  · exact V.asForwardSolution.path_identDistrib S.asForwardSolution hE hD

end ISDE.Finite
