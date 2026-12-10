import ISDE.Finite.MatrixAffineParameterLaw

/-! The actual time-homogeneous Feller semigroup of the Hermitian affine
solution. Its restart is the future multiplicative factor in (87). -/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.BrownianFutureIndependence
open MatrixBougerol.WholePathMeasurability
open MatrixBougerol.CanonicalItoTimeShift (shiftedBrownian)

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}

namespace MatrixMultiplicativeSolution

/-- The matrix affine transition kernel on the nonnegative Hermitian cone. -/
noncomputable def affineKernel (S : MatrixMultiplicativeSolution D c ν) (t : ℝ≥0) :
    Kernel (PositiveHermitian N) (PositiveHermitian N) :=
  positiveMatrixAffineKernel (P.map (S.affineParameters t))

instance affineKernel_isMarkov (S : MatrixMultiplicativeSolution D c ν) (t : ℝ≥0) :
    IsMarkovKernel (S.affineKernel t) := by
  let : IsProbabilityMeasure (P.map (S.affineParameters t)) :=
    (Measure.isProbabilityMeasure_map_iff (S.measurable_affineParameters t).aemeasurable).mpr inferInstance
  unfold affineKernel
  infer_instance

theorem affineKernel_apply (S : MatrixMultiplicativeSolution D c ν) (t : ℝ≥0)
    (H : PositiveHermitian N) :
    S.affineKernel t H = P.map (fun w => matrixAffineEvaluate (H,S.affineParameters t w)) := by
  let : IsProbabilityMeasure (P.map (S.affineParameters t)) :=
    (Measure.isProbabilityMeasure_map_iff (S.measurable_affineParameters t).aemeasurable).mpr inferInstance
  have hH : Measurable (fun q : PositiveMatrixAffineParameters N => matrixAffineEvaluate (H,q)) :=
    continuous_matrixAffineEvaluate.measurable.comp (measurable_const.prodMk measurable_id)
  rw [affineKernel, positiveMatrixAffineKernel_apply, Measure.map_map hH (S.measurable_affineParameters t)]
  rfl

@[simp] theorem affineKernel_zero (S : MatrixMultiplicativeSolution D c ν) :
    S.affineKernel 0 = Kernel.id := by
  ext H A hA
  rw [affineKernel_apply]
  have he : (fun w => matrixAffineEvaluate (H,S.affineParameters 0 w)) =ᵐ[P] fun _ => H := by
    filter_upwards [S.affineParameters_zero] with w hw
    rw [hw]
    apply Subtype.ext
    apply Subtype.ext
    simp [matrixAffineEvaluate, positiveHermitianAffine_coe, zeroPositiveHermitian]
  rw [Measure.map_congr he]
  simp [Kernel.id_apply]

set_option maxHeartbeats 1200000 in
/-- The affine cocycle and the independence of the full future driver
field give the actual matrix Chapman–Kolmogorov identity. -/
theorem affineKernel_add (S : MatrixMultiplicativeSolution D c ν)
    (mB : ∀ a t, Measurable (D.B a t)) (hB : iIndepFun (fun a w t => D.B a t w) P)
    (hNatural : D.filtration = naturalFiltration mB) (s t : ℝ≥0) :
    S.affineKernel (s+t) = S.affineKernel t ∘ₖ S.affineKernel s := by
  obtain ⟨V, hShift, hLaw⟩ := S.exists_natural_restart hB s
  let Q := shiftedSourceBrownianBasis D s
  let mQ := fun a u => ((Q.adapted a u).mono (Q.filtration.le u)).measurable
  have hF : Indep (MeasurableSpace.comap
      (fun w (p : MatrixDriverIndex N × ℝ≥0) => Q.B p.1 p.2 w) inferInstance) (D.filtration s) P := by
    rw [hNatural]
    exact future_indep_natural (fun a => (D.brownian a).toIsPreBrownianReal) mB hB s
  have hp : Measurable[D.filtration s, inferInstance] (S.affineParameters s) :=
    S.affineParameters_adapted s
  have hf : Measurable[MeasurableSpace.comap
      (fun w (p : MatrixDriverIndex N × ℝ≥0) => Q.B p.1 p.2 w) inferInstance, inferInstance]
      (V.affineParameters t) :=
    (V.affineParameters_adapted t).mono (naturalFiltration_le_wholePath mQ t) le_rfl
  have hi : IndepFun (S.affineParameters s) (V.affineParameters t) P :=
    indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hF.symm hf.comap_le) hp.comap_le
  have hlaw : P.map (V.affineParameters t) = P.map (S.affineParameters t) :=
    (hLaw.comp (measurable_matrixParametersAt t)).map_eq
  exact positiveMatrixAffineKernel_add_of_restart _ _ _ _
    (S.measurable_affineParameters s) (S.measurable_affineParameters t)
    (S.measurable_affineParameters (s+t)) (V.measurable_affineParameters t)
    hlaw hi (affineParameters_restart_comp S V s t hShift)

/-- The actual Markov semigroup obtained from (87) on a natural
independent matrix Brownian source. -/
noncomputable def affineSemigroup (S : MatrixMultiplicativeSolution D c ν)
    (mB : ∀ a t, Measurable (D.B a t)) (hB : iIndepFun (fun a w t => D.B a t w) P)
    (hNatural : D.filtration = naturalFiltration mB) : MarkovSemigroup (PositiveHermitian N) where
  kernel := S.affineKernel
  markov _ := inferInstance
  zero := S.affineKernel_zero
  add := S.affineKernel_add mB hB hNatural

/-- The genuine matrix semigroup preserves (C_0) and has the required
continuity at time zero, including all nonnegative initial matrices. -/
theorem isFeller_affineSemigroup (S : MatrixMultiplicativeSolution D c ν)
    (mB : ∀ a t, Measurable (D.B a t)) (hB : iIndepFun (fun a w t => D.B a t w) P)
    (hNatural : D.filtration = naturalFiltration mB) :
    IsFeller (S.affineSemigroup mB hB hNatural) := by
  let Φ (t : ℝ≥0) (w : Ω) (H : PositiveHermitian N) :=
    matrixAffineEvaluate (H,S.affineParameters t w)
  have hΦm (t : ℝ≥0) (H : PositiveHermitian N) : Measurable (fun w => Φ t w H) :=
    continuous_matrixAffineEvaluate.measurable.comp ((measurable_const).prodMk (S.measurable_affineParameters t))
  apply isFeller_of_proper_matrix_flow _ Φ (fun t H => (hΦm t H).aemeasurable) S.affineKernel_apply
  · intro t
    exact S.ae_affineParameters_unit.mono fun w hw =>
      isProperMap_positiveHermitianAffine (S.affineParameters t w).1 (hw t) (S.affineParameters t w).2
  · intro H
    filter_upwards [S.affineParameters_continuous, S.affineParameters_zero] with w hc h0
    have hT : Continuous (fun t => Φ t w H) :=
      continuous_matrixAffineEvaluate.comp (continuous_const.prodMk hc)
    have he : Φ 0 w H = H := by
      change matrixAffineEvaluate (H,S.affineParameters 0 w) = H
      rw [h0]
      apply Subtype.ext
      apply Subtype.ext
      simp [matrixAffineEvaluate, positiveHermitianAffine_coe, zeroPositiveHermitian]
    simpa only [he] using hT.continuousAt.tendsto (x := 0)

end MatrixMultiplicativeSolution

/-- At the physical parameters, the cone kernel is the law of the actual
solution of (74), starting from the specified nonnegative matrix. -/
theorem matrixSDESolution_map_affineKernel (η : ℝ) (H : PositiveHermitian N)
    (X : MatrixSDESolution D η H.val)
    (S : MatrixMultiplicativeSolution D (-1/2) ((η+(N:ℝ))/4)) (t : ℝ≥0) :
    (S.affineKernel t H).map (Subtype.val : PositiveHermitian N → Hermitian N) =
      P.map (X.matrix t) := by
  have hm : Measurable (fun w => matrixAffineEvaluate (H,S.affineParameters t w)) :=
    continuous_matrixAffineEvaluate.measurable.comp (measurable_const.prodMk (S.measurable_affineParameters t))
  rw [S.affineKernel_apply, Measure.map_map measurable_subtype_coe hm]
  apply Measure.map_congr
  filter_upwards [matrixSDESolution_eq_affineRepresentation X S, S.affineParameters_exact,
    S.inverse_eq_inv] with w hX hS hInv
  apply Subtype.ext
  change ((matrixAffineEvaluate (H,S.affineParameters t w)).val : ComplexMatrix N) = _
  simp only [matrixAffineEvaluate, positiveHermitianAffine_coe, (hS t).1, (hS t).2,
    hX t, matrixAffineRepresentation, (hInv t).2]

private theorem matrixBrownian_measurable (N : ℕ)
    (u : MatrixDriverIndex N) (t : ℝ≥0) :
    Measurable ((faithfulFilteredBrownianBasis (Fintype.card (MatrixDriver N))).B u t) := by
  let B := faithfulFilteredBrownianBasis (Fintype.card (MatrixDriver N))
  exact ((B.adapted u t).mono (B.filtration.le t)).measurable

/-- The canonical natural filtration on the constructed product of real
Brownian paths for the complex matrix in (74). -/
noncomputable def matrixNaturalBrownianBasis (N : ℕ) :
    SourceBrownianBasis (Fintype.card (MatrixDriver N))
      (FaithfulBrownianSpace (Fintype.card (MatrixDriver N)))
      (faithfulBrownianMeasure (Fintype.card (MatrixDriver N))) :=
  let d := Fintype.card (MatrixDriver N)
  let B := faithfulFilteredBrownianBasis d
  naturalFiniteSourceBrownianBasis B.B B.brownian (matrixBrownian_measurable N)
    (faithfulFilteredBrownianBasis_independent_paths d)

/-- The multiplicative process shared by the canonical matrix semigroup and its path laws. -/
noncomputable def matrixCanonicalMultiplicative (η : ℝ) (N : ℕ) :
    MatrixMultiplicativeSolution (matrixNaturalBrownianBasis N) (-1/2) ((η+(N:ℝ))/4) :=
  Classical.choice (exists_matrixMultiplicativeSolution (matrixNaturalBrownianBasis N) _ _)

/-- The paper's Hermitian Markov semigroup from equation (74), on the
closed nonnegative cone and instantiated on the checked Brownian space. -/
noncomputable def matrixMarkovSemigroup (η : ℝ) (N : ℕ) : MarkovSemigroup (PositiveHermitian N) :=
  (matrixCanonicalMultiplicative η N).affineSemigroup (matrixBrownian_measurable N)
    (faithfulFilteredBrownianBasis_independent_paths _) rfl

theorem isFeller_matrixMarkovSemigroup (η : ℝ) (N : ℕ) :
    IsFeller (matrixMarkovSemigroup η N) :=
  (matrixCanonicalMultiplicative η N).isFeller_affineSemigroup (matrixBrownian_measurable N)
    (faithfulFilteredBrownianBasis_independent_paths _) rfl

/-- The actual matrix transition law is weakly continuous in the initial matrix. -/
theorem continuous_matrixMarkovSemigroup_kernel (η : ℝ) (N : ℕ) (t : ℝ≥0) :
    letI := (matrixMarkovSemigroup η N).markov t
    Continuous (fun H => ((matrixMarkovSemigroup η N).kernel t H).toProbabilityMeasure) := by
  letI := (matrixMarkovSemigroup η N).markov t
  let S := matrixCanonicalMultiplicative η N
  let p := faithfulBrownianMeasure (Fintype.card (MatrixDriver N))
  let Φ H w := matrixAffineEvaluate (H,S.affineParameters t w)
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have hΦ (H : PositiveHermitian N) : Measurable (Φ H) :=
    continuous_matrixAffineEvaluate.measurable.comp
      (measurable_const.prodMk (S.measurable_affineParameters t))
  have hInt (H : PositiveHermitian N) :
      (∫ y, f y ∂(matrixMarkovSemigroup η N).kernel t H) = ∫ w, f (Φ H w) ∂p := by
    change (∫ y, f y ∂S.affineKernel t H) = _
    rw [S.affineKernel_apply]
    exact integral_map (hΦ H).aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [Measure.coe_toProbabilityMeasure, hInt]
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
    (fun H => (f.continuous.measurable.comp (hΦ H)).aestronglyMeasurable)
    (fun H => Eventually.of_forall fun w => f.norm_coe_le_norm (Φ H w)) (integrable_const _)
  exact Eventually.of_forall fun w => f.continuous.comp
    (continuous_matrixAffineEvaluate.comp (continuous_id.prodMk continuous_const))

/-- The canonical matrix kernel is the terminal law of any solution on
the common constructed basis. -/
theorem matrixMarkovSemigroup_eq_terminal (η : ℝ) (H : PositiveHermitian N)
    (X : MatrixSDESolution (matrixNaturalBrownianBasis N) η H.val) (t : ℝ≥0) :
    ((matrixMarkovSemigroup η N).kernel t H).map (Subtype.val : PositiveHermitian N → Hermitian N) =
      (faithfulBrownianMeasure (Fintype.card (MatrixDriver N))).map (X.matrix t) :=
  matrixSDESolution_map_affineKernel η H X (matrixCanonicalMultiplicative η N) t

end ISDE.Finite
