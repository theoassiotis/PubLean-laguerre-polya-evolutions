import ISDE.Finite.FiniteMatrixEigenvalueSemigroup

/-! The actual deterministic-time Markov property of (74), tested
on any event in the full past of its original Brownian drivers. -/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration (naturalFiltration)
open MatrixBougerol.BrownianFutureIndependence (future_indep_natural)
open MatrixBougerol.WholePathMeasurability (naturalFiltration_le_wholePath)

namespace ISDE.Finite

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}

/-- The affine process is Markov on every event in the full driver's past. -/
theorem matrixAffine_markov_onPastEvent {c ν : ℝ}
    (S : MatrixMultiplicativeSolution D c ν)
    (mB : ∀ a t, Measurable (D.B a t))
    (hB : iIndepFun (fun a w t => D.B a t w) P)
    (hNatural : D.filtration = naturalFiltration mB) (H : PositiveHermitian N)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A)
    (B : Set (PositiveHermitian N)) (hBmeas : MeasurableSet B) :
    let X (u : ℝ≥0) (w : Ω) := matrixAffineEvaluate (H, S.affineParameters u w)
    P (A ∩ (X (s+t)) ⁻¹' B) = ∫⁻ w in A, S.affineKernel t (X s w) B ∂P := by
  classical
  dsimp only
  let E := PositiveHermitian N
  let W := PositiveMatrixAffineParameters N
  let X (u : ℝ≥0) (w : Ω) := matrixAffineEvaluate (H, S.affineParameters u w)
  obtain ⟨V, hShift, hLaw⟩ := S.exists_natural_restart hB s
  let Q := shiftedSourceBrownianBasis D s
  let mQ := fun a u => ((Q.adapted a u).mono (Q.filtration.le u)).measurable
  have hF : Indep (MeasurableSpace.comap
      (fun w (p : MatrixDriverIndex N × ℝ≥0) => Q.B p.1 p.2 w) inferInstance) (D.filtration s) P := by
    rw [hNatural]
    exact future_indep_natural (fun a => (D.brownian a).toIsPreBrownianReal) mB hB s
  let J := V.affineParameters t
  have hmJ : Measurable J := V.measurable_affineParameters t
  have hf : Measurable[MeasurableSpace.comap
      (fun w (p : MatrixDriverIndex N × ℝ≥0) => Q.B p.1 p.2 w) inferInstance, inferInstance] J :=
    (V.affineParameters_adapted t).mono (naturalFiltration_le_wholePath mQ t) le_rfl
  have hX : Measurable[D.filtration s, inferInstance] (X s) :=
    continuous_matrixAffineEvaluate.measurable.comp (measurable_const.prodMk (S.affineParameters_adapted s))
  let χ : Ω → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hχ : Measurable[D.filtration s, inferInstance] χ := measurable_const.indicator hA
  let Z (w : Ω) := (X s w, χ w)
  have hZ : Measurable[D.filtration s, inferInstance] Z := hX.prodMk hχ
  have hmZ : Measurable Z := hZ.mono (D.filtration.le s) le_rfl
  have hi : IndepFun Z J P :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hF.symm hf.comap_le) hZ.comap_le
  have hJoint : P.map (fun w => (Z w,J w)) = (P.map Z).prod (P.map J) :=
    hi.map_prod_eq_prod_map_map hmZ.aemeasurable hmJ.aemeasurable
  have hJlaw : P.map J = P.map (S.affineParameters t) :=
    (hLaw.comp (measurable_matrixParametersAt t)).map_eq
  let C : Set ((E × ℝ≥0∞) × W) :=
    {p | p.1.2 = 1} ∩ (fun p => matrixAffineEvaluate (p.1.1,p.2)) ⁻¹' B
  have hC : MeasurableSet C :=
    ((measurable_snd.comp measurable_fst) (measurableSet_singleton 1)).inter
      ((continuous_matrixAffineEvaluate.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hBmeas)
  have hA' : MeasurableSet A := D.filtration.le s A hA
  have hEvent : (fun w => (Z w,J w)) ⁻¹' C =
      A ∩ (fun w => matrixAffineEvaluate (X s w,J w)) ⁻¹' B := by
    ext w
    change (χ w = 1 ∧ matrixAffineEvaluate (X s w,J w) ∈ B) ↔
      (w ∈ A ∧ matrixAffineEvaluate (X s w,J w) ∈ B)
    by_cases hw : w ∈ A <;> simp [χ, hw]
  have hComp : X (s+t) =ᵐ[P] fun w => matrixAffineEvaluate (X s w,J w) :=
    (MatrixMultiplicativeSolution.affineParameters_restart_comp S V s t hShift).mono
      fun w hw => hw H
  have hEqEvents : A ∩ (X (s+t)) ⁻¹' B =ᵐ[P]
      A ∩ (fun w => matrixAffineEvaluate (X s w,J w)) ⁻¹' B :=
    hComp.mono fun w hw => by simp [hw]
  let μ := P.map (S.affineParameters t)
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (S.measurable_affineParameters t).aemeasurable).mpr inferInstance
  let F (z : E × ℝ≥0∞) := if z.2 = 1 then S.affineKernel t z.1 B else 0
  have hFmeas : Measurable F := ((S.affineKernel t).measurable_coe hBmeas |>.comp measurable_fst).ite
    (measurable_snd (measurableSet_singleton 1)) measurable_const
  have hSect (z : E × ℝ≥0∞) : μ ((fun q => (z,q)) ⁻¹' C) = F z := by
    by_cases hz : z.2 = 1
    · have hc : (fun q => (z,q)) ⁻¹' C = (fun q => matrixAffineEvaluate (z.1,q)) ⁻¹' B := by
        ext q
        simp [C, hz]
      have hEval : Measurable (fun q : W => matrixAffineEvaluate (z.1,q)) :=
        continuous_matrixAffineEvaluate.measurable.comp (measurable_const.prodMk measurable_id)
      rw [hc]
      simp only [F, hz, ite_true, MatrixMultiplicativeSolution.affineKernel]
      rw [positiveMatrixAffineKernel_apply, Measure.map_apply hEval hBmeas]
    · have hc : (fun q => (z,q)) ⁻¹' C = ∅ := by
        ext q
        simp [C, hz]
      rw [hc]
      simp [F,hz]
  calc
    P (A ∩ (X (s+t)) ⁻¹' B) = P ((fun w => (Z w,J w)) ⁻¹' C) := by
      rw [hEvent]
      exact measure_congr hEqEvents
    _ = ((P.map Z).prod μ) C := by
      rw [← Measure.map_apply (hmZ.prodMk hmJ) hC, hJoint, hJlaw]
    _ = ∫⁻ z, F z ∂P.map Z := by
      rw [Measure.prod_apply hC]
      exact lintegral_congr hSect
    _ = ∫⁻ w, F (Z w) ∂P := lintegral_map hFmeas hmZ
    _ = ∫⁻ w in A, S.affineKernel t (X s w) B ∂P := by
      rw [← lintegral_indicator hA']
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ A <;> simp [F,Z,χ,hw]

/-- Deterministic-time Markov law for every actual (74) solution on the canonical source. -/
theorem MatrixSDESolution.markov_onPastEvent (η : ℝ) (H : PositiveHermitian N)
    (X : MatrixSDESolution (matrixNaturalBrownianBasis N) η H.val)
    (s t : ℝ≥0) (A : Set (FaithfulBrownianSpace (Fintype.card (MatrixDriver N))))
    (hA : MeasurableSet[(matrixNaturalBrownianBasis N).filtration s] A)
    (B : Set (Hermitian N)) (hB : MeasurableSet B) :
    let μ := faithfulBrownianMeasure (Fintype.card (MatrixDriver N))
    μ (A ∩ X.matrix (s+t) ⁻¹' B) =
      ∫⁻ w in A, (matrixMarkovSemigroup η N).kernel t
        (matrixToPositiveHermitian ((X.matrix s w : Hermitian N) : ComplexMatrix N))
        ((Subtype.val : PositiveHermitian N → Hermitian N) ⁻¹' B) ∂μ := by
  dsimp only
  let D := matrixNaturalBrownianBasis N
  let μ := faithfulBrownianMeasure (Fintype.card (MatrixDriver N))
  have hm (a : MatrixDriverIndex N) (t : ℝ≥0) : Measurable (D.B a t) :=
    ((D.adapted a t).mono (D.filtration.le t)).measurable
  have hi : iIndepFun (fun a w t => D.B a t w) μ :=
    faithfulFilteredBrownianBasis_independent_paths _
  obtain ⟨S⟩ := exists_matrixMultiplicativeSolution D (-1/2) ((η+(N:ℝ))/4)
  let Y (u : ℝ≥0) (w : FaithfulBrownianSpace (Fintype.card (MatrixDriver N))) :=
    matrixAffineEvaluate (H, S.affineParameters u w)
  let C := (Subtype.val : PositiveHermitian N → Hermitian N) ⁻¹' B
  have hmC : MeasurableSet C := measurable_subtype_coe hB
  have hEq : ∀ᵐ w ∂μ, ∀ u, (Y u w).val = X.matrix u w := by
    filter_upwards [matrixSDESolution_eq_affineRepresentation X S, S.affineParameters_exact,
      S.inverse_eq_inv] with w hX hS hInv
    intro u
    apply Subtype.ext
    change ((matrixAffineEvaluate (H,S.affineParameters u w)).val : ComplexMatrix N) = _
    simp only [matrixAffineEvaluate, positiveHermitianAffine_coe, (hS u).1, (hS u).2,
      hX u, matrixAffineRepresentation, (hInv u).2]
  have hs : ∀ᵐ w ∂μ,
      Y s w = matrixToPositiveHermitian (X.matrix s w : ComplexMatrix N) := by
    filter_upwards [hEq, X.ae_posSemidef H.property] with w hEq hp
    apply Subtype.ext
    apply Subtype.ext
    change ((Y s w).val : ComplexMatrix N) =
      ((matrixToPositiveHermitian (X.matrix s w : ComplexMatrix N)).val : ComplexMatrix N)
    rw [matrixToPositiveHermitian_coe (hp s), hEq s]
  have hEvent : (A ∩ X.matrix (s+t) ⁻¹' B) =ᵐ[μ] (A ∩ Y (s+t) ⁻¹' C) :=
    hEq.mono fun w hw => by simp [C, hw (s+t)]
  have hKernel (K : PositiveHermitian N) :
      S.affineKernel t K = (matrixMarkovSemigroup η N).kernel t K := by
    obtain ⟨X'⟩ := exists_matrixSDESolution D η K.val
    apply (MeasurableEmbedding.subtype_coe
      (isClosed_positiveHermitian (N := N)).measurableSet).map_injective
    exact (matrixSDESolution_map_affineKernel η K X' S t).trans
      (matrixMarkovSemigroup_eq_terminal η K X' t).symm
  rw [measure_congr hEvent, matrixAffine_markov_onPastEvent S hm hi rfl H s t A hA C hmC]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hs] with w hw
  change S.affineKernel t (Y s w) C =
    (matrixMarkovSemigroup η N).kernel t (matrixToPositiveHermitian (X.matrix s w : ComplexMatrix N)) C
  rw [hKernel, hw]

/-- Deterministic-time Markov law for the observable ordered spectrum, even at tied starts. -/
theorem MatrixSDESolution.spectral_markov_onPastEvent (η : ℝ) (H : PositiveHermitian N)
    (X : MatrixSDESolution (matrixNaturalBrownianBasis N) η H.val)
    (s t : ℝ≥0) (A : Set (FaithfulBrownianSpace (Fintype.card (MatrixDriver N))))
    (hA : MeasurableSet[(matrixNaturalBrownianBasis N).filtration s] A)
    (B : Set (Fin N → ℝ)) (hB : MeasurableSet B) :
    let μ := faithfulBrownianMeasure (Fintype.card (MatrixDriver N))
    μ (A ∩ (fun w => orderedHermitianEigenvalues (X.matrix (s+t) w)) ⁻¹' B) =
      ∫⁻ w in A, (finiteMatrixEigenvalueSemigroup η N).kernel t
        (positiveHermitianEigenvalues
          (matrixToPositiveHermitian ((X.matrix s w : Hermitian N) : ComplexMatrix N)))
        ((Subtype.val : WFin N → Fin N → ℝ) ⁻¹' B) ∂μ := by
  dsimp only
  let e : Hermitian N → (Fin N → ℝ) := orderedHermitianEigenvalues
  let Q := matrixMarkovSemigroup η N
  let J := finiteMatrixEigenvalueSemigroup η N
  let C := e ⁻¹' B
  have hC : MeasurableSet C := continuous_orderedHermitianEigenvalues.measurable hB
  have hm := X.markov_onPastEvent η H s t A hA C hC
  change faithfulBrownianMeasure (Fintype.card (MatrixDriver N)) (A ∩ X.matrix (s+t) ⁻¹' C) = _
  rw [hm]
  apply lintegral_congr
  intro w
  let K := matrixToPositiveHermitian ((X.matrix s w : Hermitian N) : ComplexMatrix N)
  let D := (Subtype.val : WFin N → Fin N → ℝ) ⁻¹' B
  have hD : MeasurableSet D := measurable_subtype_coe hB
  change Q.kernel t K ((Subtype.val : PositiveHermitian N → Hermitian N) ⁻¹' C) =
    J.kernel t (positiveHermitianEigenvalues K) D
  have hJ : J.kernel t (positiveHermitianEigenvalues K) =
      (Q.kernel t K).map positiveHermitianEigenvalues :=
    spectralMatrixKernel_apply_of_equivariant _ (matrixMarkovSemigroup_unitary η t) K
  rw [hJ, Measure.map_apply continuous_positiveHermitianEigenvalues.measurable hD]
  rfl

end ISDE.Finite
