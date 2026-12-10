module

public import MatrixBougerol.MultiplicativeAdjointDynamics

/-! # Source multiplicative matrices in the common W/B filtration

The full independent Brownian family constructs the filtration and the actual
multiplicative matrix, inverse, and inverse-adjoint equations. Tagged `true`
drives W; tagged `false` is reserved for the independent additive noise.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.MultiplicativeAdjointDynamics MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MatrixItoProduct

namespace MatrixBougerol.JointSourceMatrices

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype n] [DecidableEq n] in
lemma continuous_matrixOfCoordinates : Continuous (matrixOfCoordinates (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hr : Continuous (fun z : n × n × Bool → ℝ => (z (i,j,false) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply _)
  have hi : Continuous (fun z : n × n × Bool → ℝ => (z (i,j,true) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply _)
  convert hr.add (hi.mul (continuous_const : Continuous (fun _ : n × n × Bool → ℝ => Complex.I))) using 1
  funext z
  apply Complex.ext <;> simp [matrixOfCoordinates]

omit [Fintype n] [DecidableEq n] in
lemma entry_matrixOfCoordinates (z : n × n × Bool → ℝ) (r : Bool) (i j : n) :
    coordinatesOfMatrix (matrixOfCoordinates z) (i,j,r) = z (i,j,r) :=
  congrFun (coordinatesOfMatrix_matrixOfCoordinates z) (i,j,r)

omit [Fintype n] [DecidableEq n] in
lemma continuous_entry (r : Bool) (i j : n) :
    Continuous (fun A : Matrix n n ℂ => coordinatesOfMatrix A (i,j,r)) := by
  cases r <;> simp only [coordinatesOfMatrix, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

noncomputable def forwardDiffusion (a : n × n × Bool) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  InverseAlgebra.noiseScale • (A * NoiseAlgebra.direction a)

noncomputable def inverseDiffusion (a : n × n × Bool) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (-InverseAlgebra.noiseScale) • (NoiseAlgebra.direction a * A)

noncomputable def adjointInverseDiffusion (a : n × n × Bool) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (-InverseAlgebra.noiseScale) • (A * (NoiseAlgebra.direction a)ᴴ)

lemma continuous_forwardDiffusion (a : n × n × Bool) : Continuous (forwardDiffusion a) := by
  unfold forwardDiffusion
  fun_prop

lemma continuous_inverseDiffusion (a : n × n × Bool) : Continuous (inverseDiffusion a) := by
  unfold inverseDiffusion
  fun_prop

lemma continuous_adjointInverseDiffusion (a : n × n × Bool) : Continuous (adjointInverseDiffusion a) := by
  unfold adjointInverseDiffusion
  fun_prop

/-- Literal finite sum of actual continuous local Itô values; this is a value,
not a proposition packaging an SDE or a supplied solution. -/
noncomputable def matrixIntegralValue
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hWi : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P)
    (σ : (n × n × Bool) → Matrix n n ℂ → Matrix n n ℂ) (hσ : ∀ a, Continuous (σ a))
    (A : ℝ≥0 → Ω → Matrix n n ℂ) (hAa : StronglyAdapted ℱ A)
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)) (r : Bool) (i j : n)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hWi a)
    (matrixEntryCoordinate (fun t ω => σ a (A t ω)) r i j)
    (fun t => ((continuous_entry r i j).comp (hσ a)).comp_stronglyMeasurable (hAa t))
    (hAc.mono fun _ hc => ((continuous_entry r i j).comp (hσ a)).comp hc) T ω

omit [DecidableEq n] in
lemma W_adapted
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}
    (mB : ∀ a t, Measurable (B a t)) (a : n × n × Bool) :
    StronglyAdapted (naturalFiltration mB) (B (true,a)) := stronglyAdapted_coordinate mB _

lemma W_increment_indep_past
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (a : n × n × Bool)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B (true,a) t ω - B (true,a) s ω) inferInstance)
      (naturalFiltration mB s) P :=
  coordinate_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath (true,a) hst

omit [DecidableEq n] in
lemma matrixIntegralValue_coordinates
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hWi : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P)
    (σ : (n × n × Bool) → Matrix n n ℂ → Matrix n n ℂ) (hσ : ∀ a, Continuous (σ a))
    (σc : (n × n × Bool) → (n × n × Bool → ℝ) → (n × n × Bool → ℝ))
    (hσc : ∀ a c, Continuous (fun z => σc a z c))
    (hσeq : ∀ a z, matrixOfCoordinates (σc a z) = σ a (matrixOfCoordinates z))
    (Z : ℝ≥0 → Ω → n × n × Bool → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (r : Bool) (i j : n) :
    matrixIntegralValue W hW ℱ hWa hWi σ hσ (fun t ω => matrixOfCoordinates (Z t ω))
      (fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZa t))
      (hZc.mono fun _ hc => continuous_matrixOfCoordinates.comp hc) r i j =
    fun T ω => ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hWi a)
      (fun t ω => σc a (Z t ω) (i,j,r))
      (fun t => (hσc a (i,j,r)).comp_stronglyMeasurable (hZa t))
      (hZc.mono fun _ hc => (hσc a (i,j,r)).comp hc) T ω := by
  funext T ω
  apply Finset.sum_congr rfl
  intro a _
  have heq : matrixEntryCoordinate (fun t ω => σ a (matrixOfCoordinates (Z t ω))) r i j =
      (fun t ω => σc a (Z t ω) (i,j,r)) := by
    funext t ω
    change coordinatesOfMatrix (σ a (matrixOfCoordinates (Z t ω))) (i,j,r) = _
    rw [← hσeq a (Z t ω)]
    exact entry_matrixOfCoordinates _ r i j
  exact congrFun (congrFun
    (ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq (hW a) ℱ (hWa a) (hWi a)
      _ _ _ _ _ _ heq) T) ω

omit [DecidableEq n] in
lemma matrix_residual_of_coordinates
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hWi : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P)
    (σ : (n × n × Bool) → Matrix n n ℂ → Matrix n n ℂ) (hσ : ∀ a, Continuous (σ a))
    (σc : (n × n × Bool) → (n × n × Bool → ℝ) → (n × n × Bool → ℝ))
    (hσc : ∀ a c, Continuous (fun z => σc a z c))
    (hσeq : ∀ a z, matrixOfCoordinates (σc a z) = σ a (matrixOfCoordinates z))
    (ν : ℝ) (Z : ℝ≥0 → Ω → n × n × Bool → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hZI : ∀ c T, (fun ω => Z T ω c - Z 0 ω c -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), driftCoordinates ν (Z u.toNNReal ω) c) =ᵐ[P]
      fun ω => ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hWi a)
        (fun t ω => σc a (Z t ω) c)
        (fun t => (hσc a c).comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => (hσc a c).comp hc) T ω) :
    ∀ r i j T,
      (fun ω => matrixEntryCoordinate (fun t ω => matrixOfCoordinates (Z t ω)) r i j T ω -
        matrixEntryCoordinate (fun t ω => matrixOfCoordinates (Z t ω)) r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
          (fun t ω => ν • matrixOfCoordinates (Z t ω)) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hWi σ hσ (fun t ω => matrixOfCoordinates (Z t ω))
        (fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => continuous_matrixOfCoordinates.comp hc) r i j T := by
  intro r i j T
  rw [matrixIntegralValue_coordinates W hW ℱ hWa hWi σ hσ σc hσc hσeq Z hZa hZc r i j]
  convert hZI (i,j,r) T using 1
  funext ω
  congr 1
  · cases r <;> rfl
  · apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      change coordinatesOfMatrix (ν • matrixOfCoordinates (Z u.toNNReal ω)) (i,j,r) = _
      rw [← matrixOfCoordinates_drift]
      exact entry_matrixOfCoordinates _ r i j

omit [DecidableEq n] in
lemma matrixIntegralValue_congr_process
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hWi : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P)
    (σ : (n × n × Bool) → Matrix n n ℂ → Matrix n n ℂ) (hσ : ∀ a, Continuous (σ a))
    (A C : ℝ≥0 → Ω → Matrix n n ℂ)
    (hAa : StronglyAdapted ℱ A) (hCa : StronglyAdapted ℱ C)
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hCc : ∀ᵐ ω ∂P, Continuous (fun t => C t ω)) (hAC : A = C) (r : Bool) (i j : n) :
    matrixIntegralValue W hW ℱ hWa hWi σ hσ A hAa hAc r i j =
      matrixIntegralValue W hW ℱ hWa hWi σ hσ C hCa hCc r i j := by
  subst C
  rfl

omit [Fintype n] [DecidableEq n] in
lemma continuous_adjoint : Continuous (fun A : Matrix n n ℂ => Aᴴ) := by fun_prop

/-- Closed source producer in the common filtration of both independent
matrix noises. All state processes, inverse identifications and actual
canonical local-Itô residual equations are conclusions. -/
theorem exists_joint_source_matrices
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (ν : ℝ) :
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMa : StronglyAdapted (naturalFiltration mB) M,
    ∃ hKa : StronglyAdapted (naturalFiltration mB) K,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
      (∀ᵐ ω ∂P, M 0 ω = 1 ∧ K 0 ω = 1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω) ∧ M t ω * K t ω = 1 ∧ K t ω * M t ω = 1 ∧
        K t ω = (M t ω)⁻¹ ∧ (K t ω)ᴴ = ((M t ω)ᴴ)⁻¹) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
          (W_adapted mB) (W_increment_indep_past hB mB hpath)
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate K r i j T ω - matrixEntryCoordinate K r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
          (W_adapted mB) (W_increment_indep_past hB mB hpath)
          inverseDiffusion continuous_inverseDiffusion K hKa hKc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j T ω -
        matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • (K t ω)ᴴ) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
          (W_adapted mB) (W_increment_indep_past hB mB hpath)
          adjointInverseDiffusion continuous_adjointInverseDiffusion (fun t ω => (K t ω)ᴴ)
          (fun t => continuous_adjoint.comp_stronglyMeasurable (hKa t))
          (hKc.mono fun _ hc => continuous_adjoint.comp hc) r i j T) := by
  let W := fun a => B (true,a)
  let ℱ := naturalFiltration mB
  have hW (a) := hB (true,a)
  have hWa : ∀ a, StronglyAdapted ℱ (W a) := W_adapted mB
  have hWi : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P :=
    W_increment_indep_past hB mB hpath
  obtain ⟨Z, hZa, hZc, hZ0, hZI, hinv⟩ :=
    MultiplicativeProcessConstruction.exists_joint_multiplicative_solution W hW ℱ hWa hWi
      (fun i j hij s t _ => distinct_increment_indepFun hpath (true,i) (true,j)
        (fun he => hij (Prod.mk.inj he).2) s t)
      (fun i j _ s t hst => pair_increment_indep_past
        (fun a => (hB a).toIsPreBrownianReal) mB hpath (true,i) (true,j) hst) ν
  let ZM := fun t ω => Z t ω true
  let ZK := fun t ω => Z t ω false
  have hZMa : StronglyAdapted ℱ ZM := fun t => (continuous_apply true).comp_stronglyMeasurable (hZa t)
  have hZKa : StronglyAdapted ℱ ZK := fun t => (continuous_apply false).comp_stronglyMeasurable (hZa t)
  have hZMc : ∀ᵐ ω ∂P, Continuous (fun t => ZM t ω) := hZc.mono fun _ hc => (continuous_apply true).comp hc
  have hZKc : ∀ᵐ ω ∂P, Continuous (fun t => ZK t ω) := hZc.mono fun _ hc => (continuous_apply false).comp hc
  have hMI c T := hZI true c T
  have hKI c T : (fun ω => ZK T ω c - ZK 0 ω c -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), driftCoordinates (-ν) (ZK u.toNNReal ω) c) =ᵐ[P]
      fun ω => ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hWi a)
        (fun t ω => inverseDiffusionCoordinates a (ZK t ω) c)
        (fun t => ((continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates a).continuous).comp_stronglyMeasurable (hZKa t))
        (hZKc.mono fun _ hc => ((continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates a).continuous).comp hc) T ω := by
    simpa only [jointDriftCoordinates, jointDiffusionCoordinates, Bool.false_eq_true, ↓reduceIte] using hZI false c T
  have hAI := inverse_adjoint_dynamics W hW ℱ hWa hWi ν ZK hZKa hZKc hKI
  let M := fun t ω => matrixOfCoordinates (ZM t ω)
  let K := fun t ω => matrixOfCoordinates (ZK t ω)
  have hMa : StronglyAdapted ℱ M := fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZMa t)
  have hKa : StronglyAdapted ℱ K := fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZKa t)
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := hZMc.mono fun _ hc => continuous_matrixOfCoordinates.comp hc
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := hZKc.mono fun _ hc => continuous_matrixOfCoordinates.comp hc
  refine ⟨M, K, hMa, hKa, hMc, hKc, ?_, ?_, ?_, ?_, ?_⟩
  · exact hZ0.mono fun _ h => ⟨h true, h false⟩
  · filter_upwards [hinv] with ω hω t
    have hm := (hω t).1
    have hk := (hω t).2
    change IsUnit (M t ω) at hm
    change K t ω = (M t ω)⁻¹ at hk
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hm
    exact ⟨hm, by rw [hk]; exact Matrix.mul_nonsing_inv _ hd,
      by rw [hk]; exact Matrix.nonsing_inv_mul _ hd, hk,
      NaturalMultiplicativeProcess.inverse_conjTranspose _ _ hk⟩
  · apply matrix_residual_of_coordinates W hW ℱ hWa hWi forwardDiffusion continuous_forwardDiffusion
      diffusionCoordinates (fun a c => (lipschitzWith_diffusionCoordinate a c).continuous)
      matrixOfCoordinates_diffusion ν ZM hZMa hZMc
    intro c T
    simpa only [jointDriftCoordinates, jointDiffusionCoordinates, ↓reduceIte] using hMI c T
  · exact matrix_residual_of_coordinates W hW ℱ hWa hWi inverseDiffusion continuous_inverseDiffusion
      inverseDiffusionCoordinates (fun a c => (continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates a).continuous)
      matrixOfCoordinates_inverseDiffusion (-ν) ZK hZKa hZKc hKI
  · have ha : StronglyAdapted ℱ (fun t ω => adjointCoordinates (ZK t ω)) :=
      fun t => continuous_adjointCoordinates.comp_stronglyMeasurable (hZKa t)
    have hc : ∀ᵐ ω ∂P, Continuous (fun t => adjointCoordinates (ZK t ω)) :=
      hZKc.mono fun _ h => continuous_adjointCoordinates.comp h
    have hr := matrix_residual_of_coordinates W hW ℱ hWa hWi adjointInverseDiffusion continuous_adjointInverseDiffusion
      adjointInverseDiffusionCoordinates (fun a c => (continuous_apply c).comp (continuous_adjointInverseDiffusionCoordinates a))
      matrixOfCoordinates_adjointInverseDiffusion (-ν) (fun t ω => adjointCoordinates (ZK t ω)) ha hc hAI
    intro r i j T
    have hs : (fun t ω => matrixOfCoordinates (adjointCoordinates (ZK t ω))) =
        (fun t ω => (K t ω)ᴴ) := by
      funext t ω
      exact matrixOfCoordinates_adjoint _
    have hv := matrixIntegralValue_congr_process W hW ℱ hWa hWi adjointInverseDiffusion
      continuous_adjointInverseDiffusion _ _
      (fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (ha t))
      (fun t => continuous_adjoint.comp_stronglyMeasurable (hKa t))
      (hc.mono fun _ h => continuous_matrixOfCoordinates.comp h)
      (hKc.mono fun _ h => continuous_adjoint.comp h) hs r i j
    apply EventuallyEq.trans (show _ =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hWi adjointInverseDiffusion continuous_adjointInverseDiffusion
        (fun t ω => matrixOfCoordinates (adjointCoordinates (ZK t ω)))
        (fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (ha t))
        (hc.mono fun _ h => continuous_matrixOfCoordinates.comp h) r i j T from ?_)
      (Eventually.of_forall fun ω => congrFun (congrFun hv T) ω)
    simpa only [matrixOfCoordinates_adjoint] using hr r i j T

end MatrixBougerol.JointSourceMatrices
