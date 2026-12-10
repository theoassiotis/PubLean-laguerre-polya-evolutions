import ISDE.Finite.HuaPickrellMatrixSpectralIto
import ISDE.Intertwiners.HuaPickrellFinite
import ISDE.Intertwiners.PhysicalPathLimit
import ISDE.Probability.FiniteBrownianRotation
import HuaPickrell.PathComparison

/-! The actual spectral law of equation (6) in the matrix Bougerol paper
is the finite diffusion of (140) on the original clock. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.HuaPickrellInfinitesimalInvariance
open OrbitalBeta.Draft
open HuaPickrell.SpectralLink (rowHomeomorph)

variable {N : ℕ}

private theorem sigma_pos (z : ℝ) : 0 < HuaPickrell.sigma z := by
  unfold HuaPickrell.sigma HuaPickrell.a
  positivity

private theorem sigma_sq (z : ℝ) : HuaPickrell.sigma z ^ 2 = 2 * HuaPickrell.a z := by
  rw [HuaPickrell.sigma, Real.sq_sqrt]
  unfold HuaPickrell.a
  positivity

private theorem continuous_sigma : Continuous HuaPickrell.sigma := by
  unfold HuaPickrell.sigma HuaPickrell.a
  fun_prop

private theorem continuous_particleDrift_of_strict {E : Type*} [TopologicalSpace E]
    (s : ℂ) (X : E → HuaPickrell.Chamber N) (hX : Continuous X) (hS : ∀ t, HuaPickrell.Strict (X t))
    (i : Fin N) : Continuous (fun t => HuaPickrell.particleDrift s N i (X t)) := by
  have h (j : Fin N) : Continuous (fun t => (X t).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp hX)
  have ha : Continuous HuaPickrell.a := by unfold HuaPickrell.a; fun_prop
  have hb : Continuous (HuaPickrell.drift s N) := by unfold HuaPickrell.drift; fun_prop
  unfold HuaPickrell.particleDrift
  refine (hb.comp (h i)).add (continuous_finsetSum _ fun j hj => ?_)
  exact (continuous_const.mul (ha.comp (h i))).div ((h i).sub (h j))
    (fun t => sub_ne_zero.mpr ((hS t).injective.ne (ne_of_mem_erase hj).symm))

section Rotation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : MatrixDriver N → Time → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
  (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω)) (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a p q, p ≤ q → Indep
    (MeasurableSpace.comap (fun w => B a q w - B a p w) inferInstance) (ℱ p) P)
  (hcross : ∀ a c, a ≠ c → ∀ p q, p ≤ q → IndepFun
    (fun w => B a q w - B a p w) (fun w => B c q w - B c p w) P)
  (hjoint : ∀ a c, a ≠ c → ∀ p q, p ≤ q → Indep (MeasurableSpace.comap
    (fun w => (B a q w - B a p w, B c q w - B c p w)) inferInstance) (ℱ p) P)
  (U : Time → Ω → Hermitian N)
  (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w))
  (hSimple : ∀ᵐ w ∂P, ∀ t, StrictAnti (orderedHermitianEigenvalues (U t w)))

include hcross hjoint in
/-- The increasing matrix spectrum solves the actual particle SDE on an
independent Brownian basis carried by the original filtration. -/
theorem exists_huaPickrellSpectralBrownianBasis (s : ℂ) (H : Hermitian N)
    (hStart : U 0 =ᵐ[P] fun _ => H)
    (hIto : ∀ᵐ w ∂P, ∀ T : Time, ∀ i : Fin N,
      (huaPickrellMatrixChamber (U T w)).val i - (huaPickrellMatrixChamber (U 0 w)).val i =
        (∑ a, huaPickrellMatrixSpectralIto hB ℱ hBa hind U hUa hUc hSimple i a T w) +
          ∫ r in Ioc (0 : ℝ) (T : ℝ),
            HuaPickrell.particleDrift s N i (huaPickrellMatrixChamber (U r.toNNReal w))) :
    ∃ D : HuaPickrell.BrownianBasis N Ω P, D.filtration = ℱ ∧
      HuaPickrell.IsHPSolution s D (huaPickrellMatrixChamber H)
        (fun t w => huaPickrellMatrixChamber (U t w)) := by
  let X (t : Time) (w : Ω) := huaPickrellMatrixChamber (U t w)
  have hXa : StronglyAdapted ℱ X := fun t =>
    continuous_huaPickrellMatrixChamber.comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w) :=
    hUc.mono fun _ h => continuous_huaPickrellMatrixChamber.comp h
  have hS : ∀ᵐ w ∂P, ∀ t, HuaPickrell.Strict (X t w) :=
    hSimple.mono fun w h t => huaPickrellMatrixChamber_strict (U t w) (h t)
  let F (i : Fin N) (t : Time) (w : Ω) := HuaPickrell.sigma ((X t w).val i)
  have hFi (i : Fin N) : Continuous (fun x : HuaPickrell.Chamber N => HuaPickrell.sigma (x.val i)) :=
    continuous_sigma.comp ((continuous_apply i).comp continuous_subtype_val)
  have hFa (i : Fin N) : StronglyAdapted ℱ (F i) := fun t => (hFi i).comp_stronglyMeasurable (hXa t)
  have hFc (i : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => F i t w) := hXc.mono fun _ h => (hFi i).comp h
  let C (i : Fin N) (a : MatrixDriver N) (t : Time) (w : Ω) :=
    huaPickrellMatrixEigenvalueNoise i a (U t w) / F i t w
  have hCa (i : Fin N) (a : MatrixDriver N) : StronglyAdapted ℱ (C i a) := fun t =>
    ((huaPickrellEigenvalueNoise_adapted hUa i a t).measurable.div (hFa i t).measurable).stronglyMeasurable
  have hCc (i : Fin N) (a : MatrixDriver N) : ∀ᵐ w ∂P, Continuous (fun t => C i a t w) := by
    filter_upwards [huaPickrellEigenvalueNoise_continuous hUc hSimple i a, hFc i] with w hn hd
    exact hn.div hd (fun t => (sigma_pos ((X t w).val i)).ne')
  have hGram : ∀ᵐ w ∂P, ∀ t i j, (∑ a, C i a t w * C j a t w) = if i = j then 1 else 0 := by
    filter_upwards [hSimple] with w hs t i j
    dsimp only [C, F]
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    rw [huaPickrellMatrixEigenvalueNoise_covariance _ (hs t)]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, X]
      rw [← pow_two, sigma_sq]
      exact div_self (by unfold HuaPickrell.a; positivity)
    · simp [hij]
  let D := finiteBrownianRotationBasis B hB ℱ hBa hind C hCa hCc hcross hjoint hGram
  have hFI (i : Fin N) := finiteBrownianRotationBasis_integral_substitution B hB ℱ hBa hind C hCa hCc
    hcross hjoint hGram i (F i) (hFa i) (hFc i)
  have hEq (i : Fin N) (a : MatrixDriver N) := continuousLocalIto_prefix_locality
    (hB a) ℱ (hBa a) (hind a) (fun t w => F i t w * C i a t w)
    (fun t w => huaPickrellMatrixEigenvalueNoise i a (U t w))
    (fun t => (hFa i t).mul (hCa i a t))
    (huaPickrellEigenvalueNoise_adapted hUa i a)
    (((hFc i).and (hCc i a)).mono fun _ h => h.1.mul h.2)
    (huaPickrellEigenvalueNoise_continuous hUc hSimple i a)
  have hLocal : ∀ᵐ w ∂P, ∀ T i,
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
        (D.coordinateIncrementIndependent i) (F i) (hFa i) (hFc i) T w =
        ∑ a, huaPickrellMatrixSpectralIto hB ℱ hBa hind U hUa hUc hSimple i a T w := by
    filter_upwards [ae_all_iff.mpr hFI, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hEq i))]
      with w hF hE T i
    rw [hF i T]
    apply Finset.sum_congr rfl
    intro a _
    exact hE i a T (fun t _ => by
      dsimp only [C]
      exact mul_div_cancel₀ _ (sigma_pos ((X t w).val i)).ne') T le_rfl
  refine ⟨D, rfl, ?_⟩
  change HuaPickrell.IsHPSolution s D (huaPickrellMatrixChamber H) X
  refine ⟨⟨hStart.mono (fun w h => congrArg huaPickrellMatrixChamber h),
    hXa, hXc, hFa, hFc, ?_, ?_⟩, ?_⟩
  · filter_upwards [hXc, hS] with w hc hsw T i
    exact (continuous_particleDrift_of_strict s _ (hc.comp continuous_real_toNNReal)
      (fun t => hsw t.toNNReal) i).intervalIntegrable _ _
  · filter_upwards [hStart, hLocal, hIto] with w h0 hn he T i
    have h := he T i
    rw [h0, ← hn T i] at h
    linarith only [h]
  · filter_upwards [hS] with w hs
    exact Eventually.of_forall fun t => hs t.toNNReal

end Rotation

section Natural

open MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6TransitionKernel
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MatrixItoProduct

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : ℕ}
variable (B : MatrixDriver (n + 1) → Time → Ω → ℝ)
  (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
  (hpath : iIndepFun (fun a w t => B a t w) P) (s : ℂ)

/-- From a simple start the actual matrix spectrum has the finite Hua–Pickrell
transition law on the same clock, by the strong solution on the rotated basis. -/
theorem huaPickrellMatrixSpectralLaw_of_simple
    (H : Hermitian (n + 1)) (X : Time → Ω → (ComplexMatrix (n + 1)))
    (hXa : StronglyAdapted (naturalFiltration mB) X) (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hXH : ∀ t w, (X t w).IsHermitian) (hX0 : X 0 =ᵐ[P] fun _ => (H : (ComplexMatrix (n + 1))))
    (hXI : ∀ r i j T, (fun w => matrixEntryCoordinate X r i j T w -
        matrixEntryCoordinate X r i j 0 w - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t w => MatrixBougerol.SDECoefficients.drift s (X t w))
          r i j u.toNNReal w) =ᵐ[P]
      equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB) (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv) X hXa hXc r i j T)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (T : Time) :
    P.map (fun w => huaPickrellMatrixRow (hermitianProjectionState (X T w))) =
      (huaPickrellFiniteSemigroup s n).kernel T (huaPickrellMatrixRow H) := by
  let U (t : Time) (w : Ω) : Hermitian (n + 1) := ⟨X t w, (hXH t w).isSelfAdjoint⟩
  have hUa : StronglyAdapted (naturalFiltration mB) U := fun t => ((hXa t).measurable.subtype_mk).stronglyMeasurable
  have hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w) :=
    hXc.mono fun w hc => hc.subtype_mk (fun t => (hXH t w).isSelfAdjoint)
  have hUs : ∀ᵐ w ∂P, ∀ t, StrictAnti (orderedHermitianEigenvalues (U t w)) :=
    huaPickrellMatrix_ae_simple B hB mB hpath s H X hXa hXc hXH hX0 hXI hH
  have hU0 : U 0 =ᵐ[P] fun _ => H := hX0.mono fun _ h => Subtype.ext h
  have hIto := huaPickrellMatrixEigenvalue_original_drivers hB (naturalFiltration mB) (stronglyAdapted_coordinate mB) (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv) U hUa hUc hUs s
    (fun f hf => huaPickrellMatrix_ito_C2_natural B hB mB hpath s H X hXa hXc hXH hX0 hXI f hf)
  obtain ⟨D, _, hSol⟩ := exists_huaPickrellSpectralBrownianBasis hB (naturalFiltration mB) (stronglyAdapted_coordinate mB) (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv)
    (fun a c hac u v _ => distinct_increment_indepFun hpath a c hac u v)
    (fun a c _ u v huv => pair_increment_indep_past (s := u) (t := v)
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a c huv)
    U hUa hUc hUs s H hU0 hIto
  obtain ⟨Y, hY, hLaw⟩ := HuaPickrell.realizes_hpMarkovSemigroup s (n + 1) (Nat.succ_pos n)
    Ω P D (huaPickrellMatrixChamber H)
  have hEq := HuaPickrell.isHPSolution_pathwise_unique D hSol hY.1
  let e := rowHomeomorph (n + 1)
  have hproj (w : Ω) : hermitianProjectionState (X T w) = U T w := by
    apply Subtype.ext
    exact MatrixBougerol.Equation6CoordinateLipschitz.hermitianProjection_eq _ (hXH T w)
  rw [huaPickrellFiniteKernel_apply]
  change P.map (fun w => huaPickrellMatrixRow (hermitianProjectionState (X T w))) =
    ((HuaPickrell.hpMarkovSemigroup s (n + 1) (Nat.succ_pos n)).kernel T
      (huaPickrellMatrixChamber H)).map e.symm
  rw [← HuaPickrell.measure_map_eq_kernel_of_initial hLaw hY.1.1.initial T,
    Measure.map_map e.symm.continuous.measurable
      (((hY.1.1.adapted T).mono (D.filtration.le T)).measurable)]
  apply Measure.map_congr
  filter_upwards [hEq] with w hw
  change huaPickrellMatrixRow (hermitianProjectionState (X T w)) = e.symm (Y T w)
  rw [hproj, ← hw T]
  exact (e.symm_apply_apply (huaPickrellMatrixRow (U T w))).symm

variable (X : (Hermitian (n + 1)) → Time → Ω → (ComplexMatrix (n + 1)))
  (hXa : ∀ H, StronglyAdapted (naturalFiltration mB) (X H)) (hXc : ∀ H, ∀ᵐ w ∂P, Continuous (fun t => X H t w))
  (hXH : ∀ H t w, (X H t w).IsHermitian) (hX0 : ∀ H, X H 0 =ᵐ[P] fun _ => (H : (ComplexMatrix (n + 1))))
  (hXI : ∀ H r i j T, (fun w => matrixEntryCoordinate (X H) r i j T w -
      matrixEntryCoordinate (X H) r i j 0 w - ∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t w => MatrixBougerol.SDECoefficients.drift s (X H t w))
        r i j u.toNNReal w) =ᵐ[P]
    equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB) (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv) (X H) (hXa H) (hXc H) r i j T)
  (κ : Time → Kernel (Hermitian (n + 1)) (Hermitian (n + 1)))
  (hκlaw : ∀ T H, κ T H = P.map (fun w => hermitianProjectionState (X H T w)))
  (hκc : ∀ T, Continuous (fun H => hermitianLawAt (P := P) (X H) T))

private theorem dense_strict_signedRows (N : ℕ) : Dense {x : Row N | StrictAnti x.val} := by
  let e := rowHomeomorph N
  have he : {x : Row N | StrictAnti x.val} = e ⁻¹' {x | HuaPickrell.Strict x} := by
    ext x
    change StrictAnti x.val ↔ StrictMono (fun i : Fin N => x.val i.rev)
    constructor
    · exact fun h _ _ hij => h (Fin.rev_strictAnti hij)
    · intro h i j hij
      simpa only [Fin.rev_rev] using h (Fin.rev_strictAnti hij)
  rw [he, e.isOpenQuotientMap.dense_preimage_iff]
  exact HuaPickrell.dense_setOf_strict N

private theorem dense_simple_hermitian (N : ℕ) :
    Dense {H : Hermitian N | StrictAnti (orderedHermitianEigenvalues H)} := by
  intro H
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  let e := CauchyMoments.hermitianConjugationContinuousEquiv U
  let f (x : Row N) := e.symm (CauchyMoments.hermitianDiagonal x.val)
  have hf : Continuous f := e.symm.continuous.comp
    ((CauchyMoments.continuous_hermitianDiagonal N).comp continuous_subtype_val)
  let x := huaPickrellMatrixRow H
  have hx : f x = H := by
    apply e.injective
    rw [show e (f x) = CauchyMoments.hermitianDiagonal x.val from e.apply_symm_apply _]
    exact hU.symm
  have hmaps : MapsTo f {x : Row N | StrictAnti x.val}
      {K : Hermitian N | StrictAnti (orderedHermitianEigenvalues K)} := by
    intro y hy
    change StrictAnti (orderedHermitianEigenvalues (f y))
    have he := orderedHermitianEigenvalues_conjugate U (f y)
    change orderedHermitianEigenvalues (e (f y)) = _ at he
    rw [show e (f y) = CauchyMoments.hermitianDiagonal y.val from e.apply_symm_apply _,
      orderedHermitianEigenvalues_diagonal y.val y.property] at he
    exact he ▸ hy
  rw [← hx]
  exact (closure_mono hmaps.image_subset) (mem_closure_image hf.continuousAt (dense_strict_signedRows N x))

include hXH hX0 hXI hκlaw hκc in
/-- The descending spectral push-forward is the actual finite row kernel
for every Hermitian start, including at repeated eigenvalues. -/
theorem huaPickrellMatrixSpectralKernel (T : Time) (H : Hermitian (n + 1)) :
    (κ T H).map huaPickrellMatrixRow =
      (huaPickrellFiniteSemigroup s n).kernel T (huaPickrellMatrixRow H) := by
  let F (H : Hermitian (n + 1)) := (hermitianLawAt (P := P) (X H) T).map huaPickrellMatrixRow
  let G (x : Row (n + 1)) : ProbabilityMeasure (Row (n + 1)) :=
    let _ := (huaPickrellFiniteSemigroup s n).markov T
    ((huaPickrellFiniteSemigroup s n).kernel T x).toProbabilityMeasure
  have hF : Continuous F :=
    (ProbabilityMeasure.continuous_map (continuous_huaPickrellMatrixRow (n + 1))).comp
      (hκc T)
  have hG : Continuous G := by
    let : LocallyCompactSpace (Row (n + 1)) :=
      (OrbitalBeta.Foundations.isClosed_row (n + 1)).locallyCompactSpace
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    exact (huaPickrellFinite_isFeller s n).continuous_integral_bounded_continuous T
  have heq : {K : Hermitian (n + 1) | StrictAnti (orderedHermitianEigenvalues K)} ⊆
      {K | F K = G (huaPickrellMatrixRow K)} := by
    intro K hK
    apply ProbabilityMeasure.toMeasure_injective
    have hm : Measurable (fun w => hermitianProjectionState (X K T w)) :=
      (continuous_hermitianProjectionState (N := n + 1)).measurable.comp
        (((hXa K T).mono ((naturalFiltration mB).le T)).measurable)
    change (P.map (fun w => hermitianProjectionState (X K T w))).map huaPickrellMatrixRow =
      (huaPickrellFiniteSemigroup s n).kernel T (huaPickrellMatrixRow K)
    rw [Measure.map_map (continuous_huaPickrellMatrixRow (n + 1)).measurable hm]
    exact huaPickrellMatrixSpectralLaw_of_simple B hB mB hpath s K (X K) (hXa K) (hXc K)
      (hXH K) (hX0 K) (hXI K) hK T
  have hx : F H = G (huaPickrellMatrixRow H) :=
    closure_minimal heq (isClosed_eq hF (hG.comp (continuous_huaPickrellMatrixRow (n + 1))))
      (dense_simple_hermitian (n + 1) H)
  have hp := congrArg ProbabilityMeasure.toMeasure hx
  rw [hκlaw]
  exact hp

end Natural

end ISDE.Finite
