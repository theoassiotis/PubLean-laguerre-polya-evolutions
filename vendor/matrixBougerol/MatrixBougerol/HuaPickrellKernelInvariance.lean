module

public import MatrixBougerol.HuaPickrellBackwardStationarity
public import MatrixBougerol.Equation6AffineSemigroup
public import MatrixBougerol.GeneralInitialBougerolLawFixed
public import MatrixBougerol.ForcingPolynomialMomentsConstruction
public import MatrixBougerol.HermitianAffineExpectationRegularity
public import MatrixBougerol.SmoothMeasureExt

/-! Actual Hua–Pickrell invariance for constructed equation-(6) kernels.
All kernel composition, affine backward regularity and polynomial moments
are proved internally from genuine source Brownian models and SDE data. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open scoped MatrixBougerol.HuaPickrellStationaryTestExtension
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.WNaturalVariationConstructionMatrices MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6TransitionKernel MatrixBougerol.GeneralInitialBougerolLawFixed
open MatrixBougerol.ForcingPolynomialMoments MatrixBougerol.HermitianAffineExpectation
open MatrixBougerol.Equation6AffineSemigroup MatrixBougerol.HuaPickrellBackwardStationarity
open MatrixBougerol.HuaPickrellMatrix MatrixBougerol.SmoothMeasureExt
namespace MatrixBougerol.HuaPickrellKernelInvariance

/-- Every actual equation-(6) kernel family preserves the independently
normalized complex Hua–Pickrell law. The source auxiliary matrix Brownian
model produces the affine representation; it may be on a different space
from the given source solutions. No moments, semigroup, backward regularity,
forward uniqueness or invariance premises are supplied. -/
theorem actual_equation6_kernels_invariant
    {N : ℕ} {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (B : (Bool × (Fin N × Fin N × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (C : (Fin N × Fin N × Bool) → ℝ≥0 → Ω' → ℝ) (hC : ∀ a, IsBrownianReal (C a) Q)
    (mC : ∀ a t, Measurable (C a t)) (hpathC : iIndepFun (fun a ω t => C a t ω) Q)
    (s : ℂ) (X : HermitianMatrix N → ℝ≥0 → Ω' → Matrix (Fin N) (Fin N) ℂ)
    (hXa : ∀ H, StronglyAdapted (naturalFiltration mC) (X H))
    (hXc : ∀ H, ∀ᵐ ω ∂Q, Continuous (fun t => X H t ω))
    (hXH : ∀ H t ω, (X H t ω).IsHermitian)
    (hX0 : ∀ H, X H 0 =ᵐ[Q] fun _ => (H : Matrix (Fin N) (Fin N) ℂ))
    (hXI : ∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
      matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Ioc (0:ℝ) (T:ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X H t ω)) r i j u.toNNReal ω) =ᵐ[Q]
      equation6ItoSum hC (naturalFiltration mC) (stronglyAdapted_coordinate mC)
        (fun a u v huv => coordinate_increment_indep_past (s:=u) (t:=v)
          (fun a => (hC a).toIsPreBrownianReal) mC hpathC a huv)
        (X H) (hXa H) (hXc H) r i j T)
    (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N))
    (hκ : ∀ t, IsMarkovKernel (κ t))
    (hκmap : ∀ t H, κ t H = Q.map (fun ω => hermitianProjectionState (X H t ω)))
    (hs : (-1/2:ℝ) < s.re) :
    ∀ t, (κ t).Invariant (matrixMeasure s N hs) := by
  let ν := s.re+(N:ℝ)/2
  let μ := Real.sqrt 2*s.im
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  let W := fun a => B (true,a)
  let mW := fun a t => mB (true,a) t
  obtain ⟨L,J,hLW,hJW,hLc,hJc,hinit,hinv,hLI,_hJI,_hJadjI,hLmom,hJmom,hFmom⟩ :=
    exists_source_matrices_forcing_all_polynomial_moments B hB mB hpath (-ν) μ
  let hLa := stronglyAdapted_transfer mW ℱ (W_adapted mB) L hLW
  let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ
    (fun a => hBa (false,a)) (fun a => hind (false,a)) L μ hLa hLc
  have hL0 : L 0 =ᵐ[P] fun _ => 1 := hinit.mono fun _ h => h.1
  have hFspec := sourceForcingIntegral_spec (fun a => hB (false,a)) ℱ
    (fun a => hBa (false,a)) (fun a => hind (false,a)) L μ hLa hLc
  have hc a b (hab : a ≠ b) u v (_ : u ≤ v) :=
    distinct_increment_indepFun hpathC a b hab u v
  have hj a b (_ : a ≠ b) u v (huv : u ≤ v) :=
    pair_increment_indep_past (fun a => (hC a).toIsPreBrownianReal) mC hpathC a b huv
  have hκaffine t H : κ t H = P.map (fun ω => affineValue N (L t ω) (F t ω) H) := by
    have hLaw := any_equation6_solution_identDistrib_fixed_affine B hB mB hpath s
      L hLW hLc hL0 (by simpa only [Fintype.card_fin] using hLI)
      (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian
      C hC (naturalFiltration mC) (stronglyAdapted_coordinate mC)
      (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hC a).toIsPreBrownianReal) mC hpathC a huv)
      hpathC hc hj (X H) (hXa H) (hXc H)
      (Eventually.of_forall fun ω u => hXH H u ω) (hX0 H) (hXI H) t
    rw [hκmap]
    exact (hLaw.comp (continuous_hermitianProjectionState N).measurable).map_eq
  have hCK (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
      (hc : HasCompactSupport f) (t h : ℝ≥0) (H : HermitianMatrix N) :
      (∫ y, f y ∂κ (t+h) H) = ∫ y, (∫ z, f z ∂κ t y) ∂κ h H := by
    obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hf.continuous
    exact actual_affine_chapmanKolmogorov B hB mB hpath s L hLW hLc hL0 hLI
      κ hκaffine f hf.continuous A hA t h H
  have hBackward (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
      (hc : HasCompactSupport f) (t : ℝ≥0) :
      ContDiff ℝ 2 (fun H => ∫ y, f y ∂κ t H) ∧
      ∃ C1 C2 : ℝ,
        (∀ H, (1+‖H‖)^2*‖fderiv ℝ (fun K => ∫ y, f y ∂κ t K) H‖ ≤ C1) ∧
        (∀ H, (1+‖H‖)^2*‖fderiv ℝ (fderiv ℝ (fun K => ∫ y, f y ∂κ t K)) H‖ ≤ C2) := by
    obtain ⟨_,hLp⟩ := hLmom 3 t
    obtain ⟨_,hJp⟩ := hJmom 3 t
    obtain ⟨_,hFp⟩ := hFmom 2 t
    have hL16 : Integrable (fun ω => ‖L t ω‖^16) P := by simpa using (hLp t le_rfl).1
    have hJ16 : Integrable (fun ω => ‖J t ω‖^16) P := by simpa using (hJp t le_rfl).1
    have hF8 : Integrable (fun ω => ‖F t ω‖^8) P := by simpa using (hFp t le_rfl).1
    have hLm : StronglyMeasurable (L t) := (hLW t).mono ((naturalFiltration mW).le t)
    have hJm : StronglyMeasurable (J t) := (hJW t).mono ((naturalFiltration mW).le t)
    have hFm : StronglyMeasurable (F t) := (hFspec.1 t).mono (ℱ.le t)
    have hJL : ∀ᵐ ω ∂P, J t ω*L t ω=1 := hinv.mono fun _ h => (h t).2.2.1
    have he : (fun H => ∫ y, f y ∂κ t H) = affineExpectation (P := P) N (L t) (F t) f := by
      funext H
      rw [hκaffine]
      exact integral_map
        ((continuous_hermitianProjectionState N).measurable.comp
          (((hLm.measurable.mul measurable_const).mul (continuous_adjoint.measurable.comp hLm.measurable)).add hFm.measurable)).aemeasurable
        hf.continuous.measurable.aestronglyMeasurable
    obtain ⟨hReg,C0,C1,C2,_h0,_h1,_h2,hBounds⟩ :=
      affine_expectation_regular N (L t) (J t) (F t) hLm hJm hFm hL16 hJ16 hF8 hJL f hf hc
    rw [he]
    exact ⟨hReg,C1,C2,fun H => (hBounds H).2.1,fun H => (hBounds H).2.2⟩
  let := hκ
  intro t
  apply probabilityMeasure_ext_of_integral_contDiff_eq
  intro f hf hc
  exact compact_test_stationarity_of_weighted_backward_tests C hC mC hpathC s X hXa hXc
    hXH hX0 hXI κ hκ hκmap hs hCK hBackward f hf hc t

end MatrixBougerol.HuaPickrellKernelInvariance
