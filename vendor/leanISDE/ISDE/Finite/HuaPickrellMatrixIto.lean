import MatrixBougerol.Equation6CompactDynkin
import MatrixBougerol.ContinuousLocalItoLinearity
import MatrixBougerol.FiniteBrownianFiltration

/-! The pathwise Itô formula for the actual matrix Hua–Pickrell equation (6)
on the real Hermitian state space. -/

open Filter Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators NNReal Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ISDE.Finite

open CauchyMoments LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.Equation6CompactDynkin
open MatrixBougerol.Equation6L2Construction
open MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.GeneralContinuousVectorIto
open MatrixBougerol.HuaPickrellInfinitesimalInvariance
open MatrixBougerol.MatrixItoProduct

/-- The derivative of a real observable in the full direction of one
original real Brownian driver of equation (6). -/
noncomputable def huaPickrellMatrixTestNoise {N : ℕ}
    (f : HermitianMatrix N → ℝ) (H : HermitianMatrix N) (a : Fin N × Fin N × Bool) : ℝ :=
  fderiv ℝ f H (noiseState H a)

theorem continuous_huaPickrellMatrixTestNoise {N : ℕ}
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (a : Fin N × Fin N × Bool) :
    Continuous (fun H => huaPickrellMatrixTestNoise f H a) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply (continuous_noiseState N a)

section Ito

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ}
  (hB : ∀ a, IsBrownianReal (B a) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
variable (U : ℝ≥0 → Ω → HermitianMatrix N)
  (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
variable (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)

local notation "A" => Fin N × Fin N × Bool
local notation "I" => Fin (Fintype.card (Fin N × Fin N × Bool))

/-- The actual canonical scalar integral of the derivative in one
matrix-noise direction. It retains the supplied filtration and clock. -/
noncomputable def huaPickrellMatrixTestIto (a : A) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB a) ℱ (hBa a) (hind a)
    (fun t ω => huaPickrellMatrixTestNoise f (U t ω) a)
    (fun t => (continuous_huaPickrellMatrixTestNoise f hf a).comp_stronglyMeasurable (hUa t))
    (hUc.mono fun _ hu => (continuous_huaPickrellMatrixTestNoise f hf a).comp hu)

variable
  (hcross : ∀ a c, a ≠ c → ∀ p q, p ≤ q →
    IndepFun (fun ω => B a q ω - B a p ω) (fun ω => B c q ω - B c p ω) P)
  (hjoint : ∀ a c, a ≠ c → ∀ p q, p ≤ q → Indep (MeasurableSpace.comap
    (fun ω => (B a q ω - B a p ω, B c q ω - B c p ω)) inferInstance) (ℱ p) P)
  (s : ℂ) (H₀ : HermitianMatrix N)
  (hU0 : U 0 =ᵐ[P] fun _ => H₀)
  (hUI : ∀ r i j T, (fun ω => matrixEntryCoordinate
      (fun t ω => (U t ω : Matrix (Fin N) (Fin N) ℂ)) r i j T ω -
      matrixEntryCoordinate (fun t ω => (U t ω : Matrix (Fin N) (Fin N) ℂ)) r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
        (fun t ω => MatrixBougerol.SDECoefficients.drift s (U t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB ℱ hBa hind (fun t ω => (U t ω : Matrix (Fin N) (Fin N) ℂ))
        (fun t => (MatrixBougerol.HermitianDeterminantPhase.inclusion N).continuous.comp_stronglyMeasurable
          (hUa t))
        (hUc.mono fun _ hc => (MatrixBougerol.HermitianDeterminantPhase.inclusion N).continuous.comp hc)
        r i j T)

set_option maxHeartbeats 1700000 in
include hcross hjoint hU0 hUI in
/-- Itô for a C² Hermitian observable of an actual solution of equation (6).
The martingale part keeps one integral per original Brownian coordinate. -/
theorem huaPickrellMatrix_ito_C2_fixedTime (T : ℝ≥0) :
    (fun ω => f (U T ω) - f (U 0 ω)) =ᵐ[P] fun ω =>
      (∑ a, huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf a T ω) +
        ∫ r in Ioc (0 : ℝ) (T : ℝ), noiseGenerator s f (U r.toNNReal ω) := by
  classical
  let X := fun t ω => (U t ω : Matrix (Fin N) (Fin N) ℂ)
  have hXa : StronglyAdapted ℱ X := fun t =>
    (MatrixBougerol.HermitianDeterminantPhase.inclusion N).continuous.comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := hUc.mono fun _ hc =>
    (MatrixBougerol.HermitianDeterminantPhase.inclusion N).continuous.comp hc
  have hX0 : X 0 =ᵐ[P] fun _ => (H₀ : Matrix (Fin N) (Fin N) ℂ) :=
    hU0.mono fun _ h => congrArg Subtype.val h
  let F := fun t ω => flattenMatrixLinear (X t ω)
  have hFa : StronglyAdapted ℱ F := fun t =>
    (flattenMatrixLinear (n := Fin N)).continuous.comp_stronglyMeasurable (hXa t)
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω) := hXc.mono fun _ hx =>
    (flattenMatrixLinear (n := Fin N)).continuous.comp hx
  have hFeq := source_residual_to_flattened hB ℱ hBa hind s H₀ X hXa hXc
    (Eventually.of_forall fun ω t => (U t ω).isHermitian) hX0 hUI
  let b := flattenedDrift (n := Fin N) s
  let σ := flattenedDiffusion (n := Fin N)
  let a := fun t ω i => b (F t ω) i
  let K := fun i u t ω => σ (F t ω) i u
  let driver : I ≃ A := coordinateEquiv.symm
  have ha i : ∀ᵐ ω ∂P, ∀ p q, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume p q :=
    hFc.mono fun _ hx p q => ((lipschitzWith_flattenedDrift s i).continuous.comp
      (hx.comp continuous_real_toNNReal)).intervalIntegrable p q
  have hKa i u : StronglyAdapted ℱ (K i u) := fun t =>
    (lipschitzWith_flattenedDiffusion i u).continuous.comp_stronglyMeasurable (hFa t)
  have hKc i u : ∀ᵐ ω ∂P, Continuous (fun t => K i u t ω) := hFc.mono fun _ hx =>
    (lipschitzWith_flattenedDiffusion i u).continuous.comp hx
  have hFR i S : (fun ω => F S ω i - F 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) =ᵐ[P]
      fun ω => ∑ u, continuousLocalIto (hB (driver u)) ℱ (hBa (driver u))
        (hind (driver u)) (K i u) (hKa i u) (hKc i u) S ω := by
    filter_upwards [hFeq i S, hU0] with ω h h0
    have hz : F 0 ω i = flattenMatrixLinear (H₀ : Matrix (Fin N) (Fin N) ℂ) i :=
      congrArg (fun H : HermitianMatrix N => flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ) i) h0
    change F S ω i = _ at h
    linarith only [h, hz]
  let g := extendTest f
  have hg : ContDiff ℝ 2 g := contDiff_extendTest f hf
  have hIto := continuous_vector_ito_C2_fixedTime (fun u => B (driver u))
    (fun u => hB (driver u)) ℱ (fun u => hBa (driver u)) (fun u => hind (driver u))
    (fun u v huv p q hpq => hcross _ _ (driver.injective.ne huv) p q hpq)
    (fun u v huv p q hpq => hjoint _ _ (driver.injective.ne huv) p q hpq)
    F a K hFa hFc ha hKa hKc hFR g hg T
  have hReg := itoDriftIntegral_eq_generator b (fun i => (lipschitzWith_flattenedDrift s i).continuous)
    σ (fun i u => (lipschitzWith_flattenedDiffusion i u).continuous) g hg F hFc T
  have hIntegral : MatrixBougerol.GeneralVectorDynkin.itoDriftIntegral g F a K T =ᵐ[P]
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), noiseGenerator s f (U r.toNNReal ω)) := by
    filter_upwards [hReg] with ω h
    exact h.trans (integral_congr_ae (Eventually.of_forall fun r =>
      projected_generator_eq_source s f hf (U r.toNNReal ω)))
  have hTestValue t ω : g (F t ω) = f (U t ω) :=
    congrArg f (projectionCoordinates_flatten (U t ω))
  let W (u i : I) (t : ℝ≥0) (ω : Ω) := vectorPartial g i (F t ω) * K i u t ω
  have hWa u i : StronglyAdapted ℱ (W u i) := fun t =>
    ((vectorPartial_continuous g hg i).comp_stronglyMeasurable (hFa t)).mul (hKa i u t)
  have hWc u i : ∀ᵐ ω ∂P, Continuous (fun t => W u i t ω) := by
    filter_upwards [hFc, hKc i u] with ω hFω hKω
    exact ((vectorPartial_continuous g hg i).comp hFω).mul hKω
  have hNoise u :
      finiteLinearProcess (fun _ : I => 1) (W u) =
        fun t ω => huaPickrellMatrixTestNoise f (U t ω) (driver u) := by
    funext t ω
    let v : I → ℝ := fun i => K i u t ω
    have hv : v = flattenMatrixLinear (noiseState (U t ω) (driver u) : Matrix (Fin N) (Fin N) ℂ) :=
      funext fun i => flattenedDiffusion_eq_source _ (U t ω).isHermitian i u
    calc
      finiteLinearProcess (fun _ : I => 1) (W u) t ω = fderiv ℝ g (F t ω) v := by
        rw [finite_vector_linear_expansion]
        simp only [finiteLinearProcess, one_mul, W, vectorPartial, v, mul_comm]
      _ = huaPickrellMatrixTestNoise f (U t ω) (driver u) := by
        rw [show fderiv ℝ g (F t ω) = fderiv ℝ (extendTest f) (F t ω) from rfl,
          fderiv_extendTest f hf]
        change fderiv ℝ f (projectionCoordinates N (F t ω)) (projectionCoordinates N v) = _
        rw [hv, projectionCoordinates_flatten, projectionCoordinates_flatten,
          huaPickrellMatrixTestNoise]
  have hLin u := continuousLocalIto_finite_linear (hB (driver u)) ℱ (hBa (driver u)) (hind (driver u))
    (fun _ : I => 1) (W u) (hWa u) (hWc u)
  have hAgree u := continuousLocalIto_indistinguishable (hB (driver u)) ℱ (hBa (driver u)) (hind (driver u))
    (finiteLinearProcess (fun _ : I => 1) (W u))
    (fun t ω => huaPickrellMatrixTestNoise f (U t ω) (driver u))
    (finiteLinearProcess_adapted ℱ _ _ (hWa u))
    (fun t => (continuous_huaPickrellMatrixTestNoise f hf (driver u)).comp_stronglyMeasurable (hUa t))
    (finiteLinearProcess_continuous _ _ (hWc u))
    (hUc.mono fun _ hu => (continuous_huaPickrellMatrixTestNoise f hf (driver u)).comp hu)
    (Eventually.of_forall fun ω t => congrFun (congrFun (hNoise u) t) ω)
  filter_upwards [hIto, hIntegral, ae_all_iff.mpr hLin, ae_all_iff.mpr hAgree]
    with ω hItoω hInt hLinω hAgreeω
  have hTerm (u : I) :
      (∑ i, partialIto (hB (driver u)) ℱ (hBa (driver u)) (hind (driver u))
        F hFa hFc (K i u) (hKa i u) (hKc i u) g hg i T ω) =
        huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf (driver u) T ω := by
    rw [huaPickrellMatrixTestIto, ← hAgreeω u T, hLinω u T]
    simp only [one_mul]
    rfl
  have hsum : (∑ i, ∑ u : I, partialIto (hB (driver u)) ℱ (hBa (driver u)) (hind (driver u))
        F hFa hFc (K i u) (hKa i u) (hKc i u) g hg i T ω) =
        ∑ a, huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf a T ω := by
    rw [Finset.sum_comm]
    simp_rw [hTerm]
    exact driver.sum_comp (fun a : A => huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf a T ω)
  have hMain : f (U T ω) - f (U 0 ω) =
      (∑ a, huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf a T ω) +
        MatrixBougerol.GeneralVectorDynkin.itoDriftIntegral g F a K T ω := by
    unfold MatrixBougerol.GeneralVectorDynkin.itoDriftIntegral
    rw [← hsum, ← hTestValue T ω, ← hTestValue 0 ω, hItoω]
    ring
  rw [hMain, hInt]

include hcross hjoint hU0 hUI in
/-- The pathwise C² formula holds simultaneously at every physical time. -/
theorem huaPickrellMatrix_ito_C2 :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, f (U T ω) - f (U 0 ω) =
      (∑ a, huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf a T ω) +
        ∫ r in Ioc (0 : ℝ) (T : ℝ), noiseGenerator s f (U r.toNNReal ω) := by
  let J := huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf
  have hJ a : ∀ᵐ ω ∂P, Continuous (fun t => J a t ω) :=
    (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a)
      (fun t ω => huaPickrellMatrixTestNoise f (U t ω) a)
      (fun t => (continuous_huaPickrellMatrixTestNoise f hf a).comp_stronglyMeasurable (hUa t))
      (hUc.mono fun _ hu => (continuous_huaPickrellMatrixTestNoise f hf a).comp hu)).2.1
  filter_upwards [hUc, ae_all_iff.mpr hJ,
    ae_all_iff.mpr (fun k => huaPickrellMatrix_ito_C2_fixedTime hB ℱ hBa hind U hUa hUc f hf
      hcross hjoint s H₀ hU0 hUI (denseSeq ℝ≥0 k))] with ω hU hJω hEq
  let G (r : ℝ) := noiseGenerator s f (U r.toNNReal ω)
  have hGc : Continuous G :=
    (continuous_noiseGenerator s f hf).comp (hU.comp continuous_real_toNNReal)
  have hD : Continuous (fun T : ℝ≥0 => ∫ r in Ioc (0 : ℝ) (T : ℝ), G r) := by
    have hc : Continuous (fun T : ℝ≥0 => ∫ r in (0 : ℝ)..(T : ℝ), G r) :=
      (intervalIntegral.differentiable_integral_of_continuous hGc).continuous.comp continuous_subtype_val
    convert hc using 1
    funext T
    exact (intervalIntegral.integral_of_le T.coe_nonneg).symm
  have hL : Continuous (fun T : ℝ≥0 => f (U T ω) - f (U 0 ω)) :=
    (hf.continuous.comp hU).sub continuous_const
  have hR : Continuous (fun T : ℝ≥0 => (∑ a, J a T ω) + ∫ r in Ioc (0 : ℝ) (T : ℝ), G r) :=
    (continuous_finsetSum _ fun a _ => hJω a).add hD
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer hL hR (funext hEq))

end Ito

open MatrixBougerol.FiniteBrownianFiltration in
/-- The same intrinsic Itô formula on the actual common Brownian natural
filtration. The mixed increment premises are consequences of independence
of the original coordinate paths. -/
theorem huaPickrellMatrix_ito_C2_natural
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (H₀ : HermitianMatrix N)
    (X : ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hXa : StronglyAdapted (naturalFiltration mB) X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXH : ∀ t ω, (X t ω).IsHermitian)
    (hX0 : X 0 =ᵐ[P] fun _ => (H₀ : Matrix (Fin N) (Fin N) ℂ))
    (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => MatrixBougerol.SDECoefficients.drift s (X t ω))
          r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
        (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
          (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv) X hXa hXc r i j T)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) :
    let U (t : ℝ≥0) (ω : Ω) : HermitianMatrix N := ⟨X t ω, (hXH t ω).isSelfAdjoint⟩
    let hUa : StronglyAdapted (naturalFiltration mB) U :=
      fun t => ((hXa t).measurable.subtype_mk).stronglyMeasurable
    let hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) :=
      hXc.mono fun ω hc => hc.subtype_mk (fun t => (hXH t ω).isSelfAdjoint)
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, f (U T ω) - f (U 0 ω) =
      (∑ a, huaPickrellMatrixTestIto hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
        (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
          (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv) U hUa hUc f hf a T ω) +
        ∫ r in Ioc (0 : ℝ) (T : ℝ), noiseGenerator s f (U r.toNNReal ω) := by
  intro U hUa hUc
  exact huaPickrellMatrix_ito_C2 hB _ (stronglyAdapted_coordinate mB)
    (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv) U hUa hUc f hf
    (fun a c hac u v _ => distinct_increment_indepFun hpath a c hac u v)
    (fun a c _ u v huv => pair_increment_indep_past (s := u) (t := v)
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a c huv)
    s H₀ (hX0.mono fun _ h => Subtype.ext h) hXI

end ISDE.Finite
