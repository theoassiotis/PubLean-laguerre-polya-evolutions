module

public import GLNSpde.Finite.MatrixGLClosedStarts
public import GLNSpde.Finite.MatrixGLNativeAdapter
public import MatrixBougerol.MultiplicativeRestartSource
public import MatrixBougerol.BrownianFutureIndependence

/-! Actual deterministic-time stationary independent right factors of the
constructed multiplicative matrix flow. Native canonical equations and the
exact time doubling to paper time are retained explicitly. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MultiplicativeRestartVersion MatrixBougerol.MultiplicativeRestartNatural
open MatrixBougerol.MultiplicativeLawTransport MatrixBougerol.MatrixItoProduct
open MatrixBougerol.CanonicalItoTimeShift

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- A process genuinely adapted to the future driver's natural filtration
is independent of the full original natural past. -/
theorem glMatrix_futureNatural_indep_past {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × MatrixDriver n) → Time → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (s : Time)
    (N : Process Ω (ComplexMatrix n))
    (hNa : StronglyAdapted (naturalFiltration
      (shifted_driver_measurable (fun a => B (true,a)) (fun a t => mB (true,a) t) s)) N) :
    Indep (MeasurableSpace.comap (fun ω t => N (2*t) ω) inferInstance) (naturalFiltration mB s) P := by
  let W := fun a => shiftedBrownian (B (true,a)) s
  let mW := shifted_driver_measurable (fun a => B (true,a)) (fun a t => mB (true,a) t) s
  let V := fun ω a t => W a t ω
  have hle (t : Time) : naturalFiltration mW t ≤ MeasurableSpace.comap V inferInstance := by
    change (⨆ u ≤ t, MeasurableSpace.comap (fun ω a => W a u ω) inferInstance) ≤ _
    apply iSup₂_le
    intro u _
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun f : MatrixDriver n → Time → ℝ => fun a => f a u)
      (Measurable.of_eval fun a => (measurable_pi_apply u).comp (measurable_pi_apply a)) rfl
  have hN : @Measurable Ω (Time → ComplexMatrix n) (MeasurableSpace.comap V inferInstance) inferInstance
      (fun ω t => N (2*t) ω) := by
    letI : MeasurableSpace Ω := MeasurableSpace.comap V inferInstance
    exact Measurable.of_eval fun t => ((hNa (2*t)).mono (hle (2*t))).measurable
  apply indep_of_indep_of_le_left
    (MatrixBougerol.BrownianFutureIndependence.subfamily_future_indep_natural
      (fun a => (hB a).toIsPreBrownianReal) mB hpath s (fun a : MatrixDriver n => (true,a)))
  exact hN.comap_le

/-- An actual constructed native matrix flow has stationary independent
right factors at each deterministic time. The flow is observed at twice
native time to match the paper Brownian normalization. Its native canonical
matrix equation is part of the conclusion, with drift θ/2 and noise 1/√2.
No restart or factor independence is supplied as an assumption. -/
theorem exists_glMatrix_stationary_rightFactors {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × MatrixDriver n) → Time → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (θ : ℝ) (s : Time) :
    ∃ M : Process Ω (ComplexMatrix n),
    ∃ hMa : StronglyAdapted (naturalFiltration mB) M,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
      (∀ᵐ ω ∂P, M 0 ω = 1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω)) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (θ/2) • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
          (W_adapted mB) (W_increment_indep_past hB mB hpath)
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      (∀ i j T, TendstoInMeasure P
        (fun m => rawGLMatrixItoSum (fun t ω => M (2*t) ω)
          (fun a t ω => MatrixBougerol.InverseAlgebra.noiseScale * B (true,a) (2*t) ω) i j T m) atTop
        (fun ω => M (2*T) ω i j - M 0 ω i j -
          timeIntegral (fun t => (θ : ℂ)*M (2*t) ω i j) T)) ∧
      ∃ R : Process Ω (ComplexMatrix n),
        (∀ᵐ ω ∂P, Continuous (fun t => R t ω)) ∧
        (∀ᵐ ω ∂P, R 0 ω = 1) ∧
        (∀ᵐ ω ∂P, ∀ t, M (2*(s+t)) ω = M (2*s) ω * R t ω) ∧
        (∀ᵐ ω ∂P, ∀ t, R t ω = (M (2*s) ω)⁻¹ * M (2*(s+t)) ω) ∧
        IdentDistrib (fun ω t => R t ω) (fun ω t => M (2*t) ω) P P ∧
        Indep (MeasurableSpace.comap (fun ω t => R t ω) inferInstance) (naturalFiltration mB (2*s)) P := by
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  let F := naturalFiltration mB
  let hWa := W_adapted mB
  let hWi := W_increment_indep_past hB mB hpath
  have hWpath : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (fun _ _ h => (Prod.mk.inj h).2)
  let Ws := fun a => shiftedBrownian (W a) (2*s)
  let hWs := fun a => shiftedBrownian_isBrownian (hW a) (2*s)
  let mWs := shifted_driver_measurable W mW (2*s)
  let hpathWs := shifted_driver_path_indep W hWpath (2*s)
  let Fs := naturalFiltration mWs
  let hWsa := stronglyAdapted_coordinate mWs
  let hWsi := forward_natural_increment_indep_past Ws hWs mWs hpathWs
  obtain ⟨M, K, hMa, hKa, hMc, hKc, hinit, hinv, hMI, N, hNa, hNc, hN0, hNI, hN⟩ :=
    MatrixBougerol.MultiplicativeRestartSource.exists_source_restart_natural_version B hB mB hpath (θ/2) (2*s)
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 1 := hinit.mono fun _ h => h.1
  have hMu : ∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω) := hinv.mono fun _ h t => (h t).1
  have hcross a b (hab : a ≠ b) u v (_ : u ≤ v) :=
    distinct_increment_indepFun hpath (true,a) (true,b) (fun h => hab (Prod.mk.inj h).2) u v
  have hjoint a b (_ : a ≠ b) u v (huv : u ≤ v) :=
    pair_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath (true,a) (true,b) huv
  have hcrosss a b (hab : a ≠ b) u v (_ : u ≤ v) := distinct_increment_indepFun hpathWs a b hab u v
  have hjoints a b (_ : a ≠ b) u v (huv : u ≤ v) :=
    pair_increment_indep_past (fun a => (hWs a).toIsPreBrownianReal) mWs hpathWs a b huv
  have hlaw := multiplicative_solution_joint_identDistrib W hW F hWa hWi hWpath hcross hjoint
    Ws hWs Fs hWsa hWsi hpathWs hcrosss hjoints (θ/2) M N hMa hNa hMc hNc hM0 hN0 hMI hNI
  have hstat := (hlaw.comp measurable_fst).symm.comp
    (Measurable.of_eval fun t => measurable_pi_apply (2*t))
  let R := fun t ω => N (2*t) ω
  have hRcont : ∀ᵐ ω ∂P, Continuous (fun t => R t ω) :=
    hNc.mono fun _ hc => hc.comp (continuous_const.mul continuous_id)
  have hR0 : ∀ᵐ ω ∂P, R 0 ω = 1 := by
    filter_upwards [hN0] with ω hω
    simpa only [R, mul_zero] using hω
  have hfactor : ∀ᵐ ω ∂P, ∀ t, R t ω = (M (2*s) ω)⁻¹ * M (2*(s+t)) ω := by
    filter_upwards [hN] with ω hn
    intro t
    simpa only [R, mul_add] using hn (2*t)
  have hflow : ∀ᵐ ω ∂P, ∀ t, M (2*(s+t)) ω = M (2*s) ω * R t ω := by
    filter_upwards [hfactor, hMu] with ω hf hu
    intro t
    rw [hf t, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (M (2*s) ω) ((Matrix.isUnit_iff_isUnit_det (M (2*s) ω)).mp (hu (2*s))), Matrix.one_mul]
  have hpaper := nativeMatrix_paper_dyadic W hW F hWa hWi θ M hMa hMc
    (fun t => ((hMa t).mono (F.le t)).measurable) hMI
  refine ⟨M, hMa, hMc, hM0, hMu, hMI, hpaper, R, hRcont, hR0, hflow, hfactor, ?_, ?_⟩
  · exact hstat
  · exact glMatrix_futureNatural_indep_past B hB mB hpath (2*s) N hNa

end GLNSpde
