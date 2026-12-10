module

public import MatrixBougerol.SourceForcingRestart
public import MatrixBougerol.VariationSDEConstruction
public import MatrixBougerol.SourceForcingFiltrationTransfer
public import MatrixBougerol.WNaturalVariationConstructionMatrices
public import MatrixBougerol.MatrixForcingLawTransportIndependent
public import MatrixBougerol.BrownianFutureIndependence

/-! A previously fixed native multiplicative solution has an actual restart
forcing pair in the future FULL natural filtration. Inverses, forcing
restart, joint law and whole-future/past independence are produced. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.MatrixItoProduct
open MatrixBougerol.VariationSDEConstruction MatrixBougerol.JointSourceMatrices
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.CanonicalItoTimeShift MatrixBougerol.MultiplicativeRestartVersion
open MatrixBougerol.MultiplicativeRestartNatural MatrixBougerol.SourceForcingRestart
open MatrixBougerol.WNaturalVariationConstructionMatrices
open MatrixBougerol.SourceForcingFiltrationTransfer MatrixBougerol.MatrixForcingLawTransport
open MatrixBougerol.MatrixForcingLawTransportIndependent MatrixBougerol.AdaptedProcessIndependence

namespace MatrixBougerol.SourceForcingRestartFixed

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Literal shifted full tagged driver. -/
def shiftedTaggedDriver
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) :
    (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ := fun a => shiftedBrownian (B a) s

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem shiftedTagged_measurable
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}
    (mB : ∀ a t, Measurable (B a t)) (s : ℝ≥0) (a : Bool × (n × n × Bool)) (t : ℝ≥0) :
    Measurable (shiftedTaggedDriver B s a t) := (mB a (s+t)).sub (mB a s)

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem shiftedTagged_path_indep
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (s : ℝ≥0) :
    iIndepFun (fun a ω t => shiftedTaggedDriver B s a t ω) P :=
  hpath.comp (fun _ (f : ℝ≥0 → ℝ) t => f (s+t)-f s)
    (fun _ => Measurable.of_eval fun t => (measurable_pi_apply (s+t)).sub (measurable_pi_apply s))

/-- The fixed M is a genuine native own-W solution. No inverse, future
restart, forcing law or independence premise is supplied. -/
theorem exists_fixed_source_forcing_restart
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (ν μ : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0:ℝ) (T:ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a))
        (naturalFiltration (fun a t => mB (true,a) t))
        (stronglyAdapted_coordinate (fun a t => mB (true,a) t))
        (native_increment_indep (fun a => B (true,a)) (fun a => hB (true,a))
          (fun a t => mB (true,a) t) (hpath.precomp
            (show Function.Injective (fun a : n × n × Bool => (true,a)) from
              fun _ _ h => congrArg Prod.snd h)))
        forwardDiffusion continuous_forwardDiffusion M hMW hMc r i j T)
    (s : ℝ≥0) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := driver_increment_indep_past B hB mB hpath
    let hMa := stronglyAdapted_transfer (fun a t => mB (true,a) t) ℱ (W_adapted mB) M hMW
    let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) M μ hMa hMc
    let D := shiftedTaggedDriver B s
    let hD := fun a => shiftedBrownian_isBrownian (hB a) s
    let mD := shiftedTagged_measurable mB s
    let hDi := shiftedTagged_path_indep hpath s
    let 𝒢 := naturalFiltration mD
    let hDa := stronglyAdapted_coordinate mD
    let hinc := driver_increment_indep_past D hD mD hDi
    let mDW := fun a t => mD (true,a) t
    let hDWi := hDi.precomp (show Function.Injective (fun a : n × n × Bool => (true,a)) from
      fun _ _ h => congrArg Prod.snd h)
    ∃ Q : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hQW : StronglyAdapted (naturalFiltration mDW) Q,
    ∃ hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω),
    let hQa := stronglyAdapted_transfer mDW 𝒢 (W_adapted mD) Q hQW
    let FQ := sourceForcingIntegral (fun a => hD (false,a)) 𝒢 (fun a => hDa (false,a))
      (fun a => hinc (false,a)) Q μ hQa hQc
    (Q 0 =ᵐ[P] fun _ => 1) ∧
    (∀ r i j T, (fun ω => matrixEntryCoordinate Q r i j T ω -
      matrixEntryCoordinate Q r i j 0 ω - ∫ u in Ioc (0:ℝ) (T:ℝ),
        matrixEntryCoordinate (fun t ω => ν • Q t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => D (true,a)) (fun a => hD (true,a))
        (naturalFiltration mDW) (stronglyAdapted_coordinate mDW)
        (native_increment_indep (fun a => D (true,a)) (fun a => hD (true,a)) mDW hDWi)
        forwardDiffusion continuous_forwardDiffusion Q hQW hQc r i j T) ∧
    (∀ᵐ ω ∂P, ∀ t, M (s+t) ω=M s ω*Q t ω) ∧
    (∀ᵐ ω ∂P, ∀ t, F (s+t) ω=F s ω+M s ω*FQ t ω*(M s ω)ᴴ) ∧
    IdentDistrib (fun ω => ((fun t => F t ω),(fun t => M t ω)))
      (fun ω => ((fun t => FQ t ω),(fun t => Q t ω))) P P ∧
    IndepFun (fun ω => ((fun t => FQ t ω),(fun t => Q t ω))) (fun ω => (F s ω,M s ω)) P := by
  dsimp only
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hWi : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (g := fun a : n × n × Bool => (true,a)) (fun _ _ h => congrArg Prod.snd h)
  let ℱW := naturalFiltration mW
  let hWa := stronglyAdapted_coordinate mW
  let hWind := native_increment_indep W hW mW hWi
  have hc a b (hab : a ≠ b) u v (_huv : u ≤ v) := distinct_increment_indepFun hWi a b hab u v
  have hj a b (_hab : a ≠ b) u v (huv : u ≤ v) :=
    pair_increment_indep_past (fun a => (hW a).toIsPreBrownianReal) mW hWi a b huv
  obtain ⟨M₀,K,hM₀a,hKa,hM₀c,_hKc,hinit,hinv,hM₀I,_hKI,_hKadjI⟩ :=
    exists_W_natural_source_matrices W hW mW hWi ν
  have heq := MatrixMultiplicativeUniqueness.matrix_multiplicative_pathwise_unique
    W hW ℱW hWa hWind hc hj ν M M₀ hMW hM₀a hMc hM₀c hM0 (hinit.mono fun _ h => h.1) hMI hM₀I
  have hKM : ∀ᵐ ω ∂P, K s ω*M s ω=1 := by
    filter_upwards [heq,hinv] with ω he hi
    rw [he s]
    exact (hi s).2.2.1
  have hMK : ∀ᵐ ω ∂P, M s ω*K s ω=1 := by
    filter_upwards [heq,hinv] with ω he hi
    rw [he s]
    exact (hi s).2.1
  obtain ⟨Q,hQW,hQc,hQ0,hQI,hQrel⟩ := exists_restart_natural_version
    W hW mW hWi ℱW hWa hWind hc hj ν M K hMW hKa hMc hMI s hKM
  let D := shiftedTaggedDriver B s
  let hD := fun a => shiftedBrownian_isBrownian (hB a) s
  let mD := shiftedTagged_measurable mB s
  let hDi := shiftedTagged_path_indep hpath s
  let 𝒢 := naturalFiltration mD
  let hDa := stronglyAdapted_coordinate mD
  let hinc := driver_increment_indep_past D hD mD hDi
  let mDW := fun a t => mD (true,a) t
  let hMa := stronglyAdapted_transfer mW ℱ (W_adapted mB) M hMW
  let hQa := stronglyAdapted_transfer mDW 𝒢 (W_adapted mD) Q hQW
  have hQshift : StronglyAdapted (shiftedFiltration ℱ s) Q :=
    stronglyAdapted_transfer (shifted_driver_measurable W mW s) (shiftedFiltration ℱ s)
      (fun a => shiftedBrownian_adapted ℱ (W a) (W_adapted mB a) s) Q hQW
  have hrel : ∀ᵐ ω ∂P, ∀ t, M (s+t) ω=M s ω*Q t ω := by
    filter_upwards [hQrel,hMK] with ω hq hm
    intro t
    have he := congrArg (fun A => M s ω*A) (hq t)
    simpa only [← Matrix.mul_assoc,hm,Matrix.one_mul] using he.symm
  have hraw := sourceForcingIntegral_restart_of_relation (fun a => hB (false,a)) ℱ
    (fun a => hBa (false,a)) (fun a => hind (false,a)) M Q μ hMa hMc s hQshift hQc hrel
  have ht := sourceForcingIntegral_filtration_independent (fun a => hD (false,a))
    (shiftedFiltration ℱ s) 𝒢
    (fun a => shiftedBrownian_adapted ℱ (B (false,a)) (hBa (false,a)) s)
    (fun a => hDa (false,a))
    (fun a => shiftedBrownian_increment_indep ℱ (B (false,a)) (hind (false,a)) s)
    (fun a => hinc (false,a)) Q μ hQshift hQa hQc
  let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc
  let FQ := sourceForcingIntegral (fun a => hD (false,a)) 𝒢 (fun a => hDa (false,a))
    (fun a => hinc (false,a)) Q μ hQa hQc
  have hsplit : ∀ᵐ ω ∂P, ∀ t, F (s+t) ω=F s ω+M s ω*FQ t ω*(M s ω)ᴴ := by
    filter_upwards [hraw,ht] with ω hr ht
    intro t
    simpa only [ht t] using hr t
  have hPair := tagged_natural_multiplicative_pair_identDistrib B hB mB hpath
    D hD mD hDi ν M Q hMW hQW hMc hQc hM0 hQ0 hMI hQI
  have hLaw := sourceForcingIntegral_joint_identDistrib
    (fun a => hB (false,a)) ℱ (fun a => hBa (false,a)) (fun a => hind (false,a))
    (fun a => hD (false,a)) 𝒢 (fun a => hDa (false,a)) (fun a => hinc (false,a))
    M Q hMa hQa hMc hQc μ hPair
  have hFa := (sourceForcingIntegral_spec (fun a => hB (false,a)) ℱ
    (fun a => hBa (false,a)) (fun a => hind (false,a)) M μ hMa hMc).1
  have hFQa := (sourceForcingIntegral_spec (fun a => hD (false,a)) 𝒢
    (fun a => hDa (false,a)) (fun a => hinc (false,a)) Q μ hQa hQc).1
  have hFuture := (measurable_wholeProcess mD FQ hFQa).prodMk (measurable_wholeProcess mD Q hQa)
  have hPast : Measurable[ℱ s] (fun ω => (F s ω,M s ω)) :=
    (hFa s).measurable.prodMk (hMa s).measurable
  have hInd : IndepFun (fun ω => ((fun t => FQ t ω),(fun t => Q t ω)))
      (fun ω => (F s ω,M s ω)) P :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (BrownianFutureIndependence.future_indep_natural (fun a => (hB a).toIsPreBrownianReal) mB hpath s)
      hFuture.comap_le) hPast.comap_le
  exact ⟨Q,hQW,hQc,hQ0,hQI,hrel,hsplit,hLaw,hInd⟩

end MatrixBougerol.SourceForcingRestartFixed
