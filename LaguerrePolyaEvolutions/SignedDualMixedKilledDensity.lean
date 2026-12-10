module

public import LaguerrePolyaEvolutions.SignedDualMixedKilledPath
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkovLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual collision-killed signed geometric Brownian terminal densities.
The pinned general Karlin–McGregor theorem applies directly to the scalar
multiplicative Feller family on all of ℝ, including its absorbing state zero.
Nonzero starts preserve their signs; no diffusion theorem on an interval
crossing zero is invoked. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology CompactlySupported
namespace LaguerrePolyaEvolutions
open GLNSpde GLNSpde.Draft

/-- Actual scalar multiplicative transition law, with an absorbing zero state. -/
def signedScalarTransition (a : ℝ) (n : ℕ) (t : Time) (x : ℝ) : Measure ℝ :=
  (glLogGaussianLaw (-2*a) n (2*t) 0).map (fun z => x * Real.exp z)

instance signedScalarTransition_probability (a : ℝ) (n : ℕ) (t : Time) (x : ℝ) :
    IsProbabilityMeasure (signedScalarTransition a n t x) := by
  unfold signedScalarTransition
  exact (Measure.isProbabilityMeasure_map_iff
    ((continuous_const.mul Real.continuous_exp).measurable.aemeasurable)).mpr inferInstance

theorem signedScalarTransition_zero (a : ℝ) (n : ℕ) (x : ℝ) :
    signedScalarTransition a n 0 x = Measure.dirac x := by
  simp [signedScalarTransition, glLogGaussianLaw_zero]

/-- The product scalar family is the genuine transition law of the signed
base geometric row. -/
theorem signedScalarTransition_pi_map (a : ℝ) {n : ℕ} (t : Time) (x : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => glLogGaussianLaw (-2*a) n (2*t) 0)).map
      (fun w i => x i * Real.exp (w i)) = Measure.pi (fun i => signedScalarTransition a n t (x i)) := by
  exact Measure.pi_map_pi (fun i => ((continuous_const.mul Real.continuous_exp).measurable.aemeasurable))

/-- Transition integration can be realized on the fixed independent Brownian
space; this representation includes elapsed time zero. -/
theorem independentTransitionAction_signedScalar (a : ℝ) {n : ℕ} (t : Time)
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (x : Fin n → ℝ) :
    independentTransitionAction (signedScalarTransition a n) t F x =
      ∫ ω, F (signedBaseGeometricPath a x ω t) ∂constructedLogBrownianMeasure n := by
  rw [independentTransitionAction, ← signedScalarTransition_pi_map,
    integral_map (by fun_prop : Measurable (fun w : Fin n → ℝ => fun i => x i * Real.exp (w i))).aemeasurable
      hF.aestronglyMeasurable]
  have hf : Measurable (fun w : Fin n → ℝ => F (fun i => x i * Real.exp (w i))) :=
    hF.comp (by fun_prop)
  have h := (signedBaseLogPath_hasLaw a n t).integral_comp hf.aestronglyMeasurable
  exact h.symm

/-- Joint Feller continuity of the actual multiplicative scalar family,
including zero time and zero starting coordinates. -/
theorem continuous_independentTransitionAction_signedScalar (a : ℝ) (n : ℕ)
    (F : (Fin n → ℝ) → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) :
    Continuous (fun p : Time × (Fin n → ℝ) =>
      independentTransitionAction (signedScalarTransition a n) p.1 F p.2) := by
  simp_rw [independentTransitionAction_signedScalar a _ F hF.measurable]
  apply continuous_of_dominated (bound := fun _ => C)
  · intro p
    exact (hF.measurable.comp ((ContinuousMap.measurable_eval p.1).comp
      (measurable_signedBaseGeometricPath a p.2))).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hC _
  · exact integrable_const _
  · apply ae_of_all
    intro ω
    apply hF.comp
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_snd).mul
      (Real.continuous_exp.comp (((continuous_apply i).comp (signedBaseLogPath a n ω).continuous).comp continuous_fst))


/-- Conditional integration of a multiplicative restart uses the original
past σ-algebra and an independent future vector. -/
private theorem condExp_mul_exp_of_indep {Ω : Type} {m₀ m : MeasurableSpace Ω}
    {P : @Measure Ω m} [IsProbabilityMeasure P] (hm : m₀ ≤ m)
    {n : ℕ} {Z W : Ω → Fin n → ℝ} (hZ : Measurable[m₀] Z) (hW : Measurable W)
    (hind : Indep (MeasurableSpace.comap W inferInstance) m₀ P)
    (F : (Fin n → ℝ) → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    P[fun ω => F (fun i => Z ω i * Real.exp (W ω i)) | m₀] =ᵐ[P]
      fun ω => ∫ w, F (fun i => Z ω i * Real.exp (w i)) ∂P.map W := by
  have hZm : Measurable Z := hZ.mono hm le_rfl
  have hFn : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      F (fun i => p.1 i * Real.exp (p.2 i))) := hF.measurable.comp (by fun_prop)
  have hi : Integrable (fun ω => F (fun i => Z ω i * Real.exp (W ω i))) P :=
    (integrable_const C).mono' (hFn.comp (hZm.prodMk hW)).aestronglyMeasurable
      (ae_of_all _ fun _ => hC _)
  have hJc : Continuous (fun z : Fin n → ℝ => ∫ w, F (fun i => z i * Real.exp (w i)) ∂P.map W) := by
    apply continuous_of_dominated (bound := fun _ => C)
    · intro z
      exact (hF.measurable.comp (by fun_prop)).aestronglyMeasurable
    · exact fun _ => ae_of_all _ fun _ => hC _
    · exact integrable_const _
    · exact ae_of_all _ fun _ => hF.comp (by fun_prop)
  have hJa : StronglyMeasurable[m₀] (fun ω => ∫ w, F (fun i => Z ω i * Real.exp (w i)) ∂P.map W) :=
    (hJc.measurable.comp hZ).stronglyMeasurable
  have hJbound (ω : Ω) : ‖∫ w, F (fun i => Z ω i * Real.exp (w i)) ∂P.map W‖ ≤ C := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P.map W) (ae_of_all _ fun _ => hC _)
  have hJi : Integrable (fun ω => ∫ w, F (fun i => Z ω i * Real.exp (w i)) ∂P.map W) P :=
    (integrable_const C).mono' (hJa.mono hm).aestronglyMeasurable (ae_of_all _ hJbound)
  apply (ae_eq_condExp_of_forall_setIntegral_eq hm hi
    (fun _ _ _ => hJi.integrableOn) _ hJa.aestronglyMeasurable).symm
  intro A hA _
  have hpair := map_pair_restrict_of_indep hm hZ hW hind hA
  calc
    (∫ ω in A, ∫ w, F (fun i => Z ω i * Real.exp (w i)) ∂P.map W ∂P) =
        ∫ z, ∫ w, F (fun i => z i * Real.exp (w i)) ∂P.map W ∂(P.restrict A).map Z := by
      rw [integral_map hZm.aemeasurable hJc.measurable.aestronglyMeasurable]
    _ = ∫ q, F (fun i => q.1 i * Real.exp (q.2 i)) ∂((P.restrict A).map Z).prod (P.map W) := by
      symm
      apply integral_prod
      exact (integrable_const C).mono' hFn.aestronglyMeasurable (ae_of_all _ fun _ => hC _)
    _ = ∫ ω in A, F (fun i => Z ω i * Real.exp (W ω i)) ∂P := by
      rw [← hpair, integral_map (hZm.prodMk hW).aemeasurable hFn.aestronglyMeasurable]

/-- The exact deterministic-time Markov identity of the actual signed base
geometric process, on its original Brownian filtration. -/
theorem signedBaseGeometric_markov (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (T : Time) (F : (Fin n → ℝ) → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C)
    (s : Time) (hs : s ≤ T) :
    (constructedLogBrownianMeasure n)[fun ω => F (signedBaseGeometricPath a x ω T) | signedBaseFiltration n s] =ᵐ[constructedLogBrownianMeasure n]
      fun ω => independentTransitionAction (signedScalarTransition a n) (T-s) F
        (signedBaseGeometricPath a x ω s) := by
  let P := constructedLogBrownianMeasure n
  let W (ω : ConstructedLogBrownianSpace n) := signedBaseLogFuture a n s ω (T-s)
  have hWm : Measurable W := (ContinuousMap.measurable_eval (T-s)).comp (measurable_signedBaseLogFuture a n s)
  have hWa : Indep (MeasurableSpace.comap W inferInstance) (signedBaseFiltration n s) P := by
    apply indep_of_indep_of_le_left (signedBaseLogFuture_indep a n s)
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun p : LogRowPath n => p (T-s))
      (ContinuousMap.measurable_eval (T-s)) rfl
  have h := condExp_mul_exp_of_indep ((signedBaseFiltration n).le s)
    (signedBaseGeometricPath_adapted a x s).measurable hWm hWa F hF C hC
  have he : (fun ω => F (fun i => signedBaseGeometricPath a x ω s i * Real.exp (W ω i))) =
      fun ω => F (signedBaseGeometricPath a x ω T) := by
    funext ω
    congr 1
    funext i
    rw [← signedBaseGeometricPath_restart, add_tsub_cancel_of_le hs]
  have hid := (signedBaseLogFuture_identDistrib a n s).comp (ContinuousMap.measurable_eval (T-s))
  have hwmap : P.map W = Measure.pi (fun _ : Fin n => glLogGaussianLaw (-2*a) n (2*(T-s)) 0) := by
    exact hid.map_eq.trans (signedBaseLogPath_hasLaw a n (T-s)).map_eq
  have haction (z : Fin n → ℝ) :
      (∫ w, F (fun i => z i * Real.exp (w i)) ∂P.map W) =
      independentTransitionAction (signedScalarTransition a n) (T-s) F z := by
    rw [hwmap, independentTransitionAction, ← signedScalarTransition_pi_map]
    exact (integral_map (by fun_prop : Measurable (fun w : Fin n → ℝ => fun i => z i * Real.exp (w i))).aemeasurable
      hF.measurable.aestronglyMeasurable).symm
  rw [he] at h
  simpa only [haction] using h

/-- Positive-time scalar density identification for every nonzero start. -/
theorem signedScalarTransition_density (a : ℝ) (n : ℕ) {T : Time} (hT : T ≠ 0)
    (x : ℝ) (hx : x ≠ 0) :
    signedScalarTransition a n T x =
      volume.withDensity (fun y => ENNReal.ofReal (signedDualScalarDensity a n T x y)) := by
  have hid : HasLaw id (gaussianReal (2*glLogDrift (-2*a) n*T) (2*T))
      (glLogGaussianLaw (-2*a) n (2*T) 0) := by
    refine ⟨aemeasurable_id, ?_⟩
    rw [Measure.map_id, glLogGaussianLaw]
    congr 1
    push_cast
    ring
  exact (signedDualScalar_hasLaw a n T hT x hx hid).map_eq

/-- Scalar transition densities are measurable even at the sign interface. -/
theorem measurable_signedDualScalarDensity (a : ℝ) (n : ℕ) (T : Time) (x : ℝ) :
    Measurable (signedDualScalarDensity a n T x) := by
  unfold signedDualScalarDensity
  split_ifs
  · exact (measurable_positiveLognormalDensity _ _).comp measurable_neg
  · exact measurable_positiveLognormalDensity _ _

/-- The actual signed geometric row has independent scalar terminal laws. -/
theorem signedBaseGeometric_terminal_independent (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (T : Time) :
    iIndepFun (fun i ω => signedBaseGeometricPath a x ω T i) (constructedLogBrownianMeasure n) := by
  have hl : iIndepFun (fun i ω => signedBaseLogPath a n ω T i) (constructedLogBrownianMeasure n) := by
    simpa only [signedBaseLogPath_apply, independentLogBrownian, Pi.zero_apply, zero_add] using
      independentLogBrownian_independent (constructedLogBrownianDriver_independent n)
        (-2*a) (0 : Fin n → ℝ) (2*T)
  exact hl.comp (fun i r => x i * Real.exp r) (fun _ => by fun_prop)

/-- Exact scalar marginal transition laws of the actual signed base row. -/
theorem signedBaseGeometric_terminal_map (a : ℝ) {n : ℕ} (x : Fin n → ℝ) (T : Time) (i : Fin n) :
    (constructedLogBrownianMeasure n).map (fun ω => signedBaseGeometricPath a x ω T i) =
      signedScalarTransition a n T (x i) := by
  have hl : HasLaw (fun ω => signedBaseLogPath a n ω T i)
      (glLogGaussianLaw (-2*a) n (2*T) 0) (constructedLogBrownianMeasure n) := by
    simpa only [signedBaseLogPath_apply, independentLogBrownian, Pi.zero_apply, zero_add] using
      independentLogBrownian_hasLaw (constructedLogBrownianDriver_brownian n)
        (-2*a) (0 : Fin n → ℝ) i (2*T)
  have hlm : Measurable (fun ω => signedBaseLogPath a n ω T i) :=
    (measurable_pi_apply i).comp ((ContinuousMap.measurable_eval T).comp (measurable_signedBaseLogPath a n))
  rw [signedScalarTransition, ← hl.map_eq,
    Measure.map_map (by fun_prop : Measurable (fun z : ℝ => x i * Real.exp z)) hlm]
  rfl

/-- The actual collision-killed law in (39) is the signed scalar determinant
on the strict increasing chamber. Starting signs are preserved pathwise, so
its support lies in the same sign chamber as the initial state. -/
theorem signedBaseGeometric_killed_identification (a : ℝ) {n : ℕ} {x : Fin n → ℝ}
    {ℓ : Fin (n+1)} (hx : x ∈ signedDualChamber ℓ) {T : Time} (hT : T ≠ 0) :
    (∀ᵐ y : strictChamber n ∂chamberReferenceMeasure (n := n) volume,
      0 ≤ determinantKernel (signedDualScalarDensity a n T) x y) ∧
    collisionKilledChamberLaw (constructedLogBrownianMeasure n)
      (fun t ω => signedBaseGeometricPath a x ω t) T =
      (chamberReferenceMeasure (n := n) volume).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (signedDualScalarDensity a n T) x y)) := by
  apply (killed_chamber_law_identification_of_markov (constructedLogBrownianMeasure n)
    (signedBaseFiltration n) (fun t ω => signedBaseGeometricPath a x ω t)
    (signedBaseGeometricPath_adapted a x) (fun ω => (signedBaseGeometricPath a x ω).continuous)
    (signedScalarTransition a n) T (signedScalarTransition_zero a n) x hx.1
    (ae_of_all _ (signedBaseGeometricPath_zero a x))
    (signedBaseGeometric_terminal_independent a x T) (signedBaseGeometric_terminal_map a x T)
    volume (signedDualScalarDensity a n T) (fun _ => measurable_signedDualScalarDensity a n T _)
    (fun _ _ => signedDualScalarDensity_nonneg a n T _ _)
    (fun i => signedScalarTransition_density a n hT _ (signedDualChamber_ne_zero hx i)) ?_ ?_)
  · intro f
    have hc := continuous_chamberAlternatingExtension_of_support (chamberCompactExtension f)
      (continuous_chamberCompactExtension f) (support_chamberCompactExtension f)
    have hcs := hasCompactSupport_chamberAlternatingExtension_of_support (chamberCompactExtension f)
      (hasCompactSupport_chamberCompactExtension f) (support_chamberCompactExtension f)
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc
    exact continuous_independentTransitionAction_signedScalar a n _ hc C hC
  · intro f s hs
    have hc := continuous_chamberAlternatingExtension_of_support (chamberCompactExtension f)
      (continuous_chamberCompactExtension f) (support_chamberCompactExtension f)
    have hcs := hasCompactSupport_chamberAlternatingExtension_of_support (chamberCompactExtension f)
      (hasCompactSupport_chamberCompactExtension f) (support_chamberCompactExtension f)
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc
    exact signedBaseGeometric_markov a x T _ hc C hC s hs

/-- Exact actual killed determinant law, with no additional transition or
path-law assumptions beyond the strict signed initial row. -/
theorem signedBaseGeometric_killed_chamberLaw (a : ℝ) {n : ℕ} {x : Fin n → ℝ}
    {ℓ : Fin (n+1)} (hx : x ∈ signedDualChamber ℓ) {T : Time} (hT : T ≠ 0) :
    collisionKilledChamberLaw (constructedLogBrownianMeasure n)
      (fun t ω => signedBaseGeometricPath a x ω t) T =
      (chamberReferenceMeasure (n := n) volume).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (signedDualScalarDensity a n T) x y)) :=
  (signedBaseGeometric_killed_identification a hx hT).2

/-- The signed transition determinant is nonnegative almost everywhere on
the live chamber, as a consequence of actual killed-law identification. -/
theorem ae_nonneg_signedDual_determinant (a : ℝ) {n : ℕ} {x : Fin n → ℝ}
    {ℓ : Fin (n+1)} (hx : x ∈ signedDualChamber ℓ) {T : Time} (hT : T ≠ 0) :
    ∀ᵐ y : strictChamber n ∂chamberReferenceMeasure (n := n) volume,
      0 ≤ determinantKernel (signedDualScalarDensity a n T) x y :=
  (signedBaseGeometric_killed_identification a hx hT).1

/-- Every no-collision sample stays in the original strict sign chamber
through the whole killing horizon. This explicitly preserves the full
mathematical chamber, including its prescribed sign count. -/
theorem signedBaseGeometric_mem_chamber_of_no_collision (a : ℝ) {n : ℕ}
    {x : Fin n → ℝ} {ℓ : Fin (n+1)} (hx : x ∈ signedDualChamber ℓ)
    (ω : ConstructedLogBrownianSpace n) (T : Time)
    (hno : ω ∉ collisionEvent (fun t ω => signedBaseGeometricPath a x ω t) T)
    {t : Time} (ht : t ≤ T) : signedBaseGeometricPath a x ω t ∈ signedDualChamber ℓ := by
  refine ⟨strictMono_of_no_collision (fun r => signedBaseGeometricPath a x ω r)
    (signedBaseGeometricPath a x ω).continuous ?_ t ?_, ?_, ?_⟩
  · simpa only [signedBaseGeometricPath_zero] using hx.1
  · intro r hr
    by_contra hn
    exact hno ⟨r, hr.trans ht, hn⟩
  · exact fun i hi => (signedBaseGeometricPath_neg_iff a x ω t i).mpr (hx.2.1 i hi)
  · exact fun i hi => (signedBaseGeometricPath_pos_iff a x ω t i).mpr (hx.2.2 i hi)

/-- Ambient version of the actual killed density, with the ordinary Lebesgue
reference restricted to the strict ordered chamber. -/
theorem signedBaseGeometric_killed_terminalLaw (a : ℝ) {n : ℕ} {x : Fin n → ℝ}
    {ℓ : Fin (n+1)} (hx : x ∈ signedDualChamber ℓ) {T : Time} (hT : T ≠ 0) :
    collisionKilledTerminalLaw (constructedLogBrownianMeasure n)
      (fun t ω => signedBaseGeometricPath a x ω t) T =
      (volume.restrict (strictChamber n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (signedDualScalarDensity a n T) x y)) := by
  have he := congrArg (fun ν : Measure (strictChamber n) => ν.map Subtype.val)
    (signedBaseGeometric_killed_chamberLaw a hx hT)
  have hC := (signedBaseFiltration n).le T _
    (measurableSet_collisionEvent (signedBaseFiltration n) (fun t ω => signedBaseGeometricPath a x ω t)
      (signedBaseGeometricPath_adapted a x) (fun ω => (signedBaseGeometricPath a x ω).continuous) T)
  have hXT : Measurable (fun ω => signedBaseGeometricPath a x ω T) :=
    (ContinuousMap.measurable_eval T).comp (measurable_signedBaseGeometricPath a x)
  rw [map_collisionKilledChamberLaw _ _ _ x hx.1
    (ae_of_all _ (signedBaseGeometricPath_zero a x))
    (ae_of_all _ (fun ω => (signedBaseGeometricPath a x ω).continuous)) hC hXT,
    map_chamberReference_withDensity] at he
  simpa only [volume_pi] using he

end LaguerrePolyaEvolutions
