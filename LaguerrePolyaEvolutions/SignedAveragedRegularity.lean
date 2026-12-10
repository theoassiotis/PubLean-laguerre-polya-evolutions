module

public import LaguerrePolyaEvolutions.ChamberDuality
public import LaguerrePolyaEvolutions.AveragedRegularity
public import LaguerrePolyaEvolutions.SignedProbeSpatialJets
public import InterlacingDiffusions.Analysis.C12LocalJets

/-! The original-event signed averaged profile (48), its moment-controlled spatial jets,
and its forward equation (49). No signed backward identity is assumed. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology
open GLNSpde GLNSpde.Draft InterlacingDiffusions.Analysis
namespace LaguerrePolyaEvolutions

/-- An integrable horizon envelope, retained on the exact initial cutoff event. -/
structure SignedHorizonSizeEnvelope {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Set Ω) (X : Ω → Path E) (H : Time) where
  bound : Ω → ℝ
  integrable : IntegrableOn bound B P
  le_bound : ∀ᵐ ω ∂P.restrict B, ∀ s ≤ H, 1 + signedSize (X ω s) ≤ bound ω

/-- The signed product residual (46), in the original filtration. -/
def signedProductResidual {Ω : Type} {n : ℕ} (a b : ℝ) (X : Ω → Path E) (v : Fin n → ℝ) :=
  probeResidual X (fun g => signedProductProbe g v) (fun g => signedProbeOperator a b g v)

/-- The named local stochastic obligation; the averaging results below do not assume duality. -/
def SignedProductResidualLocalMartingale (a b : ℝ) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E), WeakSolution Subtype.val (signedDrift a b) QHP P F X →
    ∀ (n : ℕ), 0 < n → ∀ (ℓ : Fin (n + 1)) (v : Fin n → ℝ), v ∈ signedDualChamber ℓ →
      isComplexLocalMartingale (P : Measure Ω) F (signedProductResidual a b X v)

def signedEventProfile {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (A : Set Ω) (X : Ω → Path E) (r : Time) (q : ℝ) (v : Fin n → ℝ) : ℂ :=
  ∫ ω in A, signedProductProbe (X ω (r + q.toNNReal)) v ∂P

def signedEventOperator {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (a b : ℝ) (P : Measure Ω) (A : Set Ω) (X : Ω → Path E) (r : Time)
    (q : ℝ) (v : Fin n → ℝ) : ℂ :=
  ∫ ω in A, signedProbeOperator a b (X ω (r + q.toNNReal)) v ∂P

def signedEventGradient {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (A : Set Ω) (X : Ω → Path E) (r : Time)
    (q : ℝ) (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  ∫ ω in A, signedProbeGradient (X ω (r + q.toNNReal)) v ∂P

def signedEventHessian {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (A : Set Ω) (X : Ω → Path E) (r : Time)
    (q : ℝ) (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℂ) :=
  ∫ ω in A, signedProbeHessian (X ω (r + q.toNNReal)) v ∂P

section Averaging
variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V]

private theorem continuousOn_signedChamberAverage
    (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) (X : Ω → Path E) (hX : Measurable X)
    (r T : Time) (ℓ : Fin (n + 1)) (env : SignedHorizonSizeEnvelope P B X (r + T))
    (G : E → (Fin n → ℝ) → V)
    (hG : Continuous (fun z : E × signedDualChamber ℓ => G z.1 z.2.1))
    (hbound : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ signedDualChamber ℓ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g v, v ∈ K → ‖G g v‖ ≤ C * (1 + signedSize g)) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) =>
      ∫ ω in A ∩ B, G (X ω (r + p.1.toNNReal)) p.2 ∂P)
      (Icc (0 : ℝ) (T : ℝ) ×ˢ signedDualChamber ℓ) := by
  apply continuousOn_of_locally_continuousOn
  intro p hp
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.mp (isOpen_signedDualChamber ℓ) p.2 hp.2
  let K := Metric.closedBall p.2 (ε / 2)
  have hKR : K ⊆ signedDualChamber ℓ :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεK
  obtain ⟨C, hC0, hC⟩ := hbound K (isCompact_closedBall _ _) hKR
  have hG' : ContinuousOn (uncurry G) ((univ : Set E) ×ˢ K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hG.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun x => hKR x.2.2)))
  have henv : Integrable env.bound (P.restrict (A ∩ B)) :=
    (show Integrable env.bound (P.restrict B) from env.integrable).mono_measure
      (Measure.restrict_mono_set P inter_subset_right)
  have hbd : ∀ᵐ ω ∂P.restrict (A ∩ B), ∀ q ≤ T, ∀ v ∈ K,
      ‖G (X ω (r + q)) v‖ ≤ C * env.bound ω := by
    filter_upwards [ae_mono (Measure.restrict_mono_set P inter_subset_right) env.le_bound] with ω hω q hq v hv
    exact (hC _ v hv).trans (mul_le_mul_of_nonneg_left (hω _ (add_le_add le_rfl hq)) hC0)
  have havg := continuousOn_averagedObservation (P := P.restrict (A ∩ B)) hX hG' r T
    (henv.const_mul C) hbd
  refine ⟨Prod.snd ⁻¹' Metric.ball p.2 (ε / 2), Metric.isOpen_ball.preimage continuous_snd,
    Metric.mem_ball_self (half_pos hε), ?_⟩
  exact havg.comp ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun q hq => ⟨⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hq.1.1.2⟩,
      Metric.ball_subset_closedBall hq.2⟩)

private theorem restrict_signedJoint {W : Type*} [TopologicalSpace W]
    {G : E → (Fin n → ℝ) → W} (hG : Continuous (uncurry G)) (ℓ : Fin (n + 1)) :
    Continuous (fun p : E × signedDualChamber ℓ => G p.1 p.2.1) :=
  hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end Averaging

/-- Continuity of the signed profile on the closed time strip, with the exact cutoff. -/
theorem continuousOn_signedEventProfile {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) (X : Ω → Path E) (hX : Measurable X)
    (r T : Time) (ℓ : Fin (n + 1)) (env : SignedHorizonSizeEnvelope P B X (r + T)) :
    ContinuousOn (uncurry (signedEventProfile (n := n) P (A ∩ B) X r))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ signedDualChamber ℓ) := by
  apply continuousOn_signedChamberAverage P A B X hX r T ℓ env signedProductProbe
    (restrict_signedJoint continuous_signedProductProbe_joint ℓ)
  intro K _ _
  refine ⟨1, zero_le_one, fun g v _ => ?_⟩
  simpa only [one_mul] using (norm_signedProductProbe_le_one g v).trans (by linarith [signedSize_nonneg g])

/-- The generator average is jointly continuous under the horizon size envelope. -/
theorem continuousOn_signedEventOperator {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (a b : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) (X : Ω → Path E) (hX : Measurable X)
    (r T : Time) (ℓ : Fin (n + 1)) (env : SignedHorizonSizeEnvelope P B X (r + T)) :
    ContinuousOn (uncurry (signedEventOperator (n := n) a b P (A ∩ B) X r))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ signedDualChamber ℓ) :=
  continuousOn_signedChamberAverage P A B X hX r T ℓ env (signedProbeOperator a b)
    (continuous_signedProbeOperator_joint a b (fun _ hv => hv.1.injective))
    (fun _ hK hKR => exists_bound_signedProbeOperator a b hK (fun _ hv => (hKR hv).1.injective))

/-- The averaged gradient is jointly continuous in the actual operator norm. -/
theorem continuousOn_signedEventGradient {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) (X : Ω → Path E) (hX : Measurable X)
    (r T : Time) (ℓ : Fin (n + 1)) (env : SignedHorizonSizeEnvelope P B X (r + T)) :
    ContinuousOn (uncurry (signedEventGradient (n := n) P (A ∩ B) X r))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ signedDualChamber ℓ) :=
  continuousOn_signedChamberAverage P A B X hX r T ℓ env signedProbeGradient
    (restrict_signedJoint continuous_signedProbeGradient_joint ℓ)
    (fun K _ _ => by
      obtain ⟨C, hC, hb⟩ := exists_bound_signedProbeSpatialJets K
      exact ⟨C, hC, fun g v hv => (hb g v hv).1⟩)

/-- The averaged Hessian is jointly continuous in the actual operator norm. -/
theorem continuousOn_signedEventHessian {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) (X : Ω → Path E) (hX : Measurable X)
    (r T : Time) (ℓ : Fin (n + 1)) (env : SignedHorizonSizeEnvelope P B X (r + T)) :
    ContinuousOn (uncurry (signedEventHessian (n := n) P (A ∩ B) X r))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ signedDualChamber ℓ) :=
  continuousOn_signedChamberAverage P A B X hX r T ℓ env signedProbeHessian
    (restrict_signedJoint continuous_signedProbeHessian_joint ℓ)
    (fun K _ _ => by
      obtain ⟨C, hC, hb⟩ := exists_bound_signedProbeSpatialJets K
      exact ⟨C, hC, fun g v hv => (hb g v hv).2⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Both actual spatial Fréchet derivatives pass through the cutoff expectation. -/
theorem hasSpatialJets_signedEventProfile {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) (X : Ω → Path E) (hX : Measurable X)
    (r T : Time) (env : SignedHorizonSizeEnvelope P B X (r + T))
    (q : ℝ) (hq : q ≤ (T : ℝ)) (v : Fin n → ℝ) :
    HasFDerivAt (signedEventProfile P (A ∩ B) X r q) (signedEventGradient P (A ∩ B) X r q v) v ∧
      HasFDerivAt (signedEventGradient P (A ∩ B) X r q) (signedEventHessian P (A ∩ B) X r q v) v := by
  let Y (ω : Ω) := X ω (r + q.toNNReal)
  have hY : Measurable Y := (ContinuousMap.measurable_eval _).comp hX
  let μ := P.restrict (A ∩ B)
  have henv : Integrable env.bound μ :=
    (show Integrable env.bound (P.restrict B) from env.integrable).mono_measure
      (Measure.restrict_mono_set P inter_subset_right)
  have hsize : ∀ᵐ ω ∂μ, 1 + signedSize (Y ω) ≤ env.bound ω := by
    filter_upwards [ae_mono (Measure.restrict_mono_set P inter_subset_right) env.le_bound] with ω hω
    exact hω _ (add_le_add le_rfl (Real.toNNReal_le_iff_le_coe.mpr hq))
  let H (y : Fin n → ℝ) (ω : Ω) := signedProductProbe (Y ω) y
  let G (y : Fin n → ℝ) (ω : Ω) := signedProbeGradient (Y ω) y
  let J (y : Fin n → ℝ) (ω : Ω) := signedProbeHessian (Y ω) y
  have hHm (y : Fin n → ℝ) : AEStronglyMeasurable (H y) μ :=
    (continuous_signedProductProbe_joint.measurable.comp (hY.prodMk measurable_const)).aestronglyMeasurable
  have hGm (y : Fin n → ℝ) : AEStronglyMeasurable (G y) μ :=
    (continuous_signedProbeGradient_joint.measurable.comp (hY.prodMk measurable_const)).aestronglyMeasurable
  have hJm : AEStronglyMeasurable (J v) μ :=
    (continuous_signedProbeHessian_joint.measurable.comp (hY.prodMk measurable_const)).aestronglyMeasurable
  have hHi : Integrable (H v) μ := Integrable.of_bound (hHm v) 1
    (Eventually.of_forall fun ω => norm_signedProductProbe_le_one (Y ω) v)
  obtain ⟨C, hC, hCb⟩ := exists_bound_signedProbeSpatialJets (univ : Set (Fin n → ℝ))
  have hb : ∀ᵐ ω ∂μ, ∀ y ∈ (univ : Set (Fin n → ℝ)),
      ‖G y ω‖ ≤ C * env.bound ω ∧ ‖J y ω‖ ≤ C * env.bound ω := by
    filter_upwards [hsize] with ω hω y _
    exact ⟨((hCb (Y ω) y (mem_univ y)).1).trans (mul_le_mul_of_nonneg_left hω hC),
      ((hCb (Y ω) y (mem_univ y)).2).trans (mul_le_mul_of_nonneg_left hω hC)⟩
  exact hasSpatialJets_average_of_envelope (s := univ) (x := v) Filter.univ_mem hHm hGm hJm hHi
    (henv.const_mul C) hb (Eventually.of_forall fun ω y _ =>
      ⟨hasFDerivAt_signedProductProbe (Y ω) y, hasFDerivAt_signedProbeGradient (Y ω) y⟩)

private theorem signed_continuous_fixed_argument {S D V : Type*}
    [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace V] {R : Set D}
    {G : S → D → V} (hG : Continuous (fun z : S × R => G z.1 z.2.1)) (v : R) :
    Continuous (fun g => G g v.1) :=
  hG.comp (continuous_id.prodMk continuous_const)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Equation (48), retaining both the original past event and the original initial cutoff. -/
theorem signedEventProfile_intervalIdentity {a b : ℝ}
    (hLM : SignedProductResidualLocalMartingale a b)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E) (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {n : ℕ} (hn : 0 < n) (ℓ : Fin (n + 1)) (v : Fin n → ℝ) (hv : v ∈ signedDualChamber ℓ)
    (r T : Time) {A B : Set Ω} (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    (env : SignedHorizonSizeEnvelope (P : Measure Ω) B X (r + T))
    {q : ℝ} (hq : 0 ≤ q) (hqT : q ≤ (T : ℝ)) :
    signedEventProfile (P : Measure Ω) (A ∩ B) X r q v =
      signedEventProfile (P : Measure Ω) (A ∩ B) X r 0 v +
        ∫ u in (0 : ℝ)..q, signedEventOperator a b (P : Measure Ω) (A ∩ B) X r u v := by
  let H (g : E) := signedProductProbe g v
  let G (g : E) := signedProbeOperator a b g v
  let C := signedCoefficientEnvelope a b v
  have hC : 0 ≤ C := by
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (abs_nonneg _)
    · exact norm_nonneg _
  have hG : Continuous G := signed_continuous_fixed_argument
    (continuous_signedProbeOperator_joint a b (D := signedDualChamber ℓ) (fun _ hz => hz.1.injective)) ⟨v, hv⟩
  have hXa (t : Time) : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX.2.2.1 t
  have hbound : ∀ᵐ ω ∂(P : Measure Ω).restrict B,
      ∀ s ≤ r + q.toNNReal, ‖G (X ω s)‖ ≤ C * env.bound ω := by
    filter_upwards [env.le_bound] with ω hω s hs
    exact (norm_signedProbeOperator_le a b (X ω s) v).trans
      (mul_le_mul_of_nonneg_left (hω s (hs.trans
        (add_le_add le_rfl (Real.toNNReal_le_iff_le_coe.mpr hqT)))) hC)
  have heq := setIntegral_probe_evolution (P := (P : Measure Ω)) (F := F) (X := X)
    (H := H) (G := G) hX.2.1 hXa (continuous_signedProductProbe v) hG
    (fun g => norm_signedProductProbe_le_one g v) (hLM P F X hX n hn ℓ v hv)
    (show r ≤ r + q.toNNReal from le_add_of_nonneg_right bot_le) hA hB
    (env.integrable.const_mul C) hbound
  let f (u : ℝ) := ∫ ω in A ∩ B, G (X ω u.toNNReal) ∂(P : Measure Ω)
  have hshift :
      (∫ u in (r : ℝ)..((r + q.toNNReal : Time) : ℝ), f u) =
        ∫ u in (0 : ℝ)..q, signedEventOperator a b (P : Measure Ω) (A ∩ B) X r u v := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hq]
    calc
      _ = ∫ u in (0 : ℝ)..q, f ((r : ℝ) + u) := by
        simpa only [add_zero, add_comm q] using
          (intervalIntegral.integral_comp_add_left (a := 0) (b := q) f (r : ℝ)).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hq] at hu
        simp only [f, G, signedEventOperator, Real.toNNReal_add r.coe_nonneg hu.1,
          Real.toNNReal_coe]
  change (∫ ω in A ∩ B, H (X ω (r + q.toNNReal)) ∂(P : Measure Ω)) =
    (∫ ω in A ∩ B, H (X ω r) ∂(P : Measure Ω)) +
      ∫ u in (r : ℝ)..((r + q.toNNReal : Time) : ℝ),
        ∫ ω in A ∩ B, G (X ω u.toNNReal) ∂(P : Measure Ω) at heq
  change _ = _ + (∫ u in (r : ℝ)..((r + q.toNNReal : Time) : ℝ), f u) at heq
  rw [hshift] at heq
  simpa only [H, signedEventProfile, Real.toNNReal_zero, add_zero] using heq

private theorem signed_continuousOn_fixed_argument {S D V : Type*}
    [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace V]
    {I : Set S} {R : Set D} {G : S → D → V}
    (hG : ContinuousOn (uncurry G) (I ×ˢ R)) {v : D} (hv : v ∈ R) :
    ContinuousOn (fun t => G t v) I :=
  hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hv⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The actual complex time derivative in (49). -/
theorem hasDerivAt_signedEventProfile {a b : ℝ}
    (hLM : SignedProductResidualLocalMartingale a b)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E) (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {n : ℕ} (hn : 0 < n) (ℓ : Fin (n + 1)) (v : Fin n → ℝ) (hv : v ∈ signedDualChamber ℓ)
    (r T : Time) {A B : Set Ω} (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    (env : SignedHorizonSizeEnvelope (P : Measure Ω) B X (r + T))
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (T : ℝ)) :
    HasDerivAt (fun u => signedEventProfile (P : Measure Ω) (A ∩ B) X r u v)
      (signedEventOperator a b (P : Measure Ω) (A ∩ B) X r q v) q := by
  have hc : ContinuousOn (fun u => signedEventOperator a b (P : Measure Ω) (A ∩ B) X r u v)
      (Icc (0 : ℝ) (T : ℝ)) :=
    signed_continuousOn_fixed_argument
      (continuousOn_signedEventOperator a b (P : Measure Ω) A B X hX.2.1 r T ℓ env) hv
  exact hasDerivAt_of_averagedIntervalIdentity hq.1 hq.2 hc
    (fun u hu => signedEventProfile_intervalIdentity hLM P F X hX hn ℓ v hv r T hA hB env hu.1 hu.2)

set_option maxSynthPendingDepth 4 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The exact signed generator and potential commute with the cutoff expectation. -/
theorem signedEventOperator_eq_spatialJets {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (a b : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) (X : Ω → Path E) (hX : Measurable X)
    (r T : Time) (env : SignedHorizonSizeEnvelope P B X (r + T))
    (q : ℝ) (hq : q ≤ (T : ℝ)) (v : Fin n → ℝ) :
    signedEventOperator a b P (A ∩ B) X r q v =
      signedDualGenerator a v
        (fun i => signedEventGradient P (A ∩ B) X r q v (Pi.single i 1))
        (fun i => signedEventHessian P (A ∩ B) X r q v (Pi.single i 1) (Pi.single i 1)) +
      signedDualPotential b v * signedEventProfile P (A ∩ B) X r q v := by
  let μ := P.restrict (A ∩ B)
  let Y (ω : Ω) := X ω (r + q.toNNReal)
  have hY : Measurable Y := (ContinuousMap.measurable_eval _).comp hX
  have henv : Integrable env.bound μ :=
    (show Integrable env.bound (P.restrict B) from env.integrable).mono_measure
      (Measure.restrict_mono_set P inter_subset_right)
  have hsize : ∀ᵐ ω ∂μ, 1 + signedSize (Y ω) ≤ env.bound ω := by
    filter_upwards [ae_mono (Measure.restrict_mono_set P inter_subset_right) env.le_bound] with ω hω
    exact hω _ (add_le_add le_rfl (Real.toNNReal_le_iff_le_coe.mpr hq))
  obtain ⟨C, hC, hCb⟩ := exists_bound_signedProbeSpatialJets (univ : Set (Fin n → ℝ))
  have h₀ : Integrable (fun ω => signedProductProbe (Y ω) v) μ :=
    Integrable.of_bound (continuous_signedProductProbe_joint.measurable.comp
      (hY.prodMk measurable_const)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_signedProductProbe_le_one (Y ω) v)
  have h₁ : Integrable (fun ω => signedProbeGradient (Y ω) v) μ :=
    (henv.const_mul C).mono' (continuous_signedProbeGradient_joint.measurable.comp
      (hY.prodMk measurable_const)).aestronglyMeasurable
      (hsize.mono fun ω hω => ((hCb (Y ω) v (mem_univ v)).1).trans
        (mul_le_mul_of_nonneg_left hω hC))
  have h₂ : Integrable (fun ω => signedProbeHessian (Y ω) v) μ :=
    (henv.const_mul C).mono' (continuous_signedProbeHessian_joint.measurable.comp
      (hY.prodMk measurable_const)).aestronglyMeasurable
      (hsize.mono fun ω hω => ((hCb (Y ω) v (mem_univ v)).2).trans
        (mul_le_mul_of_nonneg_left hω hC))
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  let D (i : Fin n) (ω : Ω) := signedProbeGradient (Y ω) v (e i)
  let L (i : Fin n) (ω : Ω) := signedProbeHessian (Y ω) v (e i) (e i)
  have hDi (i) : Integrable (D i) μ := (ContinuousLinearMap.apply ℝ ℂ (e i)).integrable_comp h₁
  have hLi' (i) : Integrable (fun ω => signedProbeHessian (Y ω) v (e i)) μ :=
    (ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℂ) (e i)).integrable_comp h₂
  have hLi (i) : Integrable (L i) μ := (ContinuousLinearMap.apply ℝ ℂ (e i)).integrable_comp (hLi' i)
  let c (i : Fin n) (ω : Ω) :=
    ((v i ^ 2 : ℝ) : ℂ) * L i ω + (signedDualDrift a v i : ℂ) * D i ω
  have hci (i) : Integrable (c i) μ := ((hLi i).const_mul _).add ((hDi i).const_mul _)
  have hc : Integrable (fun ω => ∑ i, c i ω) μ := integrable_finsetSum Finset.univ fun i _ => hci i
  change (∫ ω, signedProbeOperator a b (Y ω) v ∂μ) =
    signedDualGenerator a v
      (fun i => (∫ ω, signedProbeGradient (Y ω) v ∂μ) (e i))
      (fun i => (∫ ω, signedProbeHessian (Y ω) v ∂μ) (e i) (e i)) +
      signedDualPotential b v * (∫ ω, signedProductProbe (Y ω) v ∂μ)
  simp_rw [signedProbeOperator_eq_spatialJets]
  change (∫ ω, (∑ i, c i ω) + signedDualPotential b v * signedProductProbe (Y ω) v ∂μ) = _
  rw [integral_add hc (h₀.const_mul _), integral_finsetSum Finset.univ (fun i _ => hci i), integral_const_mul]
  congr 1
  unfold signedDualGenerator
  apply Finset.sum_congr rfl
  intro i _
  change (∫ ω, c i ω ∂μ) =
    ((v i ^ 2 : ℝ) : ℂ) * ((∫ ω, signedProbeHessian (Y ω) v ∂μ) (e i)) (e i) +
      (signedDualDrift a v i : ℂ) * (∫ ω, signedProbeGradient (Y ω) v ∂μ) (e i)
  rw [ContinuousLinearMap.integral_apply h₁ (e i), ContinuousLinearMap.integral_apply h₂ (e i),
    ContinuousLinearMap.integral_apply (hLi' i) (e i)]
  change (∫ ω, ((v i ^ 2 : ℝ) : ℂ) * L i ω + (signedDualDrift a v i : ℂ) * D i ω ∂μ) =
    ((v i ^ 2 : ℝ) : ℂ) * (∫ ω, L i ω ∂μ) +
      (signedDualDrift a v i : ℂ) * (∫ ω, D i ω ∂μ)
  rw [integral_add ((hLi i).const_mul _) ((hDi i).const_mul _), integral_const_mul, integral_const_mul]

set_option maxSynthPendingDepth 4 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Any real-linear component of the signed averaged profile has genuine C¹,² jets. -/
def signedEventComponentJets {a b : ℝ}
    (hLM : SignedProductResidualLocalMartingale a b)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E) (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {n : ℕ} (hn : 0 < n) (ℓ : Fin (n + 1)) (r T : Time)
    {A B : Set Ω} (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    (env : SignedHorizonSizeEnvelope (P : Measure Ω) B X (r + T)) (L : ℂ →L[ℝ] ℝ) :
    C12JetsOn (Ioo (0 : ℝ) (T : ℝ) ×ˢ signedDualChamber ℓ)
      (fun q v => L (signedEventProfile (P : Measure Ω) (A ∩ B) X r q v)) where
  time q v := L (signedEventOperator a b (P : Measure Ω) (A ∩ B) X r q v)
  space q v := (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ℂ ℝ L)
    (signedEventGradient (P : Measure Ω) (A ∩ B) X r q v)
  hessian q v := (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) →L[ℝ] ℂ)
    ((Fin n → ℝ) →L[ℝ] ℝ) (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ℂ ℝ L))
      (signedEventHessian (P : Measure Ω) (A ∩ B) X r q v)
  continuous_value := L.continuous.comp_continuousOn
    ((continuousOn_signedEventProfile (P : Measure Ω) A B X hX.2.1 r T ℓ env).mono
      (prod_mono_left Ioo_subset_Icc_self))
  continuous_time := L.continuous.comp_continuousOn
    ((continuousOn_signedEventOperator a b (P : Measure Ω) A B X hX.2.1 r T ℓ env).mono
      (prod_mono_left Ioo_subset_Icc_self))
  continuous_space := (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ℂ ℝ L).continuous.comp_continuousOn
    ((continuousOn_signedEventGradient (P : Measure Ω) A B X hX.2.1 r T ℓ env).mono
      (prod_mono_left Ioo_subset_Icc_self))
  continuous_hessian := (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) →L[ℝ] ℂ)
    ((Fin n → ℝ) →L[ℝ] ℝ) (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ℂ ℝ L)).continuous.comp_continuousOn
    ((continuousOn_signedEventHessian (P : Measure Ω) A B X hX.2.1 r T ℓ env).mono
      (prod_mono_left Ioo_subset_Icc_self))
  hasDerivAt_time q v h := L.hasFDerivAt.comp_hasDerivAt q
    (hasDerivAt_signedEventProfile hLM P F X hX hn ℓ v h.2 r T hA hB env h.1)
  hasFDerivAt_space q v h := L.hasFDerivAt.comp v
    (hasSpatialJets_signedEventProfile (P : Measure Ω) A B X hX.2.1 r T env q h.1.2.le v).1
  hasFDerivAt_hessian q v h :=
    (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ℂ ℝ L).hasFDerivAt.comp v
      (hasSpatialJets_signedEventProfile (P : Measure Ω) A B X hX.2.1 r T env q h.1.2.le v).2

/-- Real-part C¹,² jets, for the real backward Itô rule. -/
def signedEventRealJets {a b : ℝ}
    (hLM : SignedProductResidualLocalMartingale a b)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E) (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {n : ℕ} (hn : 0 < n) (ℓ : Fin (n + 1)) (r T : Time)
    {A B : Set Ω} (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    (env : SignedHorizonSizeEnvelope (P : Measure Ω) B X (r + T)) :=
  signedEventComponentJets hLM P F X hX hn ℓ r T hA hB env Complex.reCLM

/-- Imaginary-part C¹,² jets, for the real backward Itô rule. -/
def signedEventImagJets {a b : ℝ}
    (hLM : SignedProductResidualLocalMartingale a b)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E) (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {n : ℕ} (hn : 0 < n) (ℓ : Fin (n + 1)) (r T : Time)
    {A B : Set Ω} (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    (env : SignedHorizonSizeEnvelope (P : Measure Ω) B X (r + T)) :=
  signedEventComponentJets hLM P F X hX hn ℓ r T hA hB env Complex.imCLM

/-- The bounded signed observation retains the mass of its test event as a uniform bound. -/
theorem norm_signedEventProfile_le {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω) (X : Ω → Path E) (r : Time)
    (q : ℝ) (v : Fin n → ℝ) :
    ‖signedEventProfile P A X r q v‖ ≤ (P.restrict A).real univ := by
  simpa only [signedEventProfile, one_mul] using norm_integral_le_of_norm_le_const
    (μ := P.restrict A) (f := fun ω => signedProductProbe (X ω (r + q.toNNReal)) v)
    (C := 1) (Eventually.of_forall fun ω => norm_signedProductProbe_le_one _ _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The real and imaginary C¹,² jets recombine into the exact complex equation (49). -/
theorem signedEventJets_forwardEquation {a b : ℝ}
    (hLM : SignedProductResidualLocalMartingale a b)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E) (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {n : ℕ} (hn : 0 < n) (ℓ : Fin (n + 1)) (r T : Time)
    {A B : Set Ω} (hA : MeasurableSet[F r] A) (hB : MeasurableSet[F 0] B)
    (env : SignedHorizonSizeEnvelope (P : Measure Ω) B X (r + T))
    (q : ℝ) (hq : q ≤ (T : ℝ)) (v : Fin n → ℝ) :
    let Jr := signedEventRealJets hLM P F X hX hn ℓ r T hA hB env
    let Ji := signedEventImagJets hLM P F X hX hn ℓ r T hA hB env
    (⟨Jr.time q v, Ji.time q v⟩ : ℂ) =
      signedDualGenerator a v
        (fun i => ⟨Jr.partial i q v, Ji.partial i q v⟩)
        (fun i => ⟨Jr.secondPartial i i q v, Ji.secondPartial i i q v⟩) +
      signedDualPotential b v * signedEventProfile (P : Measure Ω) (A ∩ B) X r q v := by
  change signedEventOperator a b (P : Measure Ω) (A ∩ B) X r q v =
    signedDualGenerator a v
      (fun i => signedEventGradient (P : Measure Ω) (A ∩ B) X r q v (Pi.single i 1))
      (fun i => signedEventHessian (P : Measure Ω) (A ∩ B) X r q v (Pi.single i 1) (Pi.single i 1)) +
      signedDualPotential b v * signedEventProfile (P : Measure Ω) (A ∩ B) X r q v
  exact signedEventOperator_eq_spatialJets a b (P : Measure Ω) A B X hX.2.1 r T env q hq v

end LaguerrePolyaEvolutions
