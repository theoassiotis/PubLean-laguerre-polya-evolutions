module

public import LaguerrePolyaEvolutions.ChamberDuality
public import LaguerrePolyaEvolutions.AveragedRegularity
public import LaguerrePolyaEvolutions.BackwardItoInput
public import LaguerrePolyaEvolutions.PositiveProbeSpatialJets

/-! From the positive product local martingale (46) to the event-tested chamber
duality (41) of Assiotis–Li, arXiv:2611.08073v1. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology
open GLNSpde GLNSpde.Draft InterlacingDiffusions.Analysis

namespace LaguerrePolyaEvolutions

/-- The increasing positive chamber as a set of Euclidean argument tuples. -/
abbrev positiveProbeChamber (n : ℕ) : Set (Fin n → ℝ) :=
  {v | StrictMono v ∧ ∀ i, 0 < v i}

theorem isOpen_positiveProbeChamber (n : ℕ) : IsOpen (positiveProbeChamber n) := by
  have hm : IsOpen {v : Fin n → ℝ | StrictMono v} := by
    change IsOpen {v : Fin n → ℝ | ∀ i j, i < j → v i < v j}
    simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite (fun i : Fin n =>
      isOpen_iInter_of_finite (fun j : Fin n =>
        isOpen_iInter_of_finite (fun _ : i < j =>
          isOpen_lt (continuous_apply i) (continuous_apply j))))
  have hp : IsOpen {v : Fin n → ℝ | ∀ i, 0 < v i} := by
    simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite (fun i : Fin n =>
      isOpen_lt continuous_const (continuous_apply i))
  exact hm.inter hp

/-- The locally compensated real positive product process in (46). -/
def positiveProductResidual {Ω : Type} {n : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (s : Fin n → ℝ) (t : Time) (ω : Ω) : ℝ :=
  positiveProductProbe (X ω t) s - positiveProductProbe (X ω 0) s -
    timeIntegral (fun u => (positiveProbeOperator θ κ.kappa.re (X ω u) s).re) t

/-- The local stochastic obligation (46) on the original solution filtration. -/
def PositiveProductResidualLocalMartingale (θ : ℝ) (κ : PositiveBranch) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path EPlus), WeakSolution Subtype.val (positiveDrift θ κ) Q P F X →
    ∀ (n : ℕ), 0 < n → ∀ s : StrictPositiveIncreasing n,
      isLocalMartingale (P : Measure Ω) F (positiveProductResidual θ κ X s.1)

private theorem positiveProbeOperator_eq_ofReal {n : ℕ} (θ κ : ℝ)
    (g : EPlus) (s : Fin n → ℝ) (hpos : ∀ i, 0 < s i) :
    positiveProbeOperator θ κ g s = ((positiveProbeOperator θ κ g s).re : ℂ) := by
  have h₁ (i : Fin n) : productFirst (positiveComplexProbe g) s i =
      ((deriv (positiveProbe g) (s i) *
        ∏ j ∈ Finset.univ.erase i, positiveProbe g (s j) : ℝ) : ℂ) := by
    rw [productFirst, deriv_positiveComplexProbe_eq g (hpos i)]
    simp only [positiveComplexProbe, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  have h₂ (i : Fin n) : productSecond (positiveComplexProbe g) s i =
      ((deriv (deriv (positiveProbe g)) (s i) *
        ∏ j ∈ Finset.univ.erase i, positiveProbe g (s j) : ℝ) : ℂ) := by
    rw [productSecond, deriv₂_positiveComplexProbe_eq g (hpos i)]
    simp only [positiveComplexProbe, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  simp only [positiveProbeOperator, positiveDualFeynmanKacOperator, positiveDualGenerator,
    h₁, h₂, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Casting the positive real residual gives the complex residual used by the
generic test-event averaging theorem. -/
theorem positiveProductResidual_eq_complex {Ω : Type} {n : ℕ}
    (θ : ℝ) (κ : PositiveBranch) (X : Ω → Path EPlus) (s : Fin n → ℝ)
    (hpos : ∀ i, 0 < s i) (t : Time) (ω : Ω) :
    probeResidual X (fun g => (positiveProductProbe g s : ℂ))
      (fun g => positiveProbeOperator θ κ.kappa.re g s) t ω =
        (positiveProductResidual θ κ X s t ω : ℂ) := by
  have hg : (fun u => positiveProbeOperator θ κ.kappa.re (X ω u) s) =
      (fun u => ((positiveProbeOperator θ κ.kappa.re (X ω u) s).re : ℂ)) :=
    funext fun u => positiveProbeOperator_eq_ofReal θ κ.kappa.re (X ω u) s hpos
  unfold probeResidual positiveProductResidual
  rw [hg]
  simp only [timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg, integral_complex_ofReal,
    ← Complex.ofReal_sub]

private theorem isLocalMartingale_zero' {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) :
    isLocalMartingale P F (fun _ _ => 0) := by
  refine ⟨fun k _ => ((k : Time) : WithTop Time), (fun k => isStoppingTime_const F (k : Time)),
    Eventually.of_forall (fun _ => ⟨?_, ?_⟩), ?_⟩
  · intro i j hij
    apply WithTop.coe_le_coe.mpr
    exact_mod_cast hij
  · intro i
    apply eventually_atTop.mpr
    refine ⟨i, fun j hij => WithTop.coe_le_coe.mpr ?_⟩
    exact_mod_cast hij
  · intro _
    exact martingale_zero ℝ F P

private theorem isComplexLocalMartingale_of_positiveProductResidual
    {Ω : Type} [m : MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} {F : Filtration Time m}
    {θ : ℝ} {κ : PositiveBranch} {X : Ω → Path EPlus} {s : Fin n → ℝ}
    (hpos : ∀ i, 0 < s i) (h : isLocalMartingale P F (positiveProductResidual θ κ X s)) :
    isComplexLocalMartingale P F
      (probeResidual X (fun g => (positiveProductProbe g s : ℂ))
        (fun g => positiveProbeOperator θ κ.kappa.re g s)) := by
  have he := funext fun t => funext fun ω => positiveProductResidual_eq_complex θ κ X s hpos t ω
  rw [he]
  exact ⟨h, isLocalMartingale_zero' P F⟩

/-- The positive real profile in (48), using the original test event. -/
def positiveEventProfile {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (A : Set Ω) (X : Ω → Path EPlus) (r : Time)
    (q : ℝ) (v : Fin n → ℝ) : ℝ :=
  ∫ ω in A, positiveProductProbe (X ω (r + q.toNNReal)) v ∂P

/-- The averaged positive operator in (48), before taking its real part. -/
def positiveEventOperator {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (θ κ : ℝ) (P : Measure Ω) (A : Set Ω) (X : Ω → Path EPlus) (r : Time)
    (q : ℝ) (v : Fin n → ℝ) : ℂ :=
  ∫ ω in A, positiveProbeOperator θ κ (X ω (r + q.toNNReal)) v ∂P

private theorem continuous_fixed_argument {S D V : Type*}
    [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace V] {R : Set D}
    {G : S → D → V} (hG : Continuous (fun z : S × R => G z.1 z.2.1)) (v : R) :
    Continuous (fun g => G g v.1) := by
  let e (g : S) := (g, v)
  have he : Continuous e := continuous_id.prodMk continuous_const
  exact hG.comp he

private theorem continuousOn_fixed_argument {S D V : Type*}
    [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace V]
    {I : Set S} {R : Set D} {G : S → D → V}
    (hG : ContinuousOn (uncurry G) (I ×ˢ R)) {v : D} (hv : v ∈ R) :
    ContinuousOn (fun t => G t v) I := by
  let e (t : S) := (t, v)
  have he : Continuous e := continuous_id.prodMk continuous_const
  exact hG.comp he.continuousOn (fun _ ht => ⟨ht, hv⟩)

private theorem measurable_positiveProductProbe_joint {n : ℕ} :
    Measurable (uncurry (positiveProductProbe (n := n))) := by
  change Measurable (fun p : EPlus × (Fin n → ℝ) =>
    ∏ i, (p.1.1.1 (-((p.2 i : ℝ) : ℂ))).re⁻¹)
  apply Finset.measurable_prod
  intro i _
  have h : Continuous (fun p : EPlus × (Fin n → ℝ) =>
      (p.1.1.1 (-((p.2 i : ℝ) : ℂ))).re) :=
    Complex.continuous_re.comp (continuous_eval.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).neg))
  exact h.measurable.inv

private theorem norm_positiveEventProfile_le {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω) (X : Ω → Path EPlus) (r : Time)
    (q : ℝ) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ‖positiveEventProfile P A X r q v‖ ≤ (P.restrict A).real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := P.restrict A)
    (f := fun ω => positiveProductProbe (X ω (r + q.toNNReal)) v)
    (C := 1) (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (positiveProductProbe_nonneg _ _ hv)]
      exact positiveProductProbe_le_one _ _ hv)
  simpa only [positiveEventProfile, one_mul] using h

private theorem positiveEventProfile_backwards_fubini
    {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (s : StrictPositiveIncreasing n) (T r : Time)
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (X : Ω → Path EPlus) (hX : Measurable X) :
    (∫ p, positiveDualWeight κ.kappa.re p T * positiveEventProfile P A X r 0 (p T)
      ∂(positiveDualLaw θ s : Measure (Path (Fin n → ℝ)))) =
      ∫ ω in A, positiveDualAction θ κ s T (X ω r) ∂P := by
  have hXr : Measurable (fun ω => X ω r) := (ContinuousMap.measurable_eval r).comp hX
  have hw : Measurable (fun p : Path (Fin n → ℝ) => positiveDualWeight κ.kappa.re p T) :=
    ((continuous_positiveDualWeight κ.kappa.re).comp (continuous_id.prodMk continuous_const)).measurable
  have hbound : ∀ᵐ p ∂(positiveDualLaw θ s : Measure (Path (Fin n → ℝ))), ∀ g : EPlus,
      ‖positiveDualWeight κ.kappa.re p T * positiveProductProbe g (p T)‖ ≤ 1 := by
    filter_upwards [positiveDualLaw_strict θ s,
      positiveDualLaw_weight_le_one θ s (positiveBranch_kappa_re_nonneg κ)] with p hp hw g
    have hpos : ∀ i, 0 ≤ p T i := fun i => ((hp T).2 i).le
    rw [norm_mul, Real.norm_of_nonneg (positiveDualWeight_pos κ.kappa.re p T).le,
      Real.norm_of_nonneg (positiveProductProbe_nonneg g (p T) hpos)]
    simpa only [one_mul] using mul_le_mul (hw T) (positiveProductProbe_le_one g (p T) hpos)
      (positiveProductProbe_nonneg g (p T) hpos) zero_le_one
  have h := setIntegral_dual_expectation P
    (positiveDualLaw θ s : Measure (Path (Fin n → ℝ))) A hXr (ContinuousMap.measurable_eval T)
    hw measurable_positiveProductProbe_joint hbound
  simpa only [positiveEventProfile, Real.toNNReal_zero, add_zero, positiveDualAction,
    mul_comm (positiveDualWeight κ.kappa.re _ _)] using h

/-- The backward positive Itô theorem and product-space Fubini give (41) from
the interior averaged jets and their forward equation. -/
theorem setIntegral_positiveChamber_of_averagedJets
    {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (s : StrictPositiveIncreasing n) {r t : Time} (hrt : r ≤ t)
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (X : Ω → Path EPlus) (hX : Measurable X)
    (J : C12JetsOn (Ioo (0 : ℝ) ((t - r : Time) : ℝ) ×ˢ positiveProbeChamber n)
      (positiveEventProfile P A X r))
    (hU : ContinuousOn (uncurry (positiveEventProfile P A X r))
      (Icc (0 : ℝ) ((t - r : Time) : ℝ) ×ˢ positiveProbeChamber n))
    (hPDE : ∀ q v, q ∈ Ioo (0 : ℝ) ((t - r : Time) : ℝ) → v ∈ positiveProbeChamber n →
      J.time q v = positiveDualRealGenerator θ v (fun i => J.partial i q v)
        (fun i => J.secondPartial i i q v) +
        positiveDualPotential κ.kappa.re v * positiveEventProfile P A X r q v) :
    (∫ ω in A, positiveProductProbe (X ω t) s.1 ∂P) =
      ∫ ω in A, positiveDualAction θ κ s (t - r) (X ω r) ∂P := by
  by_cases he : r = t
  · subst t
    simp only [tsub_self, positiveDualAction_zero]
  have hT : (0 : Time) < t - r := tsub_pos_of_lt (lt_of_le_of_ne hrt he)
  have h := (positiveDualLaw_backward_to_endpoints θ κ.kappa.re
    (positiveBranch_kappa_re_nonneg κ) s (t - r) hT (isOpen_positiveProbeChamber n) J hU
    (fun q v _ hv => norm_positiveEventProfile_le P A X r q v (fun i => (hv.2 i).le))
    hPDE ((positiveDualLaw_strict θ s).mono fun _ hp v _ => hp v)).2
  have ht : r + (t - r) = t := add_tsub_cancel_of_le hrt
  rw [show (∫ ω in A, positiveProductProbe (X ω t) s.1 ∂P) =
    positiveEventProfile P A X r ((t - r : Time) : ℝ) s.1 by
      simp only [positiveEventProfile, Real.toNNReal_coe, ht], ← h]
  exact positiveEventProfile_backwards_fubini θ κ s (t - r) r P A X hX

section Averaging

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V]

/-- A jointly continuous state observation with state-independent bounds on compact
subchambers has a jointly continuous test-event average. -/
private theorem continuousOn_positiveChamberAverage
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω) (X : Ω → Path EPlus) (hX : Measurable X)
    (r T : Time) (G : EPlus → (Fin n → ℝ) → V)
    (hG : Continuous (fun z : EPlus × positiveProbeChamber n => G z.1 z.2.1))
    (hbound : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ positiveProbeChamber n →
      ∃ C : ℝ, ∀ g v, v ∈ K → ‖G g v‖ ≤ C) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) =>
      ∫ ω in A, G (X ω (r + p.1.toNNReal)) p.2 ∂P)
      (Icc (0 : ℝ) (T : ℝ) ×ˢ positiveProbeChamber n) := by
  apply continuousOn_of_locally_continuousOn
  intro p hp
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.mp (isOpen_positiveProbeChamber n) p.2 hp.2
  let K := Metric.closedBall p.2 (ε / 2)
  have hKR : K ⊆ positiveProbeChamber n :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεK
  obtain ⟨C, hC⟩ := hbound K (isCompact_closedBall _ _) hKR
  have hG' : ContinuousOn (uncurry G) ((univ : Set EPlus) ×ˢ K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hG.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun x => hKR x.2.2)))
  have havg := continuousOn_averagedObservation (P := P.restrict A) hX hG' r T
    (integrable_const C) (Eventually.of_forall fun ω q _ v hv => hC (X ω (r + q)) v hv)
  refine ⟨Prod.snd ⁻¹' Metric.ball p.2 (ε / 2), Metric.isOpen_ball.preimage continuous_snd,
    Metric.mem_ball_self (half_pos hε), ?_⟩
  exact havg.comp ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun q hq => ⟨⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hq.1.1.2⟩,
      Metric.ball_subset_closedBall hq.2⟩)

end Averaging

theorem continuousOn_positiveEventProfile {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω) (X : Ω → Path EPlus) (hX : Measurable X)
    (r T : Time) :
    ContinuousOn (uncurry (positiveEventProfile (n := n) P A X r))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ positiveProbeChamber n) :=
  continuousOn_positiveChamberAverage P A X hX r T positiveProductProbe
    (Complex.continuous_re.comp (continuous_positiveProductProbe_complex_joint (fun _ hv => hv.2)))
    (fun K _ hK => ⟨1, fun g v hv => by
      have hpos : ∀ i, 0 ≤ v i := fun i => ((hK hv).2 i).le
      rw [Real.norm_of_nonneg (positiveProductProbe_nonneg g v hpos)]
      exact positiveProductProbe_le_one g v hpos⟩)

theorem continuousOn_positiveEventOperator {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (θ κ : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (X : Ω → Path EPlus) (hX : Measurable X) (r T : Time) :
    ContinuousOn (uncurry (positiveEventOperator (n := n) θ κ P A X r))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ positiveProbeChamber n) :=
  continuousOn_positiveChamberAverage P A X hX r T (positiveProbeOperator θ κ)
    (continuous_positiveProbeOperator_joint θ κ (fun _ hv => hv.1.injective) (fun _ hv => hv.2))
    (fun _ hK hKR => by
      obtain ⟨C, _, hC⟩ := exists_bound_positiveProbeOperator θ κ hK
        (fun _ hv => (hKR hv).1.injective) (fun _ hv => (hKR hv).2)
      exact ⟨C, hC⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Equation (48) on the original past event, derived from (46) and the uniform
operator estimate. The complex form is convenient for the supplied local martingale. -/
theorem positiveEventProfile_intervalIdentity {θ : ℝ} {κ : PositiveBranch}
    (hLM : PositiveProductResidualLocalMartingale θ κ)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path EPlus) (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    {n : ℕ} (hn : 0 < n) (v : StrictPositiveIncreasing n) (r : Time)
    {A : Set Ω} (hA : MeasurableSet[F r] A) {q : ℝ} (hq : 0 ≤ q) :
    (positiveEventProfile (P : Measure Ω) A X r q v.1 : ℂ) =
      (positiveEventProfile (P : Measure Ω) A X r 0 v.1 : ℂ) +
        ∫ u in (0 : ℝ)..q, positiveEventOperator θ κ.kappa.re (P : Measure Ω) A X r u v.1 := by
  let H (g : EPlus) : ℂ := positiveProductProbe g v.1
  let G (g : EPlus) : ℂ := positiveProbeOperator θ κ.kappa.re g v.1
  let C := positiveCoefficientEnvelope θ κ.kappa.re v.1
  have hpos : ∀ i, 0 ≤ v.1 i := fun i => (v.2.2 i).le
  have hH : Continuous H :=
    Complex.continuous_ofReal.comp (continuous_positiveProductProbe v.1 hpos)
  have hGc := continuous_positiveProbeOperator_joint θ κ.kappa.re
    (D := positiveProbeChamber n) (fun _ hs => hs.1.injective) (fun _ hs => hs.2)
  have hG : Continuous G := continuous_fixed_argument hGc (⟨v.1, v.2⟩ : positiveProbeChamber n)
  have hHbd (g : EPlus) : ‖H g‖ ≤ 1 := by
    change ‖(positiveProductProbe g v.1 : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (positiveProductProbe_nonneg g v.1 hpos)]
    exact positiveProductProbe_le_one g v.1 hpos
  have hGbd (g : EPlus) : ‖G g‖ ≤ C :=
    norm_positiveProbeOperator_le θ κ.kappa.re g v.1 v.2.2
  have hXa (t : Time) : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := EPlus)]
    exact hX.2.2.1 t
  have hZ : isComplexLocalMartingale (P : Measure Ω) F (probeResidual X H G) :=
    isComplexLocalMartingale_of_positiveProductResidual v.2.2 (hLM P F X hX n hn v)
  have hC : IntegrableOn (fun _ : Ω => C) univ (P : Measure Ω) := (integrable_const C).integrableOn
  have hCb : ∀ᵐ ω ∂(P : Measure Ω).restrict univ,
      ∀ t ≤ r + q.toNNReal, ‖G (X ω t)‖ ≤ C :=
    Eventually.of_forall fun ω t _ => hGbd (X ω t)
  have heq := setIntegral_probe_evolution (P := (P : Measure Ω)) (F := F) (X := X)
    (H := H) (G := G) (B := univ) (D := fun _ => C)
    hX.2.1 hXa hH hG hHbd hZ (show r ≤ r + q.toNNReal from le_add_of_nonneg_right bot_le)
    hA (MeasurableSet.univ : MeasurableSet[F 0] univ) hC hCb
  let f (u : ℝ) := ∫ ω in A, G (X ω u.toNNReal) ∂(P : Measure Ω)
  have hshift :
      (∫ u in (r : ℝ)..((r + q.toNNReal : Time) : ℝ), f u) =
        ∫ u in (0 : ℝ)..q, positiveEventOperator θ κ.kappa.re (P : Measure Ω) A X r u v.1 := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hq]
    calc
      _ = ∫ u in (0 : ℝ)..q, f ((r : ℝ) + u) := by
        simpa only [add_zero, add_comm q] using
          (intervalIntegral.integral_comp_add_left (a := 0) (b := q) f (r : ℝ)).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hq] at hu
        simp only [f, G, positiveEventOperator, Real.toNNReal_add r.coe_nonneg hu.1,
          Real.toNNReal_coe]
  change (∫ ω in A ∩ univ, H (X ω (r + q.toNNReal)) ∂(P : Measure Ω)) =
    (∫ ω in A ∩ univ, H (X ω r) ∂(P : Measure Ω)) +
      ∫ u in (r : ℝ)..((r + q.toNNReal : Time) : ℝ),
        ∫ ω in A ∩ univ, G (X ω u.toNNReal) ∂(P : Measure Ω) at heq
  simp only [inter_univ] at heq
  change _ = _ + (∫ u in (r : ℝ)..((r + q.toNNReal : Time) : ℝ), f u) at heq
  rw [hshift] at heq
  simpa only [H, integral_complex_ofReal, positiveEventProfile, Real.toNNReal_zero, add_zero] using heq

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The real time derivative in (49) follows on the open time strip from (48). -/
theorem hasDerivAt_positiveEventProfile {θ : ℝ} {κ : PositiveBranch}
    (hLM : PositiveProductResidualLocalMartingale θ κ)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path EPlus) (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    {n : ℕ} (hn : 0 < n) (v : StrictPositiveIncreasing n) (r T : Time)
    {A : Set Ω} (hA : MeasurableSet[F r] A) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (T : ℝ)) :
    HasDerivAt (fun u => positiveEventProfile (P : Measure Ω) A X r u v.1)
      (positiveEventOperator θ κ.kappa.re (P : Measure Ω) A X r q v.1).re q := by
  have hc : ContinuousOn (fun u => positiveEventOperator θ κ.kappa.re (P : Measure Ω) A X r u v.1)
      (Icc (0 : ℝ) (T : ℝ)) :=
    continuousOn_fixed_argument
      (continuousOn_positiveEventOperator θ κ.kappa.re (P : Measure Ω) A X hX.2.1 r T) v.2
  have hd := hasDerivAt_of_averagedIntervalIdentity hq.1 hq.2 hc
    (fun u hu => positiveEventProfile_intervalIdentity hLM P F X hX hn v r hA hu.1)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hd)

section SpatialAverages

/-- The averaged real first jet of the product probe. -/
def positiveEventGradient {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (A : Set Ω) (X : Ω → Path EPlus) (r : Time)
    (q : ℝ) (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∫ ω in A, positiveProbeGradient (X ω (r + q.toNNReal)) v ∂P

/-- The averaged real second jet of the product probe. -/
def positiveEventHessian {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (A : Set Ω) (X : Ω → Path EPlus) (r : Time)
    (q : ℝ) (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
  ∫ ω in A, positiveProbeHessian (X ω (r + q.toNNReal)) v ∂P

private theorem continuousOn_positiveEventGradient {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (X : Ω → Path EPlus) (hX : Measurable X) (r T : Time) :
    ContinuousOn (uncurry (positiveEventGradient (n := n) P A X r))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ positiveProbeChamber n) :=
  continuousOn_positiveChamberAverage P A X hX r T positiveProbeGradient
    (continuous_positiveProbeGradient_joint (fun _ hv => hv.2))
    (fun _ hK hKR => by
      obtain ⟨C, _, hC⟩ := exists_bound_positiveProbeSpatialJets hK (fun _ hv => (hKR hv).2)
      exact ⟨C, fun g v hv => (hC g v hv).1⟩)

private theorem continuousOn_positiveEventHessian {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (X : Ω → Path EPlus) (hX : Measurable X) (r T : Time) :
    ContinuousOn (uncurry (positiveEventHessian (n := n) P A X r))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ positiveProbeChamber n) :=
  continuousOn_positiveChamberAverage P A X hX r T positiveProbeHessian
    (continuous_positiveProbeHessian_joint (fun _ hv => hv.2))
    (fun _ hK hKR => by
      obtain ⟨C, _, hC⟩ := exists_bound_positiveProbeSpatialJets hK (fun _ hv => (hKR hv).2)
      exact ⟨C, fun g v hv => (hC g v hv).2⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem hasSpatialJets_positiveEventProfile {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (X : Ω → Path EPlus) (hX : Measurable X) (r : Time) (q : ℝ)
    {v : Fin n → ℝ} (hv : v ∈ positiveProbeChamber n) :
    HasFDerivAt (positiveEventProfile P A X r q) (positiveEventGradient P A X r q v) v ∧
      HasFDerivAt (positiveEventGradient P A X r q) (positiveEventHessian P A X r q v) v := by
  classical
  let Y (ω : Ω) := X ω (r + q.toNNReal)
  have hY : Measurable Y := (ContinuousMap.measurable_eval _).comp hX
  let μ := P.restrict A
  let H (y : Fin n → ℝ) (ω : Ω) := positiveProductProbe (Y ω) y
  let G (y : Fin n → ℝ) (ω : Ω) :=
    if y ∈ positiveProbeChamber n then positiveProbeGradient (Y ω) y else 0
  let J (y : Fin n → ℝ) (ω : Ω) := positiveProbeHessian (Y ω) y
  obtain ⟨ε, hε, hεR⟩ := Metric.isOpen_iff.mp (isOpen_positiveProbeChamber n) v hv
  let K := Metric.closedBall v (ε / 2)
  have hKR : K ⊆ positiveProbeChamber n :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεR
  have hKn : K ∈ 𝓝 v := Metric.closedBall_mem_nhds _ (half_pos hε)
  obtain ⟨C, _, hC⟩ := exists_bound_positiveProbeSpatialJets (K := K) (isCompact_closedBall _ _)
    (fun _ hy => (hKR hy).2)
  have hHm (y : Fin n → ℝ) : AEStronglyMeasurable (H y) μ :=
    (measurable_positiveProductProbe_joint.comp (hY.prodMk measurable_const)).aestronglyMeasurable
  have hGm (y : Fin n → ℝ) : AEStronglyMeasurable (G y) μ := by
    by_cases hy : y ∈ positiveProbeChamber n
    · let y' : positiveProbeChamber n := ⟨y, hy⟩
      have hm := (continuous_positiveProbeGradient_joint (D := positiveProbeChamber n)
        (fun _ hz => hz.2)).measurable.comp (hY.prodMk (measurable_const (a := y')))
      rw [show G y = (fun ω => positiveProbeGradient (Y ω) y) from funext fun _ => ite_eq_left hy]
      exact hm.aestronglyMeasurable
    · simpa only [G, ite_eq_right hy] using
        (aestronglyMeasurable_const (b := (0 : (Fin n → ℝ) →L[ℝ] ℝ)))
  have hJm : AEStronglyMeasurable (J v) μ := by
    let v' : positiveProbeChamber n := ⟨v, hv⟩
    exact ((continuous_positiveProbeHessian_joint (D := positiveProbeChamber n)
      (fun _ hz => hz.2)).measurable.comp
      (hY.prodMk (measurable_const (a := v')))).aestronglyMeasurable
  have hHi : Integrable (H v) μ := Integrable.of_bound (hHm v) 1
    (Eventually.of_forall fun ω => by
      have hpos : ∀ i, 0 ≤ v i := fun i => (hv.2 i).le
      rw [Real.norm_of_nonneg (positiveProductProbe_nonneg _ _ hpos)]
      exact positiveProductProbe_le_one _ _ hpos)
  have hnorm : ∀ᵐ ω ∂μ, ∀ y ∈ K, ‖G y ω‖ ≤ C ∧ ‖J y ω‖ ≤ C :=
    Eventually.of_forall fun ω y hy => by
      simpa only [G, ite_eq_left (hKR hy), J] using hC (Y ω) y hy
  have hderiv : ∀ᵐ ω ∂μ, ∀ y ∈ K,
      HasFDerivAt (fun w => H w ω) (G y ω) y ∧
        HasFDerivAt (fun w => G w ω) (J y ω) y := by
    refine Eventually.of_forall fun ω y hy => ⟨?_, ?_⟩
    · simpa only [G, ite_eq_left (hKR hy)] using hasFDerivAt_positiveProductProbe (Y ω) y (hKR hy).2
    · refine (hasFDerivAt_positiveProbeGradient (Y ω) y (hKR hy).2).congr_of_eventuallyEq ?_
      have hyn : ∀ᶠ w in 𝓝 y, w ∈ positiveProbeChamber n :=
        (isOpen_positiveProbeChamber n).mem_nhds (hKR hy)
      exact hyn.mono fun _ hw => ite_eq_left hw
  obtain ⟨hfirst, hsecond⟩ := hasSpatialJets_average_of_envelope hKn hHm hGm hJm hHi
    (integrable_const C) hnorm hderiv
  refine ⟨?_, hsecond.congr_of_eventuallyEq ?_⟩
  · have hGv : G v = (fun ω => positiveProbeGradient (Y ω) v) :=
      funext fun _ => ite_eq_left hv
    have hHavg : (fun y => ∫ ω, H y ω ∂μ) = positiveEventProfile P A X r q := rfl
    rw [hGv, hHavg] at hfirst
    exact hfirst
  · have hvn : ∀ᶠ y in 𝓝 v, y ∈ positiveProbeChamber n :=
      (isOpen_positiveProbeChamber n).mem_nhds hv
    exact hvn.mono fun y hy => by simp only [G, ite_eq_left hy, positiveEventGradient, Y, μ]

private theorem positiveProbeOperator_re_eq_real {n : ℕ} (θ κ : ℝ)
    (g : EPlus) (v : Fin n → ℝ) (hv : v ∈ positiveProbeChamber n) :
    (positiveProbeOperator θ κ g v).re =
      positiveDualRealGenerator θ v (fun i => positiveProbeGradient g v (Pi.single i 1))
        (fun i => positiveProbeHessian g v (Pi.single i 1) (Pi.single i 1)) +
        positiveDualPotential κ v * positiveProductProbe g v := by
  simp only [positiveProbeOperator, positiveDualFeynmanKacOperator, positiveDualGenerator,
    positiveDualRealGenerator, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, positiveProbeGradient_coordinate_eq_re g v hv.2,
    positiveProbeHessian_diagonal_eq_re g v hv.2]

private theorem integrable_positiveObservation
    {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {n : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → EPlus} (hY : Measurable Y)
    (v : positiveProbeChamber n) (G : EPlus → (Fin n → ℝ) → V)
    (hG : Continuous (fun p : EPlus × positiveProbeChamber n => G p.1 p.2.1))
    (C : ℝ) (hC : ∀ g, ‖G g v.1‖ ≤ C) :
    Integrable (fun ω => G (Y ω) v.1) μ :=
  Integrable.of_bound (hG.measurable.comp (hY.prodMk measurable_const)).aestronglyMeasurable
    C (Eventually.of_forall fun ω => hC (Y ω))

set_option maxSynthPendingDepth 4 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Integrating the product operator gives the positive generator and potential
applied to the averaged value and genuine averaged spatial jets. -/
theorem positiveEventOperator_re_eq_real {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (θ κ : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (X : Ω → Path EPlus) (hX : Measurable X) (r : Time) (q : ℝ)
    {v : Fin n → ℝ} (hv : v ∈ positiveProbeChamber n) :
    (positiveEventOperator θ κ P A X r q v).re =
      positiveDualRealGenerator θ v (fun i => positiveEventGradient P A X r q v (Pi.single i 1))
        (fun i => positiveEventHessian P A X r q v (Pi.single i 1) (Pi.single i 1)) +
        positiveDualPotential κ v * positiveEventProfile P A X r q v := by
  let μ := P.restrict A
  let Y (ω : Ω) := X ω (r + q.toNNReal)
  have hY : Measurable Y := (ContinuousMap.measurable_eval _).comp hX
  let v' : positiveProbeChamber n := ⟨v, hv⟩
  have hO : Integrable (fun ω => positiveProbeOperator θ κ (Y ω) v) μ :=
    integrable_positiveObservation hY v' (positiveProbeOperator θ κ)
      (continuous_positiveProbeOperator_joint θ κ (fun _ hs => hs.1.injective) (fun _ hs => hs.2))
      (positiveCoefficientEnvelope θ κ v) (fun g => norm_positiveProbeOperator_le θ κ g v hv.2)
  have h₀ : Integrable (fun ω => positiveProductProbe (Y ω) v) μ :=
    integrable_positiveObservation hY v' positiveProductProbe
      (Complex.continuous_re.comp (continuous_positiveProductProbe_complex_joint (fun _ hs => hs.2)))
      1 (fun g => by
        have hpos : ∀ i, 0 ≤ v i := fun i => (hv.2 i).le
        rw [Real.norm_of_nonneg (positiveProductProbe_nonneg g v hpos)]
        exact positiveProductProbe_le_one g v hpos)
  have h₁ : Integrable (fun ω => positiveProbeGradient (Y ω) v) μ :=
    integrable_positiveObservation hY v' positiveProbeGradient
      (continuous_positiveProbeGradient_joint (fun _ hs => hs.2))
      (positiveSpatialFirstEnvelope v) (fun g => norm_positiveProbeGradient_le g v hv.2)
  have h₂ : Integrable (fun ω => positiveProbeHessian (Y ω) v) μ :=
    integrable_positiveObservation hY v' positiveProbeHessian
      (continuous_positiveProbeHessian_joint (fun _ hs => hs.2))
      (positiveSpatialSecondEnvelope v) (fun g => norm_positiveProbeHessian_le g v hv.2)
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  let D (i : Fin n) (ω : Ω) := positiveProbeGradient (Y ω) v (e i)
  let L (i : Fin n) (ω : Ω) := positiveProbeHessian (Y ω) v (e i) (e i)
  have hDi (i) : Integrable (D i) μ := (ContinuousLinearMap.apply ℝ ℝ (e i)).integrable_comp h₁
  have hLi' (i) : Integrable (fun ω => positiveProbeHessian (Y ω) v (e i)) μ :=
    (ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] ℝ) (e i)).integrable_comp h₂
  have hLi (i) : Integrable (L i) μ := (ContinuousLinearMap.apply ℝ ℝ (e i)).integrable_comp (hLi' i)
  let b (i : Fin n) (ω : Ω) :=
    v i ^ 2 / 2 * L i ω + glFiniteDrift θ v i * D i ω
  have hbi (i) : Integrable (b i) μ :=
    ((hLi i).const_mul _).add ((hDi i).const_mul _)
  have hb : Integrable (fun ω => ∑ i, b i ω) μ := integrable_finsetSum Finset.univ fun i _ => hbi i
  let c := positiveDualPotential κ v
  have hsplit :
      (∫ ω, (positiveProbeOperator θ κ (Y ω) v).re ∂μ) =
        ∫ ω, (∑ i, b i ω) + c * positiveProductProbe (Y ω) v ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => positiveProbeOperator_re_eq_real θ κ (Y ω) v hv
  have hRe : (∫ ω, positiveProbeOperator θ κ (Y ω) v ∂μ).re =
      ∫ ω, (positiveProbeOperator θ κ (Y ω) v).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hO).symm
  change (∫ ω, positiveProbeOperator θ κ (Y ω) v ∂μ).re =
    positiveDualRealGenerator θ v
      (fun i => (∫ ω, positiveProbeGradient (Y ω) v ∂μ) (e i))
      (fun i => (∫ ω, positiveProbeHessian (Y ω) v ∂μ) (e i) (e i)) +
      c * (∫ ω, positiveProductProbe (Y ω) v ∂μ)
  rw [hRe, hsplit, integral_add hb (h₀.const_mul c),
    integral_finsetSum Finset.univ (fun i _ => hbi i), integral_const_mul]
  congr 1
  unfold positiveDualRealGenerator
  apply Finset.sum_congr rfl
  intro i _
  change (∫ ω, b i ω ∂μ) =
    v i ^ 2 / 2 * ((∫ ω, positiveProbeHessian (Y ω) v ∂μ) (e i)) (e i) +
      glFiniteDrift θ v i * (∫ ω, positiveProbeGradient (Y ω) v ∂μ) (e i)
  rw [ContinuousLinearMap.integral_apply h₁ (e i), ContinuousLinearMap.integral_apply h₂ (e i),
    ContinuousLinearMap.integral_apply (hLi' i) (e i)]
  change (∫ ω, v i ^ 2 / 2 * L i ω + glFiniteDrift θ v i * D i ω ∂μ) =
    v i ^ 2 / 2 * (∫ ω, L i ω ∂μ) + glFiniteDrift θ v i * (∫ ω, D i ω ∂μ)
  rw [integral_add ((hLi i).const_mul _) ((hDi i).const_mul _), integral_const_mul, integral_const_mul]

/-- The averaged profile has the full C¹,² jets needed by the interior backward rule. -/
private def positiveEventJets {θ : ℝ} {κ : PositiveBranch}
    (hLM : PositiveProductResidualLocalMartingale θ κ)
    {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path EPlus) (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    {n : ℕ} (hn : 0 < n) (r T : Time) {A : Set Ω} (hA : MeasurableSet[F r] A) :
    C12JetsOn (Ioo (0 : ℝ) (T : ℝ) ×ˢ positiveProbeChamber n)
      (positiveEventProfile (P : Measure Ω) A X r) where
  time q v := (positiveEventOperator θ κ.kappa.re (P : Measure Ω) A X r q v).re
  space := positiveEventGradient (P : Measure Ω) A X r
  hessian := positiveEventHessian (P : Measure Ω) A X r
  continuous_value :=
    (continuousOn_positiveEventProfile (P : Measure Ω) A X hX.2.1 r T).mono
      (prod_mono_left Ioo_subset_Icc_self)
  continuous_time := Complex.continuous_re.comp_continuousOn
    ((continuousOn_positiveEventOperator θ κ.kappa.re (P : Measure Ω) A X hX.2.1 r T).mono
      (prod_mono_left Ioo_subset_Icc_self))
  continuous_space :=
    (continuousOn_positiveEventGradient (P : Measure Ω) A X hX.2.1 r T).mono
      (prod_mono_left Ioo_subset_Icc_self)
  continuous_hessian :=
    (continuousOn_positiveEventHessian (P : Measure Ω) A X hX.2.1 r T).mono
      (prod_mono_left Ioo_subset_Icc_self)
  hasDerivAt_time _ v h :=
    hasDerivAt_positiveEventProfile hLM P F X hX hn ⟨v, h.2⟩ r T hA h.1
  hasFDerivAt_space q _ h :=
    (hasSpatialJets_positiveEventProfile (P : Measure Ω) A X hX.2.1 r q h.2).1
  hasFDerivAt_hessian q _ h :=
    (hasSpatialJets_positiveEventProfile (P : Measure Ω) A X hX.2.1 r q h.2).2

end SpatialAverages

/-- Proposition 3.3 in the positive chamber follows from the product local
martingale (46) on the same original filtration. -/
theorem positiveChamberDuality_of_productResidualLocalMartingale {θ : ℝ} {κ : PositiveBranch}
    (hLM : PositiveProductResidualLocalMartingale θ κ) : PositiveChamberDuality θ κ := by
  intro Ω m P F X hX n hn s r t hrt A hA
  let J := positiveEventJets hLM P F X hX hn r (t - r) hA
  apply setIntegral_positiveChamber_of_averagedJets θ κ s hrt (P : Measure Ω) A X hX.2.1 J
  · exact continuousOn_positiveEventProfile (P : Measure Ω) A X hX.2.1 r (t - r)
  · intro q v _ hv
    exact positiveEventOperator_re_eq_real θ κ.kappa.re (P : Measure Ω) A X hX.2.1 r q hv

end LaguerrePolyaEvolutions
