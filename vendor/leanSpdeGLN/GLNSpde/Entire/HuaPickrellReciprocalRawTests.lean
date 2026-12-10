import GLNSpde.Entire.HuaPickrellReciprocalResidual
import ISDE.Finite.ContinuousClosedExitMartingale
import ISDE.Probability.GoodHittingLevels

/-! Canonical raw-filtration martingale tests survive the relative null
augmentation used for the reciprocal-zero drivers. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

/-- Martingale identities are preserved by adjoining ambient measurable
null events to each past. The original probability space is unchanged. -/
theorem martingale_relativeFiltration {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration Time mΩ)
    {M : Process Ω ℝ} (hM : Martingale M F P) :
    Martingale M (relativeFiltration P F) P := by
  apply ISDE.Finite.martingale_of_setIntegral_eq (relativeFiltration P F) M
    (MatrixBougerol.RelativeNullAugmentation.stronglyAdapted_mono P F M hM.stronglyAdapted) hM.integrable
  intro s t hst A hA
  obtain ⟨_, B, hB, hEq⟩ := (measurableSet_relativeCompletion_iff P (F s) A).mp hA
  rw [setIntegral_congr_set hEq, setIntegral_congr_set hEq]
  exact (hM.setIntegral_eq hst hB).symm

/-- The same localizing sequence remains valid in the relative null
augmentation. -/
theorem isLocalMartingale_relativeFiltration {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration Time mΩ)
    {M : Process Ω ℝ} (hM : isLocalMartingale P F M) :
    isLocalMartingale P (relativeFiltration P F) M := by
  obtain ⟨τ, hτ, hEx, hTest⟩ := hM
  exact ⟨τ, fun k t => le_relativeFiltration P F t _ (hτ k t), hEx,
    fun k => martingale_relativeFiltration F (hTest k)⟩

/-- The canonical raw-filtration tests pass directly to the weak equation
(70) of arXiv:2605.06429v1. -/
theorem huaPickrellReciprocalPreExcessWeakEquation_of_rawLocalTests (s : ℂ)
    (μ : PathLaw (LP (1/2))) (hAss : assumption17 μ)
    (hLocal : ∀ i, isLocalMartingale μ.toMeasure pathFiltration (huaPickrellPreExcessResidual s i))
    (hComp : ∀ i j, isLocalMartingale μ.toMeasure pathFiltration
      (fun t p => huaPickrellPreExcessResidual s i t p * huaPickrellPreExcessResidual s j t p -
        huaPickrellReciprocalBracket i j t p)) :
    huaPickrellReciprocalPreExcessWeakEquation s μ :=
  huaPickrellReciprocalPreExcessWeakEquation_of_canonicalLocalTests s μ hAss
    (fun i => isLocalMartingale_relativeFiltration pathFiltration (hLocal i))
    (fun i j => isLocalMartingale_relativeFiltration pathFiltration (hComp i j))

/-- Set-integral tests in the raw past give actual localized martingales
for an indistinguishable stopped continuous version in the augmented
past. This permits the raw tested observables to be arbitrary on null sets. -/
theorem isLocalMartingale_relativeFiltration_of_rawStoppedPastTests
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time mΩ) (X : Process Ω ℝ) (R : ℕ → Process Ω ℝ)
    (τ : ℕ → Ω → Time)
    (hτ : ∀ n, IsStoppingTime F (fun w => (τ n w : WithTop Time)))
    (hEx : ∀ᵐ w ∂P, Monotone (fun n => τ n w) ∧ Tendsto (fun n => τ n w) atTop atTop)
    (hXa : StronglyAdapted (relativeFiltration P F) X) (hXc : ∀ w, Continuous (fun t => X t w))
    (hAgree : ∀ᵐ w ∂P, ∀ n t, R n t w = X (min t (τ n w)) w)
    (hInt : ∀ n t, Integrable (R n t) P)
    (hTest : ∀ n a b, a ≤ b → ∀ A : Set Ω, MeasurableSet[F a] A →
      (∫ w in A, R n b w ∂P) = ∫ w in A, R n a w ∂P) :
    isLocalMartingale P (relativeFiltration P F) X := by
  let σ (n : ℕ) (w : Ω) : WithTop Time := τ n w
  have hσ (n : ℕ) : IsStoppingTime (relativeFiltration P F) (σ n) :=
    fun t => le_relativeFiltration P F t _ (hτ n t)
  have hσEx : ∀ᵐ w ∂P, Monotone (fun n => σ n w) ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, ((k : Time) : WithTop Time) ≤ σ n w := by
    filter_upwards [hEx] with w hw
    exact ⟨fun _ _ h => WithTop.coe_le_coe.mpr (hw.1 h), fun k =>
      ((tendsto_atTop.mp hw.2) (k : Time)).mono fun _ hk => WithTop.coe_le_coe.mpr hk⟩
  refine ⟨σ, hσ, hσEx, fun n => ?_⟩
  let Y := stoppedProcess X (σ n)
  have hY (t : Time) : R n t =ᵐ[P] Y t := by
    filter_upwards [hAgree] with w hw
    exact (hw n t).trans ((ISDE.stoppedProcess_coeTime_apply X (τ n) t w).symm)
  apply ISDE.Finite.martingale_of_setIntegral_eq (relativeFiltration P F) Y
    (hXa.stoppedProcess hXc (hσ n)) (fun t => (hInt n t).congr (hY t))
  intro a b hab A hA
  obtain ⟨_, B, hB, hAB⟩ := (measurableSet_relativeCompletion_iff P (F a) A).mp hA
  rw [setIntegral_congr_set hAB, setIntegral_congr_set hAB]
  calc
    (∫ w in B, Y b w ∂P) = ∫ w in B, R n b w ∂P :=
      integral_congr_ae (ae_restrict_of_ae (hY b).symm)
    _ = ∫ w in B, R n a w ∂P := hTest n a b hab B hB
    _ = ∫ w in B, Y a w ∂P := integral_congr_ae (ae_restrict_of_ae (hY a))

/-- Increasing caps and decreasing lower levels make downward exit
clocks increasing. -/
theorem monotone_cappedDownwardHitTime (T : ℕ → Time) (d : ℕ → ℝ)
    (hT : Monotone T) (hd : Antitone d) (p : Path ℝ) :
    Monotone (fun n => ISDE.cappedDownwardHitTime (T n) (d n) p) := by
  intro m n hmn
  apply (ISDE.antitone_cappedDownwardHitTime (T m) p (hd hmn)).trans
  change ISDE.cappedDownwardHitTime (T m) (d n) p ≤ ISDE.cappedDownwardHitTime (T n) (d n) p
  rw [ISDE.cappedDownwardHitTime_prefix _ _ (hT hmn)]
  exact min_le_right _ _

/-- Along any everywhere-positive continuous sensor, downward exit
clocks with unbounded caps and levels vanishing toward zero exhaust time. -/
theorem tendsto_cappedDownwardHitTime_atTop_of_pos (T : ℕ → Time) (d : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) (hd : Tendsto d atTop (𝓝 0))
    (p : Path ℝ) (hp : ∀ t, 0 < p t) :
    Tendsto (fun n => ISDE.cappedDownwardHitTime (T n) (d n) p) atTop atTop := by
  rw [tendsto_atTop]
  intro L
  obtain ⟨u, _, hMin⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) L)).exists_isMinOn
    ⟨0, le_rfl, bot_le⟩ p.continuous.continuousOn
  filter_upwards [hd.eventually (Iio_mem_nhds (hp u)), (tendsto_atTop.mp hT (L + 1))] with n hn hCap
  have hlt : L < T n := (lt_add_one L).trans_le hCap
  by_contra! h
  obtain ⟨v, hv, hvHit⟩ := (ISDE.cappedDownwardHitTime_le_iff (T n) (d n) p hlt).mp h.le
  exact (not_lt_of_ge ((hMin ⟨zero_le, hv⟩).trans hvHit)) hn

/-- The actual (70) weak equation follows from raw stopped scalar and
compensated-product tests. Each pair can use its own exhausting clock;
the ordinary drift integral and continuous versions come from Assumption 1.7. -/
theorem huaPickrellReciprocalPreExcessWeakEquation_of_rawStoppedPastTests (s : ℂ)
    (μ : PathLaw (LP (1/2))) (hAss : assumption17 μ)
    (τ : ZeroIndex → ZeroIndex → ℕ → Path (LP (1/2)) → Time)
    (R : ZeroIndex → ℕ → Process (Path (LP (1/2))) ℝ)
    (C : ZeroIndex → ZeroIndex → ℕ → Process (Path (LP (1/2))) ℝ)
    (hτ : ∀ i j n, IsStoppingTime pathFiltration (fun p => (τ i j n p : WithTop Time)))
    (hEx : ∀ i j, ∀ᵐ p ∂μ.toMeasure, Monotone (fun n => τ i j n p) ∧
      Tendsto (fun n => τ i j n p) atTop atTop)
    (hR : ∀ᵐ p ∂μ.toMeasure, ∀ i n t, R i n t p =
      huaPickrellPreExcessResidual s i (min t (τ i i n p)) p)
    (hC : ∀ᵐ p ∂μ.toMeasure, ∀ i j n t, C i j n t p =
      huaPickrellPreExcessResidual s i (min t (τ i j n p)) p *
        huaPickrellPreExcessResidual s j (min t (τ i j n p)) p -
        huaPickrellReciprocalBracket i j (min t (τ i j n p)) p)
    (hRi : ∀ i n t, Integrable (R i n t) μ.toMeasure)
    (hCi : ∀ i j n t, Integrable (C i j n t) μ.toMeasure)
    (hRt : ∀ i n a b, a ≤ b → ∀ A : Set (Path (LP (1/2))), MeasurableSet[pathFiltration a] A →
      (∫ p in A, R i n b p ∂μ.toMeasure) = ∫ p in A, R i n a p ∂μ.toMeasure)
    (hCt : ∀ i j n a b, a ≤ b → ∀ A : Set (Path (LP (1/2))), MeasurableSet[pathFiltration a] A →
      (∫ p in A, C i j n b p ∂μ.toMeasure) = ∫ p in A, C i j n a p ∂μ.toMeasure) :
    huaPickrellReciprocalPreExcessWeakEquation s μ := by
  obtain ⟨J, hJa, hEq⟩ := exists_huaPickrellPreExcessResidualVersion s μ hAss
  apply huaPickrellReciprocalPreExcessWeakEquation_of_localTests s μ hAss J hJa
    (huaPickrellPreExcessDrift_ae_intervalIntegrable s μ hAss)
    (hEq.mono fun _ h i t => (h i t).2)
  · intro i
    apply isLocalMartingale_relativeFiltration_of_rawStoppedPastTests pathFiltration _ (R i) (τ i i)
      (hτ i i) (hEx i i) (hJa i) (fun p => (J i p).continuous) _ (hRi i) (hRt i)
    filter_upwards [hR, hEq] with p hr he n t
    exact (hr i n t).trans (he i _).1.symm
  · intro i j
    apply isLocalMartingale_relativeFiltration_of_rawStoppedPastTests pathFiltration _ (C i j) (τ i j)
      (hτ i j) (hEx i j) _ _ _ (hCi i j) (hCt i j)
    · exact (((hJa i).mul (hJa j)).sub
        (MatrixBougerol.RelativeNullAugmentation.stronglyAdapted_mono μ.toMeasure pathFiltration _
          (stronglyAdapted_huaPickrellReciprocalBracket i j)))
    · exact fun p => ((J i p).continuous.mul (J j p).continuous).sub
        (continuous_huaPickrellReciprocalBracket i j p)
    · filter_upwards [hC, hEq] with p hc he n t
      rw [hc i j n t, (he i _).1, (he j _).1]
      rfl

end GLNSpde
