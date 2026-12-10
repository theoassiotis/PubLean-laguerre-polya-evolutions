module

public import LaguerrePolyaEvolutions.SignedTraceSquareMartingale

/-! Initial-cutoff and stopping-time glue for the trace-square residual.
These checked lemmas handle arbitrary finite initial coordinates without an
initial moment hypothesis. They do not assert that all masked stopped
trace-square martingales have already been constructed. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft
open scoped NNReal

namespace LaguerrePolyaEvolutions

/-- Paste a finite-initial-data localization with time zero outside its initial event. -/
def initialMaskStop {Ω : Type} (A : Set Ω) (ρ : Ω → WithTop Time) (ω : Ω) : WithTop Time :=
  by classical exact if ω ∈ A then ρ ω else 0

lemma initialMaskStop_isStoppingTime {Ω : Type} [m : MeasurableSpace Ω]
    {F : Filtration Time m} {A : Set Ω} (hA : MeasurableSet[F 0] A)
    {ρ : Ω → WithTop Time} (hρ : IsStoppingTime F ρ) : IsStoppingTime F (initialMaskStop A ρ) := by
  classical
  intro t
  have he : {ω | initialMaskStop A ρ ω ≤ t} = (A ∩ {ω | ρ ω ≤ t}) ∪ Aᶜ := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [initialMaskStop, hω]
    exact bot_le
  rw [he]
  exact (((F.mono bot_le) _ hA).inter (hρ t)).union ((F.mono bot_le) _ hA).compl

/-- The residual is exactly its initial-event mask because a zero stop samples its zero initial value. -/
lemma stoppedProcess_initialMaskStop {Ω : Type} {Y : Process Ω ℝ} (hY0 : ∀ ω, Y 0 ω = 0)
    (A : Set Ω) (ρ : Ω → WithTop Time) :
    stoppedProcess Y (initialMaskStop A ρ) =
      (fun t ω => A.indicator (stoppedProcess Y ρ t) ω) := by
  classical
  funext t ω
  by_cases hω : ω ∈ A
  · simp only [initialMaskStop, hω, ite_true, stoppedProcess, Set.indicator_of_mem hω]
  · simp only [initialMaskStop, hω, ite_false, stoppedProcess, Set.indicator_of_notMem hω]
    have hz : (min (t : WithTop Time) 0).untopA = (0 : Time) := by
      rw [min_eq_right (show (0 : WithTop Time) ≤ t from bot_le)]
      change ((0 : Time) : WithTop Time).untopA = 0
      simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [hz, hY0]

/-- Increasing initial cutoffs and an exhausting stopping sequence yield a genuine
localizing sequence after pasting zero outside each cutoff. -/
lemma isLocalMartingale_of_initial_masks
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {Y : Process Ω ℝ} (hY0 : ∀ ω, Y 0 ω = 0)
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet[F 0] (A n)) (hAmono : Monotone A)
    (hAex : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∈ A n)
    (ρ : ℕ → Ω → WithTop Time) (hρ : ∀ n, IsStoppingTime F (ρ n))
    (hρex : ∀ᵐ ω ∂P, Monotone (fun n => ρ n ω) ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, ((k : Time) : WithTop Time) ≤ ρ n ω)
    (hM : ∀ n, Martingale (fun t ω => (A n).indicator (stoppedProcess Y (ρ n) t) ω) F P) :
    isLocalMartingale P F Y := by
  classical
  let σ (n : ℕ) := initialMaskStop (A n) (ρ n)
  refine ⟨σ, fun n => initialMaskStop_isStoppingTime (hA n) (hρ n), ?_, ?_⟩
  · filter_upwards [hAex, hρex] with ω hωA hωρ
    refine ⟨?_, ?_⟩
    · intro n k hnk
      by_cases hn : ω ∈ A n
      · have hk : ω ∈ A k := hAmono hnk hn
        simpa only [σ, initialMaskStop, hn, hk, ite_true] using hωρ.1 hnk
      · simp only [σ, initialMaskStop, hn, ite_false]
        exact bot_le
    · intro k
      filter_upwards [hωA, hωρ.2 k] with n hnA hnρ
      simpa only [σ, initialMaskStop, hnA, ite_true] using hnρ
  · intro n
    simpa only [σ, stoppedProcess_initialMaskStop hY0] using hM n

/-- The initial trace cutoffs require no moments of the initial law. -/
def signedTraceInitialCutoff {Ω : Type} (X : Ω → Path E) (n : ℕ) : Set Ω :=
  {ω | ‖signedGamma (X ω 0)‖ ≤ (n : ℝ)}

lemma signedTraceInitialCutoff_mono {Ω : Type} (X : Ω → Path E) : Monotone (signedTraceInitialCutoff X) := by
  intro n k hnk ω hω
  simp only [signedTraceInitialCutoff, Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (Nat.cast_le.mpr hnk)

lemma signedTraceInitialCutoff_eventually {Ω : Type} (X : Ω → Path E) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, ω ∈ signedTraceInitialCutoff X n := by
  change ∀ᶠ n : ℕ in atTop, ‖signedGamma (X ω 0)‖ ≤ (n : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_ge ‖signedGamma (X ω 0)‖
  exact (eventually_ge_atTop N).mono fun n hn => hN.trans (Nat.cast_le.mpr hn)

lemma signedTraceInitialCutoff_measurable {Ω : Type} [m : MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (n : ℕ) :
    MeasurableSet[F 0] (signedTraceInitialCutoff X n) := by
  let : MeasurableSpace Ω := F 0
  have hx : Measurable[F 0] (fun ω => X ω 0) := by
    rw [BorelSpace.measurable_eq (α := E)]
    exact hX.2.2.1 0
  exact measurableSet_le (continuous_signedGamma.measurable.comp hx |>.norm) measurable_const

lemma masked_initialTrace_bound {Ω : Type} (X : Ω → Path E) (n : ℕ) (ω : Ω) :
    ‖(signedTraceInitialCutoff X n).indicator (fun ω => signedGamma (X ω 0)) ω‖ ≤ (n : ℝ) := by
  classical
  by_cases hω : ω ∈ signedTraceInitialCutoff X n
  · have hb : ‖signedGamma (X ω 0)‖ ≤ (n : ℝ) := by
      simpa only [signedTraceInitialCutoff, Set.mem_ofPred_eq] using hω
    simpa only [Set.indicator_of_mem hω] using hb
  · simp only [Set.indicator_of_notMem hω, norm_zero]
    exact Nat.cast_nonneg n

@[simp] lemma signedGammaSquareResidual_zero {Ω : Type} (a b : ℝ) (X : Ω → Path E) (ω : Ω) :
    signedGammaSquareResidual a b X 0 ω = 0 := by simp [signedGammaSquareResidual, timeIntegral]

/-- A precise consumer for masked stopped trace-square martingales. The remaining
premise is their construction on each bounded initial event and common amplitude stop. -/
lemma signedGammaSquareResidual_isLocalMartingale_of_initial_masks
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (ρ : ℕ → Ω → WithTop Time) (hρ : ∀ n, IsStoppingTime F (ρ n))
    (hρex : ∀ᵐ ω ∂(P : Measure Ω), Monotone (fun n => ρ n ω) ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, ((k : Time) : WithTop Time) ≤ ρ n ω)
    (hM : ∀ n, Martingale (fun t ω => (signedTraceInitialCutoff X n).indicator
      (stoppedProcess (signedGammaSquareResidual a b X) (ρ n) t) ω) F (P : Measure Ω)) :
    isLocalMartingale (P : Measure Ω) F (signedGammaSquareResidual a b X) :=
  isLocalMartingale_of_initial_masks (signedGammaSquareResidual_zero a b X)
    (signedTraceInitialCutoff X) (signedTraceInitialCutoff_measurable hX)
    (signedTraceInitialCutoff_mono X) (Eventually.of_forall (signedTraceInitialCutoff_eventually X))
    ρ hρ hρex hM

end LaguerrePolyaEvolutions
