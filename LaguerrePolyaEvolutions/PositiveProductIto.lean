module

public import LaguerrePolyaEvolutions.BoundedIto
public import LaguerrePolyaEvolutions.PositiveChamberProof
public import LaguerrePolyaEvolutions.PositiveEvaluationGenerator
public import LaguerrePolyaEvolutions.PositiveStoppedItoData

/-! The positive product local martingale in (46) on the original solution
filtration, using the continuous finite real evaluation data. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open GLNSpde.Draft

namespace LaguerrePolyaEvolutions

/-- The real Itô generator at the positive evaluation vector is the real part
of the probe operator from (46). -/
theorem positiveEvaluationItoGeneratorValue_eq_positiveProbeOperator {k : ℕ}
    (θ : ℝ) (κ : PositiveBranch) (g : EPlus) (s : StrictPositiveIncreasing k) :
    positiveEvaluationItoGeneratorValue θ κ s.1 positiveEvaluationProductTest g =
      (positiveProbeOperator θ κ.kappa.re g s.1).re :=
  positiveEvaluation_generator_eq θ κ g s.1 s.2.2 s.2.1.injective

/-- The stopped finite-vector Itô residual is the stopped residual in (46),
including for trajectories on which the exit time vanishes. -/
theorem positiveStoppedProductItoResidual_eq {Ω : Type} {k : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (X : Ω → Path EPlus) (n : ℕ) (s : StrictPositiveIncreasing k) :
    itoResidual positiveEvaluationProductTest (positiveStoppedEvaluation X n s.1)
      (positiveStoppedDrift θ κ X n s.1) (positiveStoppedCovariance X n s.1) =
      stoppedProcess (positiveProductResidual θ κ X s.1)
        (fun ω => (positiveEvaluationExit X n ω : WithTop Time)) := by
  unfold itoResidual primitive itoDensity
  rw [positiveStoppedEvaluation_functionalResidual]
  congr 1
  funext t ω
  have htest (g : EPlus) : positiveEvaluationProductTest
      (fun i => positiveEvaluationValue g (s.1 i)) = positiveProductProbe g s.1 :=
    positiveEvaluationProductTest_eq_productProbe g s.1 (fun i => (s.2.2 i).le)
  simp only [htest, positiveEvaluationItoGeneratorValue_eq_positiveProbeOperator,
    positiveProductResidual]

/-- Each exit in the positive mass exhaustion gives a true martingale on the
original solution filtration. -/
theorem positiveProductResidual_stoppedMartingale {Ω : Type}
    [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω} {F : Filtration Time m}
    {θ : ℝ} {κ : PositiveBranch} {X : Ω → Path EPlus} {k : ℕ}
    (hX : WeakSolution Subtype.val (positiveDrift θ κ) Q P F X)
    (n : ℕ) (s : StrictPositiveIncreasing k) :
    Martingale (stoppedProcess (positiveProductResidual θ κ X s.1)
      (fun ω => (positiveEvaluationExit X n ω : WithTop Time))) F (P : Measure Ω) := by
  obtain ⟨K, hK, hKc, hData⟩ := positiveStoppedEvaluation_boundedItoData hX n s.1
  rw [← positiveStoppedProductItoResidual_eq θ κ X n s]
  exact hData.itoResidual_martingale hK hKc contDiff_positiveEvaluationProductTest

/-- Equation (46) follows from the positive weak martingale problem. -/
theorem positiveProductResidualLocalMartingale (θ : ℝ) (κ : PositiveBranch) :
    PositiveProductResidualLocalMartingale θ κ := by
  intro Ω m P F X hX k _ s
  refine ⟨fun n ω => (positiveEvaluationExit X n ω : WithTop Time),
    isStoppingTime_positiveEvaluationExit hX, Eventually.of_forall (fun ω => ⟨?_, ?_⟩),
    fun n => positiveProductResidual_stoppedMartingale hX n s⟩
  · exact fun _ _ hij => WithTop.coe_le_coe.mpr ((positiveEvaluationExit_exhausts X ω).1 hij)
  · intro t
    exact ((positiveEvaluationExit_exhausts X ω).2 t).mono (fun _ hn => WithTop.coe_le_coe.mpr hn)

/-- The positive-chamber duality on the original filtration, following
Proposition 3.3. -/
theorem positiveChamberDuality (θ : ℝ) (κ : PositiveBranch) : PositiveChamberDuality θ κ :=
  positiveChamberDuality_of_productResidualLocalMartingale
    (positiveProductResidualLocalMartingale θ κ)

end LaguerrePolyaEvolutions
