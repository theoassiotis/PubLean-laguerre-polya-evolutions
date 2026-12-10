module

public import LaguerrePolyaEvolutions.BoundedIto
public import LaguerrePolyaEvolutions.SignedStoppedItoData
public import LaguerrePolyaEvolutions.SignedEvaluationTest
public import LaguerrePolyaEvolutions.SignedAveragedRegularity

/-! The signed evaluation application of the finite-dimensional Itô calculation
in (46) of arXiv:2611.08073v1. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

/-- The Itô drift of a real function of finitely many signed evaluation coordinates. -/
def signedEvaluationItoGenerator {k : ℕ} (a b : ℝ) (z : Fin k → ℂ)
    (f : SignedEvaluationRow k → ℝ) (g : E) : ℝ :=
  itoGenerator f (fun i => signedEvaluationValue g (z i.1) i.2)
    (fun i => signedEvaluationDrift a b g (z i.1) i.2)
    (fun i j => signedEvaluationBracketDensity g (z i.1) (z j.1) i.2 j.2)

/-- The Itô density on the stopped vector is precisely the common cutoff of
the generator of the uncut evaluations. This statement holds at the exit as well. -/
theorem signedStoppedItoDensity_eq {Ω : Type} {k : ℕ} (a b : ℝ)
    (X : Ω → Path E) (n : ℕ) (z : Fin k → ℂ) (f : SignedEvaluationRow k → ℝ) :
    itoDensity f (signedStoppedEvaluation X n z) (signedStoppedDrift a b X n z)
      (signedStoppedCovariance X n z) =
    signedStoppedDensity X n (signedEvaluationItoGenerator a b z f) := by
  funext t ω
  rw [itoDensity, signedStoppedDensity_apply]
  by_cases h : 0 < signedEvaluationExit X n ω ∧ t ≤ signedEvaluationExit X n ω
  · have hx : signedStoppedEvaluation X n z t ω = fun i => signedEvaluationValue (X ω t) (z i.1) i.2 :=
      funext fun i => signedStoppedEvaluation_apply_of_pos_le X n z i t ω h.1 h.2
    simp only [ite_eq_left h, signedEvaluationItoGenerator, hx,
      signedStoppedDrift_apply_of_pos_le a b X n z _ t ω h.1 h.2,
      signedStoppedCovariance_apply_of_pos_le X n z _ _ t ω h.1 h.2]
  · simp [ite_eq_right h, signedStoppedDrift, signedStoppedCovariance, signedStoppedDensity_apply, itoGenerator]

private theorem stoppedProcess_apply_finite {Ω V : Type} (Y : Process Ω V) (σ : Ω → Time)
    (t : Time) (ω : Ω) :
    stoppedProcess Y (fun p => (σ p : WithTop Time)) t ω = Y (min t (σ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- A stopped finite-dimensional Itô test agrees pointwise with stopping its
original residual. Inactive samples have zero residual even when the assigned
constant-one state differs from their original initial state. -/
theorem signedStoppedFunctionalResidual_eq {Ω : Type} {k : ℕ} (a b : ℝ)
    (X : Ω → Path E) (n : ℕ) (z : Fin k → ℂ) (f : SignedEvaluationRow k → ℝ)
    (H G : E → ℝ) (hH : ∀ g : E, f (fun i => signedEvaluationValue g (z i.1) i.2) = H g)
    (hG : ∀ g : E, signedEvaluationItoGenerator a b z f g = G g) :
    itoResidual f (signedStoppedEvaluation X n z) (signedStoppedDrift a b X n z)
      (signedStoppedCovariance X n z) =
    stoppedProcess (fun t ω => H (X ω t) - H (X ω 0) - timeIntegral (fun r => G (X ω r)) t)
      (fun ω => (signedEvaluationExit X n ω : WithTop Time)) := by
  funext t ω
  rw [itoResidual, signedStoppedItoDensity_eq, primitive_signedStoppedDensity, stoppedProcess_apply_finite]
  simp only [hG]
  by_cases h : 0 < signedEvaluationExit X n ω
  · have hx (s : Time) : signedStoppedEvaluation X n z s ω =
        fun i => signedEvaluationValue (X ω (min s (signedEvaluationExit X n ω))) (z i.1) i.2 := by
      funext i
      simp only [signedStoppedEvaluation, signedStoppedEvaluationPath_apply_of_pos X n ω s h]
    rw [hx, hx, hH, hH, min_eq_left (show (0 : Time) ≤ signedEvaluationExit X n ω from bot_le)]
  · have h₀ : signedEvaluationExit X n ω = 0 := eq_zero_of_nonpos (le_of_not_gt h)
    have hx (s : Time) : signedStoppedEvaluation X n z s ω =
        fun i => signedEvaluationValue signedOneState (z i.1) i.2 := by
      funext i
      simp only [signedStoppedEvaluation, signedStoppedEvaluationPath_apply_of_not_pos X n ω s h]
    simp [hx, h₀, timeIntegral]

private theorem continuous_signedProbeOperator_fixed {k : ℕ} (a b : ℝ) (u : Fin k → ℝ) :
    Continuous (fun g : E => signedProbeOperator a b g u) := by
  have hv : Continuous (fun g : E => (g, u)) := continuous_id.prodMk continuous_const
  unfold signedProbeOperator signedDualGenerator
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    exact ((continuous_productSecond_signed_joint i).comp hv).const_mul _ |>.add
      (((continuous_productFirst_signed_joint i).comp hv).const_mul _)
  · exact (continuous_signedProductProbe_joint.comp hv).const_mul _

/-- Projection of the signed complex residual commutes with its time integral. -/
theorem signedProductResidual_component_eq {Ω : Type} {k : ℕ} (a b : ℝ)
    (X : Ω → Path E) (u : Fin k → ℝ) (q : Bool) (t : Time) (ω : Ω) :
    complexProjection q (signedProductResidual a b X u t ω) =
      complexProjection q (signedProductProbe (X ω t) u) -
        complexProjection q (signedProductProbe (X ω 0) u) -
        timeIntegral (fun r => complexProjection q (signedProbeOperator a b (X ω r) u)) t := by
  have hc : Continuous (fun r : ℝ => signedProbeOperator a b (X ω r.toNNReal) u) :=
    (continuous_signedProbeOperator_fixed a b u).comp
      ((X ω).continuous.comp continuous_real_toNNReal)
  simp only [signedProductResidual, probeResidual, map_sub, timeIntegral]
  rw [(complexProjection q).intervalIntegral_comp_comm (hc.intervalIntegrable 0 (t : ℝ))]

/-- The actual reciprocal product and generator identify the stopped real
Itô test with the selected real component of the signed residual in (46). -/
theorem signedStoppedProductFunctionalResidual_eq {Ω : Type} {k : ℕ} (a b : ℝ)
    (X : Ω → Path E) (n : ℕ) (u : Fin k → ℝ) (hU : Function.Injective u) (q : Bool) :
    let z := fun i : Fin k => Complex.I * (u i : ℂ)
    let f := signedEvaluationProductTest q
    itoResidual f (signedStoppedEvaluation X n z) (signedStoppedDrift a b X n z)
      (signedStoppedCovariance X n z) =
    stoppedProcess (fun t ω => complexProjection q (signedProductResidual a b X u t ω))
      (fun ω => (signedEvaluationExit X n ω : WithTop Time)) := by
  let z (i : Fin k) := Complex.I * (u i : ℂ)
  let f := signedEvaluationProductTest (n := k) q
  have hH (g : E) : f (fun i => signedEvaluationValue g (z i.1) i.2) =
      complexProjection q (signedProductProbe g u) :=
    signedEvaluationProductTest_eq_productProbe g u q
  have hG (g : E) : signedEvaluationItoGenerator a b z f g =
      complexProjection q (signedProbeOperator a b g u) :=
    signedEvaluation_generator_eq a b g u hU q
  dsimp only
  rw [signedStoppedFunctionalResidual_eq a b X n z f _ _ hH hG]
  congr 1
  funext t ω
  exact (signedProductResidual_component_eq a b X u q t ω).symm

/-- The signed reciprocal product has the local Itô residual in (46) for any
set of distinct real arguments, with the filtration of the weak solution. -/
theorem signedProductResidual_isComplexLocalMartingale_of_injective
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    {k : ℕ} (u : Fin k → ℝ) (hU : Function.Injective u) :
    isComplexLocalMartingale (P : Measure Ω) F (signedProductResidual a b X u) := by
  let z (i : Fin k) := Complex.I * (u i : ℂ)
  let σ (n : ℕ) (ω : Ω) : WithTop Time := signedEvaluationExit X n ω
  have hL (q : Bool) : isLocalMartingale (P : Measure Ω) F
      (fun t ω => complexProjection q (signedProductResidual a b X u t ω)) := by
    refine ⟨σ, isStoppingTime_signedEvaluationExit hX, ae_of_all _ (fun ω => ?_), ?_⟩
    · obtain ⟨hmono, hEx⟩ := signedEvaluationExit_exhausts X ω
      exact ⟨fun i j hij => WithTop.coe_le_coe.mpr (hmono hij), fun i =>
        (hEx (i : Time)).mono (fun _ hn => WithTop.coe_le_coe.mpr hn)⟩
    · intro n
      obtain ⟨K, hK, hKc, hIto⟩ := signedStoppedEvaluation_boundedItoData hX n z
      have hM := hIto.itoResidual_martingale hK hKc
        (contDiff_signedEvaluationProductTest (n := k) (k := 2) q)
      rw [signedStoppedProductFunctionalResidual_eq a b X n u hU q] at hM
      exact hM
  exact ⟨hL false, hL true⟩

/-- The signed local stochastic obligation (46) on the original filtration. -/
theorem signedProductResidualLocalMartingale_proved (a b : ℝ) :
    SignedProductResidualLocalMartingale a b := by
  intro Ω m P F X hX n _ ℓ u hu
  exact signedProductResidual_isComplexLocalMartingale_of_injective hX u hu.1.injective

end LaguerrePolyaEvolutions
