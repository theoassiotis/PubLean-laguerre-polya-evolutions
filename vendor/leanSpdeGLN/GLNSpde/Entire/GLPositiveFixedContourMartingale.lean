import GLNSpde.Entire.GLPositiveFixedContour
import GLNSpde.Entire.WeightedContourMartingale

/-! Receiving the logarithmic GL martingale and cross tests on a fixed
window and projecting to the real reciprocal-root coordinates. -/

noncomputable section

open Complex Filter MeasureTheory Metric Set

namespace GLNSpde
open Draft

/-- Masked logarithmic residual increment of (53) on one stopped window. -/
def glFixedContourLogResidual {Ω : Type*} (θ : ℝ) (X : Ω → Path LPPlus)
    (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) (z : ℂ) : ℂ :=
  E.indicator (fun ω => logDeriv (X ω (b t ω)).val.val z - logDeriv (X ω (a ω)).val.val z -
    ∫ q in (a ω : ℝ)..(b t ω : ℝ), deriv (glLogarithmicDrift θ (X ω q.toNNReal).val) z) ω

/-- Masked complex compensator in (54) on the same stopped window. -/
def glFixedContourLogCompensator {Ω : Type*} (X : Ω → Path LPPlus)
    (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) (z w : ℂ) : ℂ :=
  E.indicator (fun ω => ∫ q in (a ω : ℝ)..(b t ω : ℝ),
    glLogCovariationDensity (X ω q.toNNReal).val z w) ω

/-- The real residual increment of the reciprocal zero, with the complete
enhanced drift (59). -/
def glFixedContourRootResidual {Ω : Type*} (θ : ℝ) (X : Ω → Path LPPlus) (i : ℕ)
    (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) : ℝ :=
  E.indicator (fun ω => glReciprocalZeroOnPath (X ω) i (b t ω) -
    glReciprocalZeroOnPath (X ω) i (a ω) - ∫ q in (a ω : ℝ)..(b t ω : ℝ),
      glContourZeroDrift θ (positiveCanonicalHomeomorph.symm (X ω q.toNNReal)) i) ω

/-- The real diagonal compensator after both normalized contours. -/
def glFixedContourRootCompensator {Ω : Type*} (X : Ω → Path LPPlus) (i j : ℕ)
    (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) : ℝ :=
  E.indicator (fun ω => if i = j then
    ∫ q in (a ω : ℝ)..(b t ω : ℝ), (glReciprocalZeroOnPath (X ω) i q.toNNReal)^2 else 0) ω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration Time mΩ}

set_option maxHeartbeats 900000 in
/-- The bounded stopped complex logarithmic tests give the real stopped
root residual and its correct quadratic or cross compensator. Both
isolating disks refer to the same selected time window. -/
theorem glFixedContour_zeroStoppedTests
    (θ : ℝ) (X : Ω → Path LPPlus) (i j : ℕ) (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (H G : Time → Ω → ℂ → ℂ) (B : Time → Ω → ℂ → ℂ → ℂ)
    (hH : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hG : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => G t q.1 q.2))
    (hB : ∀ t, @Measurable (Ω × (ℂ × ℂ)) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => B t q.1 q.2.1 q.2.2))
    (hBoundH : ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ sphere c₁ |r₁| → ‖H t ω z‖ ≤ C)
    (hBoundG : ∀ t, ∃ C : ℝ, ∀ ω w, w ∈ sphere c₂ |r₂| → ‖G t ω w‖ ≤ C)
    (hBoundB : ∀ t, ∃ C : ℝ, ∀ ω z w, z ∈ sphere c₁ |r₁| → w ∈ sphere c₂ |r₂| →
      ‖B t ω z w‖ ≤ C)
    (hMH : ∀ z ∈ sphere c₁ |r₁|, Martingale (fun t ω => H t ω z) F P)
    (hMG : ∀ w ∈ sphere c₂ |r₂|, Martingale (fun t ω => G t ω w) F P)
    (hMB : ∀ z ∈ sphere c₁ |r₁|, ∀ w ∈ sphere c₂ |r₂|,
      Martingale (fun t ω => H t ω z * G t ω w - B t ω z w) F P)
    (hVersion : ∀ᵐ ω ∂P, ∀ t,
      EqOn (H t ω) (glFixedContourLogResidual θ X a b E t ω) (sphere c₁ r₁) ∧
      EqOn (G t ω) (glFixedContourLogResidual θ X a b E t ω) (sphere c₂ r₂) ∧
      ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂,
        B t ω z w = glFixedContourLogCompensator X a b E t ω z w)
    (hIsolate : ∀ᵐ ω ∂P, ∀ t, ω ∈ E → a ω ≤ b t ω ∧
      ∀ q ∈ Icc (a ω) (b t ω), strictPositive (positiveCanonicalHomeomorph.symm (X ω q)).val.1 ∧
        glPositiveDiskIsolatesZero (X ω) i q c₁ r₁ ∧ glPositiveDiskIsolatesZero (X ω) j q c₂ r₂) :
    ∃ U V W : Time → Ω → ℝ, Martingale U F P ∧ Martingale V F P ∧ Martingale W F P ∧
      ∀ᵐ ω ∂P, ∀ t,
        U t ω = glFixedContourRootResidual θ X i a b E t ω ∧
        V t ω = glFixedContourRootResidual θ X j a b E t ω ∧
        W t ω = U t ω * V t ω - glFixedContourRootCompensator X i j a b E t ω := by
  refine exists_real_weightedContourMartingales glContourNormalization H G B
    hH hG hB hBoundH hBoundG hBoundB hMH hMG hMB (glFixedContourRootResidual θ X i a b E)
    (glFixedContourRootResidual θ X j a b E) (glFixedContourRootCompensator X i j a b E) ?_
  filter_upwards [hVersion, hIsolate] with ω hEq hGeo t
  have hU : (∮ z in C(c₁,r₁), z * H t ω z) = ∮ z in C(c₁,r₁), z * glFixedContourLogResidual θ X a b E t ω z :=
    circleIntegral.integral_congr hr₁ (fun z hz => congrArg (z * ·) ((hEq t).1 hz))
  have hV : (∮ w in C(c₂,r₂), w * G t ω w) = ∮ w in C(c₂,r₂), w * glFixedContourLogResidual θ X a b E t ω w :=
    circleIntegral.integral_congr hr₂ (fun w hw => congrArg (w * ·) ((hEq t).2.1 hw))
  have hC : (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂), z * w * B t ω z w) =
      ∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂), z * w * glFixedContourLogCompensator X a b E t ω z w := by
    apply circleIntegral.integral_congr hr₁
    intro z hz
    exact circleIntegral.integral_congr hr₂ (fun w hw => congrArg (z * w * ·) ((hEq t).2.2 z hz w hw))
  rw [hU, hV, hC]
  by_cases hE : ω ∈ E
  · obtain ⟨hab,hWin⟩ := hGeo t hE
    have hL := fun q hq => (hWin q hq).1
    have hIso₁ := fun q hq => (hWin q hq).2.1
    have hIso₂ := fun q hq => (hWin q hq).2.2
    simp only [glFixedContourLogResidual, glFixedContourLogCompensator,
      glFixedContourRootResidual, glFixedContourRootCompensator, Set.indicator_of_mem hE]
    exact ⟨glFixedContour_extract_root θ (X ω) i hab hL hIso₁,
      glFixedContour_extract_root θ (X ω) j hab hL hIso₂,
      glFixedContour_extract_bracket (X ω) i j hab hL hIso₁ hIso₂⟩
  · simp [glFixedContourLogResidual, glFixedContourLogCompensator,
      glFixedContourRootResidual, glFixedContourRootCompensator, Set.indicator_of_notMem hE, circleIntegral]

end GLNSpde
