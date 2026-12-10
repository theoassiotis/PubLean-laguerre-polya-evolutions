import LaguerrePolyaEvolutions.SignedDualMixedTimeSDE
import LaguerrePolyaEvolutions.SignedDualMixedKilledPath
import GLNSpde.Stochastic.PathCylinderExt

/-! The actual physical killed-Doob globalization is the physical image of any unit-clock
logarithmic law with the prescribed finite-horizon density marginals. -/

noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open GLNSpde GLNSpde.Draft InterlacingDiffusions
namespace LaguerrePolyaEvolutions

/-- Physical-time clipping is unit-clock clipping at twice the horizon. -/
theorem signedDualDoubledPhysicalPath_clip {n : ℕ} (x : Fin n → ℝ) (T : Time) (p : LogRowPath n) :
    clipContinuousPath T (signedDualDoubledPhysicalPath x p) =
      signedDualDoubledPhysicalPath x (clipContinuousPath (2 * T) p) := by
  have hmin (t : Time) : 2 * min t T = min (2 * t) (2 * T) := by
    rcases le_total t T with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (by norm_num))]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (by norm_num))]
  ext t i
  simp only [clipContinuousPath_apply, signedDualDoubledPhysicalPath_apply]
  rw [hmin]

/-- The physical image of the actual unit-clock independent log paths is precisely
our actual independent signed geometric base process. -/
theorem signedDualDoubledPhysicalPath_constructed (a : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (ω : ConstructedLogBrownianSpace n) :
    signedDualDoubledPhysicalPath x (constructedIndependentLogBrownianPath (-2 * a) 0 ω) =
      signedBaseGeometricPath a x ω := by
  ext t i
  simp only [signedDualDoubledPhysicalPath_apply, signedExpRow, constructedIndependentLogBrownianPath,
    ContinuousMap.coe_mk, constructedIndependentLogBrownian, independentLogBrownian,
    Pi.zero_apply, zero_add, signedBaseGeometricPath, signedBaseLogPath_apply]

/-- Finite continuous-path measures are determined by their clipped marginals. -/
theorem signed_pathMeasure_eq_of_clipped_marginals {n : ℕ}
    {P Q : Measure (Path (Fin n → ℝ))} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hclip : ∀ T : Time, P.map (clipContinuousPath T) = Q.map (clipContinuousPath T)) : P = Q := by
  apply GLNSpde.pathMeasure_ext_of_finset_rectangles
  intro ts A hA
  let T := ts.sup id
  let C : Set (Path (Fin n → ℝ)) := {p | ∀ t ∈ ts, p t ∈ A t}
  have hC : MeasurableSet C := by
    have he : C = ⋂ t ∈ ts, (fun p : Path (Fin n → ℝ) => p t) ⁻¹' A t := by ext p; simp [C]
    rw [he]
    exact MeasurableSet.biInter ts.countable_toSet fun t _ => ContinuousMap.measurable_eval t (hA t)
  have he : (clipContinuousPath T) ⁻¹' C = C := by
    ext p
    change (∀ t ∈ ts, clipContinuousPath T p t ∈ A t) ↔ ∀ t ∈ ts, p t ∈ A t
    constructor <;> intro hp t ht
    · have htT : t ≤ T := Finset.le_sup (f := id) ht
      simpa only [clipContinuousPath_apply, min_eq_left htT] using hp t ht
    · have htT : t ≤ T := Finset.le_sup (f := id) ht
      simpa only [clipContinuousPath_apply, min_eq_left htT] using hp t ht
  have h := congrArg (fun μ : Measure (Path (Fin n → ℝ)) => μ C) (hclip T)
  rw [Measure.map_apply (clipContinuousPath_continuous T).measurable hC,
    Measure.map_apply (clipContinuousPath_continuous T).measurable hC, he] at h
  exact h

/-- An actual unit-clock logarithmic globalization with the exact finite density laws
has exactly the previously constructed physical global Doob law as its image. -/
theorem signedDualDoubledPhysicalPath_map_eq_globalDoobLaw (a : ℝ) {n : ℕ}
    (ℓ : Fin (n + 1)) (x : Fin n → ℝ) (hx : x ∈ signedDualChamber ℓ)
    (μ : Measure (LogRowPath n)) [IsFiniteMeasure μ]
    (hμ : ∀ T : Time, μ.map (clipContinuousPath T) =
      (signedBaseDoobMeasure a ⟨x, hx.1⟩ (T / 2)).map
        ((clipContinuousPath T) ∘ constructedIndependentLogBrownianPath (-2 * a) (0 : Fin n → ℝ))) :
    μ.map (signedDualDoubledPhysicalPath x) = signedBaseGlobalDoobLaw a ℓ x hx := by
  apply signed_pathMeasure_eq_of_clipped_marginals
  intro T
  have hhalf : (2 * T : Time) / 2 = T := by
    rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num : (2 : Time) ≠ 0)]
  have hm : Measurable ((clipContinuousPath (2 * T)) ∘
      constructedIndependentLogBrownianPath (-2 * a) (0 : Fin n → ℝ)) :=
    (clipContinuousPath_continuous (2 * T)).measurable.comp
      (constructedIndependentLogBrownianPath_measurable (-2 * a) 0)
  calc
    (μ.map (signedDualDoubledPhysicalPath x)).map (clipContinuousPath T) =
        (μ.map (clipContinuousPath (2 * T))).map (signedDualDoubledPhysicalPath x) := by
      rw [Measure.map_map (clipContinuousPath_continuous T).measurable
          (measurable_signedDualDoubledPhysicalPath x),
        Measure.map_map (measurable_signedDualDoubledPhysicalPath x)
          (clipContinuousPath_continuous (2 * T)).measurable]
      exact congrArg (fun f => μ.map f) (funext fun p => signedDualDoubledPhysicalPath_clip x T p)
    _ = ((signedBaseDoobMeasure a ⟨x, hx.1⟩ T).map ((clipContinuousPath (2 * T)) ∘
        constructedIndependentLogBrownianPath (-2 * a) (0 : Fin n → ℝ))).map
          (signedDualDoubledPhysicalPath x) := by rw [hμ (2 * T), hhalf]
    _ = (signedBaseDoobMeasure a ⟨x, hx.1⟩ T).map
        (fun ω => clipContinuousPath T (signedBaseGeometricPath a x ω)) := by
      rw [Measure.map_map (measurable_signedDualDoubledPhysicalPath x) hm]
      congr 1
      funext ω
      simp only [Function.comp_apply]
      rw [← signedDualDoubledPhysicalPath_clip, signedDualDoubledPhysicalPath_constructed]
    _ = (signedBaseGlobalDoobLaw a ℓ x hx).map (clipContinuousPath T) :=
      (signedBaseGlobalDoobLaw_clipped a ℓ x hx T).symm

end LaguerrePolyaEvolutions
