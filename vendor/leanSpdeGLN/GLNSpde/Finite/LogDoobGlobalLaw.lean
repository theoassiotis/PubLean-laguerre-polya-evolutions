module

public import GLNSpde.Finite.LogDoobGlobalization
public import GLNSpde.Finite.LogDoobBrownian

/-! Actual global continuous logarithmic Doob path law, obtained from the
consistent finite-horizon changes of Brownian law in Proposition 2.1. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology
namespace GLNSpde
variable {n : ℕ}

/-- The stopped path read from the concrete continuous Brownian basis. -/
def constructedLogStoppedPath (θ : ℝ) (x : Fin n → ℝ) (T : ℝ≥0)
    (ω : ConstructedLogBrownianSpace n) : LogRowPath n :=
  clipContinuousPath T (constructedIndependentLogBrownianPath θ x ω)

theorem measurable_constructedLogStoppedPath_past (θ : ℝ) (x : Fin n → ℝ) (T : ℝ≥0) :
    Measurable[constructedLogBrownianFiltration n T] (constructedLogStoppedPath θ x T) := by
  letI : MeasurableSpace (ConstructedLogBrownianSpace n) := constructedLogBrownianFiltration n T
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((constructedIndependentLogBrownian_adapted θ x (min t T)).mono
    ((constructedLogBrownianFiltration n).mono (min_le_right t T))).measurable

theorem measurable_constructedLogStoppedPath (θ : ℝ) (x : Fin n → ℝ) (T : ℝ≥0) :
    Measurable (constructedLogStoppedPath θ x T) :=
  (measurable_constructedLogStoppedPath_past θ x T).mono
    ((constructedLogBrownianFiltration n).le T) le_rfl

@[simp] theorem clip_constructedLogStoppedPath (θ : ℝ) (x : Fin n → ℝ) {s T : ℝ≥0}
    (hsT : s ≤ T) (ω : ConstructedLogBrownianSpace n) :
    clipContinuousPath s (constructedLogStoppedPath θ x T ω) = constructedLogStoppedPath θ x s ω := by
  simp only [constructedLogStoppedPath, clipContinuousPath_comp, min_eq_left hsT]

/-- The actual finite-horizon Doob measure on continuous paths stopped at
that horizon. -/
def constructedLogDoobStoppedLaw (θ : ℝ) (x : StrictY n) (T : ℝ≥0) : Measure (LogRowPath n) :=
  (constructedLogDoobMeasure θ x T).map (constructedLogStoppedPath θ x.val T)

instance constructedLogDoobStoppedLaw_probability (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    IsProbabilityMeasure (constructedLogDoobStoppedLaw θ x T) := by
  unfold constructedLogDoobStoppedLaw
  infer_instance

theorem constructedLogDoobStoppedLaw_consistent (θ : ℝ) (x : StrictY n) {s T : ℝ≥0} (hsT : s ≤ T) :
    (constructedLogDoobStoppedLaw θ x T).map (clipContinuousPath s) =
      constructedLogDoobStoppedLaw θ x s := by
  rw [constructedLogDoobStoppedLaw,
    Measure.map_map (clipContinuousPath_continuous s).measurable (measurable_constructedLogStoppedPath θ x.val T)]
  have he : (clipContinuousPath s) ∘ (constructedLogStoppedPath θ x.val T) =
      constructedLogStoppedPath θ x.val s := funext (clip_constructedLogStoppedPath θ x.val hsT)
  rw [he]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_constructedLogStoppedPath θ x.val s) hA,
    constructedLogDoobStoppedLaw, Measure.map_apply (measurable_constructedLogStoppedPath θ x.val s) hA]
  exact constructedLogDoobMeasure_consistent θ x hsT ((measurable_constructedLogStoppedPath_past θ x.val s) hA)

theorem measurableSet_strictOrderedPathWindow (T : ℝ≥0) :
    MeasurableSet {p : LogRowPath n | ∀ t : ℝ≥0, t ≤ T → StrictMono (p t)} := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := ℝ≥0) (Y := Fin n → ℝ)
    (K := Icc 0 T) isCompact_Icc (isOpen_strictChamber n)).measurableSet
  simpa [MapsTo, strictChamber] using h

theorem constructedLogDoobStoppedLaw_strict (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    ∀ᵐ p ∂constructedLogDoobStoppedLaw θ x T, ∀ t : ℝ≥0, t ≤ T → StrictMono (p t) := by
  apply (ae_map_iff (measurable_constructedLogStoppedPath θ x.val T).aemeasurable
    (measurableSet_strictOrderedPathWindow T)).mpr
  filter_upwards [constructedLogDoobMeasure_ae_strictMono θ x T] with ω hω
  intro t ht
  simpa only [constructedLogStoppedPath, clipContinuousPath_apply,
    constructedIndependentLogBrownianPath, ContinuousMap.coe_mk, min_eq_left ht] using hω t ht

/-- Actual existence of one global path probability with the finite Doob laws
and all-time strict order. -/
theorem exists_constructedGlobalLogDoobLaw (θ : ℝ) (x : StrictY n) :
    ∃ Q : Measure (LogRowPath n), IsProbabilityMeasure Q ∧
      (∀ k : ℕ, Q.map (clipContinuousPath k) = constructedLogDoobStoppedLaw θ x k) ∧
      ∀ᵐ p ∂Q, ∀ t : ℝ≥0, StrictMono (p t) := by
  apply exists_globalStrictOrderedPathLaw (fun k => constructedLogDoobStoppedLaw θ x k)
  · intro k m hkm
    exact constructedLogDoobStoppedLaw_consistent θ x (by exact_mod_cast hkm)
  · intro k
    exact constructedLogDoobStoppedLaw_strict θ x k

/-- A fixed actual global logarithmic Doob law on the compact-open path space. -/
def globalLogDoobLaw (θ : ℝ) (x : StrictY n) : Measure (LogRowPath n) :=
  Classical.choose (exists_constructedGlobalLogDoobLaw θ x)

theorem globalLogDoobLaw_spec (θ : ℝ) (x : StrictY n) : IsProbabilityMeasure (globalLogDoobLaw θ x) ∧
    (∀ k : ℕ, (globalLogDoobLaw θ x).map (clipContinuousPath k) = constructedLogDoobStoppedLaw θ x k) ∧
    ∀ᵐ p ∂globalLogDoobLaw θ x, ∀ t : ℝ≥0, StrictMono (p t) :=
  Classical.choose_spec (exists_constructedGlobalLogDoobLaw θ x)

instance globalLogDoobLaw_probability (θ : ℝ) (x : StrictY n) : IsProbabilityMeasure (globalLogDoobLaw θ x) :=
  (globalLogDoobLaw_spec θ x).1

theorem globalLogDoobLaw_strict (θ : ℝ) (x : StrictY n) :
    ∀ᵐ p ∂globalLogDoobLaw θ x, ∀ t : ℝ≥0, StrictMono (p t) :=
  (globalLogDoobLaw_spec θ x).2.2

/-- Exact stopped marginals hold at every real horizon, including zero. -/
theorem globalLogDoobLaw_clipped (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    (globalLogDoobLaw θ x).map (clipContinuousPath T) = constructedLogDoobStoppedLaw θ x T := by
  obtain ⟨k, hk⟩ := exists_nat_ge T
  have h := congrArg (fun μ : Measure (LogRowPath n) => μ.map (clipContinuousPath T))
    ((globalLogDoobLaw_spec θ x).2.1 k)
  rw [Measure.map_map (clipContinuousPath_continuous T).measurable (clipContinuousPath_continuous k).measurable,
    constructedLogDoobStoppedLaw_consistent θ x hk] at h
  have he : (clipContinuousPath T) ∘ (clipContinuousPath (E := Fin n → ℝ) k) = clipContinuousPath T := by
    funext p
    rw [Function.comp_apply, clipContinuousPath_comp, min_eq_left hk]
  rwa [he] at h

/-- The exact ambient-row terminal law of the global process is the
checked logarithmic Doob transition kernel, at all nonnegative times. -/
theorem globalLogDoobLaw_terminal (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    (globalLogDoobLaw θ x).map (fun p => p T) = (glLogDoobKernel θ n T x).map Subtype.val := by
  have h := congrArg (fun μ : Measure (LogRowPath n) => μ.map (fun p => p T))
    (globalLogDoobLaw_clipped θ x T)
  rw [Measure.map_map (ContinuousMap.measurable_eval T) (clipContinuousPath_continuous T).measurable,
    constructedLogDoobStoppedLaw,
    Measure.map_map (ContinuousMap.measurable_eval T) (measurable_constructedLogStoppedPath θ x.val T)] at h
  have hL : (fun p : LogRowPath n => p T) ∘ clipContinuousPath T = fun p => p T := by
    funext p
    simp
  have hR : (fun p : LogRowPath n => p T) ∘ constructedLogStoppedPath θ x.val T =
      constructedIndependentLogBrownian θ x.val T := by
    funext ω
    simp [constructedLogStoppedPath, constructedIndependentLogBrownianPath]
  rw [hL, hR, constructedLogDoobMeasure_terminal] at h
  exact h

theorem globalLogDoobLaw_initial (θ : ℝ) (x : StrictY n) :
    ∀ᵐ p ∂globalLogDoobLaw θ x, p 0 = x.val := by
  have he : (globalLogDoobLaw θ x).map (fun p => p 0) = Measure.dirac x.val := by
    rw [globalLogDoobLaw_terminal, glLogDoobKernel, ite_eq_left rfl, Kernel.id_apply,
      Measure.map_dirac' measurable_subtype_coe]
  have h : ∀ᵐ y ∂(globalLogDoobLaw θ x).map (fun p => p 0), y = x.val := by
    rw [he]
    simp
  exact ae_of_ae_map (ContinuousMap.measurable_eval 0).aemeasurable h

end GLNSpde
