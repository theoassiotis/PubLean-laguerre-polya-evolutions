module

public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistency
public import InterlacingDiffusions.Stochastic.OneWallExistenceFamilyData
import Mathlib.Tactic

/-! Actual same-witness consistency of the genuine artificial-upper-wall
one-wall family. Actual raw clocks, adapted sensors and initial values are
derived from the actual family records, not assumed as consistency inputs. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Literal sensor for the minimum of the wall clock and first artificial
upper contact of the actual bounded reflected path. -/
def oneWallExistenceSensor {Ω : Type*} (D : ℕ → Ω → Reflection.GlobalData)
    (l : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => min (ywLifetimeSensor l (oneWallAuxUpper l) (2*M+1) n t ω)
    ((oneWallArtificialUpper M n : ℝ) - additiveReflectedPath (D n) t ω)

/-- Exact representation of the actual construction cutoff as one rawclock. -/
theorem oneWallExistenceClock_eq_boundedClosedExitTime {Ω : Type*}
    (D : ℕ → Ω → Reflection.GlobalData) (l : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (n : ℕ) :
    oneWallExistenceClock D l M n = boundedClosedExitTime (oneWallExistenceSensor D l M n) (n+1) := by
  funext ω
  unfold oneWallExistenceClock oneWallWallClock oneWallUpperHitClock ywLifetimeClock oneWallExistenceSensor
  simpa only [min_self] using
    (boundedClosedExitTime_min_sensor_horizon
      (ywLifetimeSensor l (oneWallAuxUpper l) (2*M+1) n)
      (fun t ω => (oneWallArtificialUpper M n : ℝ) - additiveReflectedPath (D n) t ω)
      (n+1) (n+1) ω).symm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {M : ℝ≥0} {ξ : Ω → ℝ} {l : Ω → C(ℝ≥0, ℝ)}

/-- The actual family paths and original wall supply the actual combined
sensor adaptedness in the unchanged stochastic basis. -/
theorem OneWallExistenceFamily.sensor_adapted
    (F : OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l)
    (hl : Adapted ℱ (fun t ω => l ω t)) (n : ℕ) :
    StronglyAdapted ℱ (oneWallExistenceSensor F.data l M n) := by
  have hu : Adapted ℱ (fun t ω => oneWallAuxUpper l ω t) := by
    intro t
    change Measurable[ℱ t] (fun ω => l ω t + 1)
    exact (hl t).add measurable_const
  have hqa := ywLifetimeSensor_adapted ℱ l (oneWallAuxUpper l) hl hu (2*M+1) n
  intro t
  exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((hqa t).prodMk (stronglyMeasurable_const.sub (F.path_adapted n t)))

/-- Actual Skorokhod maps give everywhere continuous state sensors. -/
theorem OneWallExistenceFamily.sensor_continuous
    (F : OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l) (n : ℕ) (ω : Ω) :
    Continuous (fun t => oneWallExistenceSensor F.data l M n t ω) :=
  (ywLifetimeSensor_continuous l (oneWallAuxUpper l) (2*M+1) n ω).min
    (continuous_const.sub (Reflection.globalMap (F.data n ω)).continuous)

/-- Every genuine family member agrees with every other in actual path AND
actual lower push through their literal common cutoff. No clock monotonicity
or family consistency is assumed. -/
theorem OneWallExistenceFamily.path_push_consistent
    (F : OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l)
    (hl : Adapted ℱ (fun t ω => l ω t)) (L : ℝ≥0) (hb : LipschitzWith L b)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|) :
    ∀ n m, ∀ᵐ ω ∂P, ∀ t,
      t ≤ min (oneWallExistenceClock F.data l M n ω) (oneWallExistenceClock F.data l M m ω) →
      additiveReflectedPath (F.data n) t ω = additiveReflectedPath (F.data m) t ω ∧
      additiveReflectedLower (F.data n) ω t = additiveReflectedLower (F.data m) ω t := by
  intro n m
  have h0 : (F.prefix_data n).path 0 =ᵐ[P] (F.prefix_data m).path 0 := by
    apply Eventually.of_forall
    intro ω
    rw [F.prefix_path n, F.prefix_path m, F.initial n ω, F.initial m ω]
  have h := (F.prefix_data n).path_push_consistent_of_cutoff_eq (F.prefix_data m)
    (oneWallExistenceSensor F.data l M n) (oneWallExistenceSensor F.data l M m) (n+1) (m+1)
    (oneWallExistenceClock_eq_boundedClosedExitTime F.data l M n)
    (oneWallExistenceClock_eq_boundedClosedExitTime F.data l M m)
    (F.sensor_adapted hl n) (F.sensor_adapted hl m)
    (Eventually.of_forall (F.sensor_continuous n)) (Eventually.of_forall (F.sensor_continuous m))
    hρ K (D₀ := univ) (fun x _ y _ hxy => hnoise x y hxy)
    (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ _ _ => mem_univ _) L hb.lipschitzOnWith h0
  simpa only [F.prefix_path n, F.prefix_path m, F.prefix_push n, F.prefix_push m] using h

end InterlacingDiffusions.Stochastic
