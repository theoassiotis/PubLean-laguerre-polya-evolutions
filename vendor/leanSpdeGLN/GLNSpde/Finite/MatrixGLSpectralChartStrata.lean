module

public import GLNSpde.Finite.MatrixGLSpectralChartCompactNoise
public import GLNSpde.Finite.MatrixGLSpectralChartClock
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Explicit compact exhaustion of the actual positive simple spectral
locus and its continuous closed-exit sensors. These are the compact strata
needed for a global simple-start identification argument. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

noncomputable def spectralChartFloor (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)

theorem spectralChartFloor_pos (m : ℕ) : 0 < spectralChartFloor m := by
  unfold spectralChartFloor
  positivity

noncomputable def spectralChartPositiveSensor {n : ℕ} (η : ℝ) (z : MatrixDriver n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Option (Fin n) =>
    match p with | none => 1 | some i => spectralChartEigenvalue i z - η)

theorem spectralChartPositiveSensor_nonneg_iff {n : ℕ} (η : ℝ) (z : MatrixDriver n → ℝ) :
    0 ≤ spectralChartPositiveSensor η z ↔ ∀ i, η ≤ spectralChartEigenvalue i z := by
  rw [spectralChartPositiveSensor,Finset.le_inf'_iff]
  constructor
  · intro h i
    exact sub_nonneg.mp (h (some i) (Finset.mem_univ _))
  · intro h p _
    cases p with
    | none => norm_num
    | some i => exact sub_nonneg.mpr (h i)

theorem continuous_spectralChartPositiveSensor (n : ℕ) (η : ℝ) :
    Continuous (spectralChartPositiveSensor (n:=n) η) := by
  unfold spectralChartPositiveSensor
  apply Continuous.finset_inf'_apply
  rintro (_ | i) _
  · exact continuous_const
  · exact (continuous_spectralChartEigenvalue i).sub continuous_const

/-- The exact sensor records an ambient coordinate radius, positive
spectral floors and pairwise spectral-gap floors. -/
noncomputable def spectralChartStratumSensor (n m : ℕ) (z : MatrixDriver n → ℝ) : ℝ :=
  min (((m:ℝ)+1)-‖z‖) (min (spectralChartPositiveSensor (spectralChartFloor m) z)
    (jacobiGapSensor n (spectralChartFloor m) (fun i => spectralChartEigenvalue i z)))

theorem continuous_spectralChartStratumSensor (n m : ℕ) :
    Continuous (spectralChartStratumSensor n m) :=
  (continuous_const.sub continuous_norm).min
    ((continuous_spectralChartPositiveSensor n _).min
      ((jacobiGapSensor_continuous n _).comp (continuous_pi fun i => continuous_spectralChartEigenvalue i)))

theorem spectralChartStratumSensor_nonneg_iff {n m : ℕ} (z : MatrixDriver n → ℝ) :
    0 ≤ spectralChartStratumSensor n m z ↔
      ‖z‖ ≤ (m:ℝ)+1 ∧ (∀ i, spectralChartFloor m ≤ spectralChartEigenvalue i z) ∧
        ∀ i j, i ≠ j → spectralChartFloor m ≤ |spectralChartEigenvalue i z-spectralChartEigenvalue j z| := by
  simp only [spectralChartStratumSensor,le_min_iff,sub_nonneg,
    spectralChartPositiveSensor_nonneg_iff,jacobiGapSensor_nonneg_iff]

/-- A literal compact spectral stratum, including the floor boundaries. -/
noncomputable def spectralChartCompactStratum (n m : ℕ) : Set (MatrixDriver n → ℝ) :=
  {z | 0 ≤ spectralChartStratumSensor n m z}

theorem isCompact_spectralChartCompactStratum (n m : ℕ) :
    IsCompact (spectralChartCompactStratum n m) := by
  apply (isCompact_closedBall (0 : MatrixDriver n → ℝ) ((m:ℝ)+1)).of_isClosed_subset
    (isClosed_le continuous_const (continuous_spectralChartStratumSensor n m))
  intro z hz
  simpa only [Metric.mem_closedBall,dist_zero_right] using
    ((spectralChartStratumSensor_nonneg_iff z).mp hz).1

/-- Every compact stratum lies in the exact positive simple spectral locus. -/
theorem spectralChartCompactStratum_simple_positive {n m : ℕ}
    (z : MatrixDriver n → ℝ) (hz : z ∈ spectralChartCompactStratum n m) :
    Function.Injective (fun i => spectralChartEigenvalue i z) ∧
      ∀ i, 0 < spectralChartEigenvalue i z := by
  have hh := (spectralChartStratumSensor_nonneg_iff z).mp hz
  refine ⟨?_,fun i => (spectralChartFloor_pos m).trans_le (hh.2.1 i)⟩
  intro i j he
  by_contra hij
  have hgap := hh.2.2 i j hij
  change spectralChartEigenvalue i z = spectralChartEigenvalue j z at he
  rw [he,sub_self,abs_zero] at hgap
  exact (not_le_of_gt (spectralChartFloor_pos m)) hgap

theorem spectralChartCompactStratum_mono (n : ℕ) : Monotone (spectralChartCompactStratum n) := by
  intro m k hmk z hz
  have hh := (spectralChartStratumSensor_nonneg_iff z).mp hz
  have hcast : (m:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hmk 1
  have hfloor : spectralChartFloor k ≤ spectralChartFloor m :=
    one_div_le_one_div_of_le (by positivity) hcast
  exact (spectralChartStratumSensor_nonneg_iff z).mpr
    ⟨hh.1.trans hcast,fun i => hfloor.trans (hh.2.1 i),fun i j hij => hfloor.trans (hh.2.2 i j hij)⟩

/-- Every actual positive simple point eventually belongs to all strata in
the increasing compact exhaustion. This includes dimensions zero and one. -/
theorem spectralChartCompactStratum_eventually_mem {n : ℕ} (z : MatrixDriver n → ℝ)
    (hs : Function.Injective (fun i => spectralChartEigenvalue i z))
    (hp : ∀ i, 0 < spectralChartEigenvalue i z) :
    ∀ᶠ m in atTop, z ∈ spectralChartCompactStratum n m := by
  have hf : Tendsto spectralChartFloor atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hnorm : ∀ᶠ m : ℕ in atTop, ‖z‖ ≤ (m:ℝ)+1 := by
    apply eventually_atTop.mpr
    refine ⟨⌈‖z‖⌉₊,fun m hm => ?_⟩
    have ha := Nat.le_ceil ‖z‖
    have hb : (⌈‖z‖⌉₊:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  have hpos : ∀ᶠ m in atTop, ∀ i, spectralChartFloor m ≤ spectralChartEigenvalue i z :=
    Filter.eventually_all.mpr fun i =>
      (hf.eventually (eventually_lt_nhds (hp i))).mono fun _ h => h.le
  have hgap : ∀ᶠ m in atTop, ∀ i j, i ≠ j →
      spectralChartFloor m ≤ |spectralChartEigenvalue i z-spectralChartEigenvalue j z| := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · have hg : 0 < |spectralChartEigenvalue i z-spectralChartEigenvalue j z| :=
        abs_pos.mpr (sub_ne_zero.mpr (fun he => hij (hs he)))
      exact (hf.eventually (eventually_lt_nhds hg)).mono fun _ h _ => h.le
  filter_upwards [hnorm,hpos,hgap] with m hm hp hg
  exact (spectralChartStratumSensor_nonneg_iff z).mpr ⟨hm,hp,hg⟩

/-- All global cutoff/noise tests and positive denominator floors are
available on each whole compact stratum, not merely in a point chart. -/
theorem spectralChartCompactStratum_noise_chart (n m : ℕ) :
    ∃ (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ),
      (∀ i, 0 < ε i) ∧ (∀ i, ContDiff ℝ (WithTop.some (⊤:ℕ∞)) (g i) ∧ HasCompactSupport (g i)) ∧
      (∀ w ∈ spectralChartCompactStratum n m,
        Function.Injective (fun j => spectralChartEigenvalue j w) ∧
          ∀ i, ε i ≤ spectralChartEigenvalue i w ∧ g i =ᶠ[𝓝 w] spectralChartEigenvalue i) :=
  spectralChartEigenvalue_exists_compact_noise_chart _ (isCompact_spectralChartCompactStratum n m)
    (fun z hz => (spectralChartCompactStratum_simple_positive z hz).1)
    (fun z hz => (spectralChartCompactStratum_simple_positive z hz).2)

end GLNSpde
