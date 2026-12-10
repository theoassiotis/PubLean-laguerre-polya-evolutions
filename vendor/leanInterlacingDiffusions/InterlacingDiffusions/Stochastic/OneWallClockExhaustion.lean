module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetimeClockAdapters
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Actual wall-clock exhaustion and Borel–Cantelli exhaustion of possibly
nonmonotone one-wall approximation clocks. No wall moment is required. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions.Stochastic

/-- Globally separated continuous walls have no finite equality time. -/
theorem reflectedWallTouch_eq_top_of_separated {Ω : Type*}
    (l u : Ω → C(ℝ≥0, ℝ)) (hsep : ∀ ω t, l ω t < u ω t) (ω : Ω) :
    reflectedWallTouch l u ω = ⊤ := by
  have he : {t : ℝ≥0 | l ω t = u ω t} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact ne_of_lt (hsep ω t)
  rw [reflectedWallTouch, he, Set.image_empty]
  exact sInf_empty

/-- Actual bounded gap/norm clocks eventually exceed every finite horizon
for globally separated continuous walls, with no wall moment hypothesis. -/
theorem oneWallClock_eventually_covers_of_separated {Ω : Type*}
    (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    (hsep : ∀ ω t, l ω t < u ω t) (ω : Ω) (T : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, T < ywLifetimeClock l u M n ω := by
  obtain ⟨N, hN⟩ := ywLifetimeClock_eventually_covers_before_touch l u M ω
    (hsep ω 0) T (by rw [reflectedWallTouch_eq_top_of_separated l u hsep ω]; exact WithTop.coe_lt_top T)
  exact eventually_atTop.mpr ⟨N, hN⟩

/-- Borel–Cantelli with an eventual geometric bound. A finite initial set of
exceptions is discarded; event measurability and independence are unnecessary. -/
theorem ae_eventually_notMem_of_eventual_geometric {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : ℕ → Set Ω) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ᶠ n : ℕ in atTop, P (s n) ≤ C * (1 / 4 : ℝ≥0∞)^n) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ s n := by
  classical
  let v : ℕ → Set Ω := fun n => if P (s n) ≤ C * (1 / 4 : ℝ≥0∞)^n then s n else ∅
  have hv (n : ℕ) : P (v n) ≤ C * (1 / 4 : ℝ≥0∞)^n := by
    dsimp only [v]
    split_ifs with hn
    · exact hn
    · simp
  have hgeom : (∑' n : ℕ, C * (1 / 4 : ℝ≥0∞)^n) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    apply ENNReal.mul_ne_top hC
    apply ENNReal.inv_ne_top.mpr
    exact ne_of_gt (tsub_pos_of_lt (by norm_num : (1 / 4 : ℝ≥0∞) < 1))
  have hsum : (∑' n : ℕ, P (v n)) ≠ ∞ :=
    ne_top_of_le_ne_top hgeom (ENNReal.tsum_le_tsum hv)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, hbound] with n hn hb
  simpa only [v, ite_eq_left hb] using hn

/-- Geometric upper-hit tails give a common almost-sure event on which all
finite horizons are eventually strictly covered. Only natural horizons are
needed as tail inputs. There is no clock monotonicity assumption. -/
theorem ae_eventually_clock_gt_of_geometric_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (η : ℕ → Ω → ℝ≥0)
    (htail : ∀ k : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ n : ℕ in atTop, P {ω | η n ω ≤ (k : ℝ≥0)} ≤ C * (1 / 4 : ℝ≥0∞)^n) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n : ℕ in atTop, T < η n ω := by
  have hk (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (k : ℝ≥0) < η n ω := by
    obtain ⟨C, hC, hb⟩ := htail k
    simpa only [mem_ofPred_eq, not_le] using
      ae_eventually_notMem_of_eventual_geometric P (fun n => {ω | η n ω ≤ (k : ℝ≥0)}) C hC hb
  filter_upwards [ae_all_iff.mpr hk] with ω hω T
  obtain ⟨k, hkT⟩ := exists_nat_gt T
  exact (hω k).mono fun n hn => hkT.le.trans_lt hn

/-- Real inverse-square/geometric tail form used by the actual L² estimates.
No sign restriction on C is needed because the bound uses ENNReal.ofReal. -/
theorem ae_eventually_clock_gt_of_real_geometric_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (η : ℕ → Ω → ℝ≥0)
    (htail : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      P {ω | η n ω ≤ (k : ℝ≥0)} ≤ ENNReal.ofReal (C / (4 : ℝ)^n)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n : ℕ in atTop, T < η n ω := by
  apply ae_eventually_clock_gt_of_geometric_tail P η
  intro k
  obtain ⟨C, hb⟩ := htail k
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [hb] with n hn
  convert hn using 1
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  norm_num
  simp only [div_eq_mul_inv, ENNReal.inv_pow]

/-- The actual minimum wall/upper-hit clocks exhaust all finite times on a
common event, even when the minima are not monotone in the approximation index. -/
theorem oneWall_minClock_ae_eventually_covers {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    (hsep : ∀ ω t, l ω t < u ω t) (η : ℕ → Ω → ℝ≥0)
    (htail : ∀ k : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ n : ℕ in atTop, P {ω | η n ω ≤ (k : ℝ≥0)} ≤ C * (1 / 4 : ℝ≥0∞)^n) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      T < min (ywLifetimeClock l u M n ω) (η n ω) := by
  filter_upwards [ae_eventually_clock_gt_of_geometric_tail P η htail] with ω hω T
  filter_upwards [oneWallClock_eventually_covers_of_separated l u M hsep ω T, hω T]
    with n hn hη
  exact lt_min hn hη

end InterlacingDiffusions.Stochastic
