module

public import HuaPickrell.AdditiveEuler
public import LaguerreEvolution.Internal.PredictableStepApproximation
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Uniform-grid additive Euler convergence and continuous localization tests.
The ODE estimate is the receiving project's checked discrete Gronwall theorem. -/

@[expose] public section

open Filter Set
open scoped NNReal BigOperators Topology

namespace HuaPickrell
namespace EulerPathTests

open AdditiveEuler
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

noncomputable def uniformStep (T : Time) (m : ℕ) : Time := T / (m + 1)

noncomputable def gridPath (b : Row n → Row n) (x : Row n) (W : Field n)
    (T : Time) (m j : ℕ) : Row n := iterate b (uniformStep T m) x W j

theorem gridTime_eq (T : Time) (m j : ℕ) :
    uniformItoTime T m j = (j : Time) * uniformStep T m := by
  unfold uniformItoTime uniformStep
  ring

theorem uniformStep_tendsto_zero (T : Time) :
    Tendsto (fun m => (uniformStep T m : ℝ)) atTop (𝓝 0) := by
  simpa [uniformStep, div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)

/-- The existing global Euler estimate controls every prefix grid point with
the same modulus and the same deterministic horizon. -/
theorem uniform_prefix_error_bound {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (h : Time) (q : ℕ), (q : Time) * h ≤ T → (h : ℝ) < δ →
      ∀ j ≤ q, ‖iterate b h x W j - X ((j : Time) * h)‖ ≤
        ((T : ℝ) * ε) * Real.exp ((T : ℝ) * L) := by
  obtain ⟨δ, hδ, hbound⟩ := hX.uniform_error_bound hb hε
  refine ⟨δ, hδ, fun h q hq hh j hj => ?_⟩
  have hjT : (j : Time) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.prop).trans hq
  apply (hbound h j hjT hh).trans
  have hjTR : (j : ℝ) * (h : ℝ) ≤ (T : ℝ) := by exact_mod_cast hjT
  gcongr

/-- Fixed-grid convergence is uniform over all `0≤j≤m+1`, including both endpoints. -/
theorem uniform_grid_convergence {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b) :
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ j ≤ m + 1,
      ‖gridPath b x W T m j - X (uniformItoTime T m j)‖ < ε := by
  intro ε hε
  let K : ℝ := (T : ℝ) * Real.exp ((T : ℝ) * L)
  have hK : 0 ≤ K := by positivity
  let η := ε / (K + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hbound⟩ := uniform_prefix_error_bound hX hb hη
  filter_upwards [(uniformStep_tendsto_zero T).eventually (gt_mem_nhds hδ)] with m hm
  intro j hj
  have hlast : ((m + 1 : ℕ) : Time) * uniformStep T m = T := by
    rw [← gridTime_eq, uniformItoTime_last]
  have h := hbound (uniformStep T m) (m + 1) hlast.le hm j hj
  change ‖iterate b (uniformStep T m) x W j - X (uniformItoTime T m j)‖ < ε
  rw [gridTime_eq]
  calc
    _ ≤ ((T : ℝ) * η) * Real.exp ((T : ℝ) * L) := h
    _ = η * K := by dsimp only [K]; ring
    _ < ε := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < K + 1)]
      nlinarith

/-- Every continuous time is within one mesh width of an actual grid point. -/
theorem grid_dense (T : Time) (m : ℕ) (t : Time) (ht : t ≤ T) :
    ∃ j ≤ m + 1, dist (uniformItoTime T m j) t ≤ (uniformStep T m : ℝ) := by
  by_cases h0 : t = 0
  · subst t
    exact ⟨0, by omega, by simp [uniformItoTime_zero]⟩
  · have ht0 : 0 < (t : ℝ) := by exact_mod_cast pos_of_ne_zero h0
    obtain ⟨j, hj, hleft, hright⟩ := uniformItoTime_cover T m
      (show (t : ℝ) ∈ Ioc (0 : ℝ) (T : ℝ) from ⟨ht0, ht⟩)
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    refine ⟨j, by omega, ?_⟩
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleft.le)]
    rw [neg_sub]
    rw [uniformItoTime_next] at hright
    change (t : ℝ) - uniformItoTime T m j ≤ _
    dsimp only [uniformStep]
    push_cast
    linarith only [hright]

/-- Every globally Lipschitz scalar sensor inherits the uniform grid estimate. -/
theorem sensor_grid_convergence {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b)
    (φ : Row n → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ j ≤ m + 1,
      dist (φ (gridPath b x W T m j)) (φ (X (uniformItoTime T m j))) < ε := by
  intro ε hε
  let η := ε / ((K : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [uniform_grid_convergence hX hb η hη] with m hm
  intro j hj
  have hh := hφ.dist_le_mul (gridPath b x W T m j) (X (uniformItoTime T m j))
  rw [dist_eq_norm] at hh
  calc
    _ ≤ (K : ℝ) * ‖gridPath b x W T m j - X (uniformItoTime T m j)‖ := hh
    _ ≤ (K : ℝ) * η := mul_le_mul_of_nonneg_left (hm j hj).le K.coe_nonneg
    _ < ε := by
      dsimp only [η]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (K : ℝ) + 1)]
      nlinarith

/-- In addition to the grid-to-path estimate, every exact path value has a
nearby Euler grid value, uniformly over the whole deterministic time interval. -/
theorem sensor_history_approximation {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b)
    (φ : Row n → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
      (∀ j ≤ m + 1, dist (φ (gridPath b x W T m j)) (φ (X (uniformItoTime T m j))) < ε) ∧
      (∀ t ≤ T, ∃ j ≤ m + 1, dist (φ (gridPath b x W T m j)) (φ (X t)) < ε) := by
  intro ε hε
  have hc := hφ.continuous.comp hX.1
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Icc (0 : Time) T)).uniformContinuousOn_of_continuous hc.continuousOn)
    (ε / 2) (by positivity)
  filter_upwards [sensor_grid_convergence hX hb φ hφ ε hε,
    sensor_grid_convergence hX hb φ hφ (ε / 2) (by positivity),
    (uniformStep_tendsto_zero T).eventually (gt_mem_nhds hδ)] with m hm hhalf hstep
  refine ⟨hm, fun t ht => ?_⟩
  obtain ⟨j, hj, hd⟩ := grid_dense T m t ht
  refine ⟨j, hj, ?_⟩
  have htime := hmod (uniformItoTime T m j) ⟨bot_le, uniformItoTime_le T m j hj⟩
    t ⟨bot_le, ht⟩ (hd.trans_lt hstep)
  simp only [Function.comp_def] at htime
  exact (dist_triangle _ (φ (X (uniformItoTime T m j))) _).trans_lt
    (by linarith only [hhalf j hj, htime])

/-- Tolerance-straddled lower and upper survival tests. The same event in the
mesh works for every threshold, with no assumption about boundary hitting. -/
theorem sensor_survival_straddled {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b)
    (φ : Row n → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ r : ℝ,
      ((∀ t ≤ T, r + ε ≤ φ (X t)) → ∀ j ≤ m + 1, r ≤ φ (gridPath b x W T m j)) ∧
      ((∀ j ≤ m + 1, r + ε ≤ φ (gridPath b x W T m j)) → ∀ t ≤ T, r ≤ φ (X t)) ∧
      ((∀ t ≤ T, φ (X t) ≤ r - ε) → ∀ j ≤ m + 1, φ (gridPath b x W T m j) ≤ r) ∧
      ((∀ j ≤ m + 1, φ (gridPath b x W T m j) ≤ r - ε) → ∀ t ≤ T, φ (X t) ≤ r) := by
  intro ε hε
  filter_upwards [sensor_history_approximation hX hb φ hφ ε hε] with m hm
  intro r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h j hj
    have ha := h _ (uniformItoTime_le T m j hj)
    have hd := hm.1 j hj
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    linarith only [ha, hd.2]
  · intro h t ht
    obtain ⟨j, hj, hd⟩ := hm.2 t ht
    have ha := h j hj
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    linarith only [ha, hd.1]
  · intro h j hj
    have ha := h _ (uniformItoTime_le T m j hj)
    have hd := hm.1 j hj
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    linarith only [ha, hd.1]
  · intro h t ht
    obtain ⟨j, hj, hd⟩ := hm.2 t ht
    have ha := h j hj
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    linarith only [ha, hd.2]

noncomputable def gridMaximum (φ : Row n → ℝ) (b : Row n → Row n) (x : Row n)
    (W : Field n) (T : Time) (m : ℕ) : ℝ :=
  (Finset.range (m + 2)).sup' (by simp) (fun j => φ (gridPath b x W T m j))

noncomputable def gridMinimum (φ : Row n → ℝ) (b : Row n → Row n) (x : Row n)
    (W : Field n) (T : Time) (m : ℕ) : ℝ :=
  (Finset.range (m + 2)).inf' (by simp) (fun j => φ (gridPath b x W T m j))

noncomputable def pathMaximum (φ : Row n → ℝ) (X : Time → Row n) (T : Time) : ℝ :=
  sSup ((fun t => φ (X t)) '' Icc 0 T)

noncomputable def pathMinimum (φ : Row n → ℝ) (X : Time → Row n) (T : Time) : ℝ :=
  sInf ((fun t => φ (X t)) '' Icc 0 T)

/-- Finite Euler-grid maxima converge to the literal continuous-path maximum. -/
theorem gridMaximum_tendsto {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b)
    (φ : Row n → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    Tendsto (gridMaximum φ b x W T) atTop (𝓝 (pathMaximum φ X T)) := by
  obtain ⟨t₀, ht₀, heq, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) T)).exists_sSup_image_eq_and_ge
    (show (Icc (0 : Time) T).Nonempty from ⟨0, bot_le, bot_le⟩)
    (hφ.continuous.comp hX.1).continuousOn
  simp only [Function.comp_def] at heq hmax
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (sensor_history_approximation hX hb φ hφ ε hε)
  refine ⟨N, fun m hm => ?_⟩
  have happrox := hN m hm
  have hupper : gridMaximum φ b x W T m < pathMaximum φ X T + ε := by
    apply (Finset.sup'_lt_iff (by simp)).mpr
    intro j hj
    have hj' : j ≤ m + 1 := by have := Finset.mem_range.mp hj; omega
    have hd := happrox.1 j hj'
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    have hle := hmax (uniformItoTime T m j) ⟨bot_le, uniformItoTime_le T m j hj'⟩
    change sSup _ = φ (X t₀) at heq
    change φ (gridPath b x W T m j) < sSup _ + ε
    rw [heq]
    linarith only [hd.1, hle]
  obtain ⟨j, hj, hd⟩ := happrox.2 t₀ ht₀.2
  have hjmem : j ∈ Finset.range (m + 2) := by simp only [Finset.mem_range]; omega
  have hle : φ (gridPath b x W T m j) ≤ gridMaximum φ b x W T m := by
    unfold gridMaximum
    exact Finset.le_sup' (fun k => φ (gridPath b x W T m k)) hjmem
  rw [Real.dist_eq, abs_sub_lt_iff] at hd
  have hlower : pathMaximum φ X T < gridMaximum φ b x W T m + ε := by
    change sSup _ < _
    rw [heq]
    linarith only [hd.2, hle]
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith only [hupper, hlower]

/-- Finite Euler-grid minima converge to the literal continuous-path minimum. -/
theorem gridMinimum_tendsto {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b)
    (φ : Row n → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    Tendsto (gridMinimum φ b x W T) atTop (𝓝 (pathMinimum φ X T)) := by
  obtain ⟨t₀, ht₀, heq, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) T)).exists_sInf_image_eq_and_le
    (show (Icc (0 : Time) T).Nonempty from ⟨0, bot_le, bot_le⟩)
    (hφ.continuous.comp hX.1).continuousOn
  simp only [Function.comp_def] at heq hmin
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (sensor_history_approximation hX hb φ hφ ε hε)
  refine ⟨N, fun m hm => ?_⟩
  have happrox := hN m hm
  have hlower : pathMinimum φ X T - ε < gridMinimum φ b x W T m := by
    apply (Finset.lt_inf'_iff (by simp)).mpr
    intro j hj
    have hj' : j ≤ m + 1 := by have := Finset.mem_range.mp hj; omega
    have hd := happrox.1 j hj'
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    have hle := hmin (uniformItoTime T m j) ⟨bot_le, uniformItoTime_le T m j hj'⟩
    change sInf _ = φ (X t₀) at heq
    change sInf _ - ε < φ (gridPath b x W T m j)
    rw [heq]
    linarith only [hd.2, hle]
  obtain ⟨j, hj, hd⟩ := happrox.2 t₀ ht₀.2
  have hjmem : j ∈ Finset.range (m + 2) := by simp only [Finset.mem_range]; omega
  have hle : gridMinimum φ b x W T m ≤ φ (gridPath b x W T m j) := by
    unfold gridMinimum
    exact Finset.inf'_le (fun k => φ (gridPath b x W T m k)) hjmem
  rw [Real.dist_eq, abs_sub_lt_iff] at hd
  have hupper : gridMinimum φ b x W T m < pathMinimum φ X T + ε := by
    change _ < sInf _ + ε
    rw [heq]
    linarith only [hd.1, hle]
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith only [hupper, hlower]

noncomputable def pairGap (i j : Fin n) (z : Row n) : ℝ := z j - z i

theorem pairGap_lipschitz (i j : Fin n) : LipschitzWith 2 (pairGap i j) := by
  have hj : LipschitzWith 1 (fun z : Row n => z j) := LipschitzWith.eval j
  have hi : LipschitzWith 1 (fun z : Row n => z i) := LipschitzWith.eval i
  convert hj.sub hi using 1
  · norm_num
  · rfl

theorem rowNorm_lipschitz : LipschitzWith 1 (fun z : Row n => ‖z‖) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using abs_norm_sub_norm_le u v

theorem grid_gap_minimum_tendsto {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b) (i j : Fin n) :
    Tendsto (gridMinimum (pairGap i j) b x W T) atTop (𝓝 (pathMinimum (pairGap i j) X T)) :=
  gridMinimum_tendsto hX hb _ (pairGap_lipschitz i j)

theorem grid_norm_maximum_tendsto {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b) :
    Tendsto (gridMaximum (fun z => ‖z‖) b x W T) atTop (𝓝 (pathMaximum (fun z => ‖z‖) X T)) :=
  gridMaximum_tendsto hX hb _ rowNorm_lipschitz

abbrev HistorySummary (n : ℕ) := ℝ × (Fin n → Fin n → ℝ)

noncomputable def gridSummary (b : Row n → Row n) (x : Row n) (W : Field n)
    (T : Time) (m : ℕ) : HistorySummary n :=
  (gridMaximum (fun z => ‖z‖) b x W T m, fun i j => gridMinimum (pairGap i j) b x W T m)

noncomputable def pathSummary (X : Time → Row n) (T : Time) : HistorySummary n :=
  (pathMaximum (fun z => ‖z‖) X T, fun i j => pathMinimum (pairGap i j) X T)

/-- Every continuous test of the maximum norm and all pair-gap minima has the
correct deterministic path-history limit. -/
theorem continuous_history_test_tendsto {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b)
    (χ : HistorySummary n → ℝ) (hχ : Continuous χ) :
    Tendsto (fun m => χ (gridSummary b x W T m)) atTop (𝓝 (χ (pathSummary X T))) := by
  apply hχ.continuousAt.tendsto.comp
  exact (grid_norm_maximum_tendsto hX hb).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => grid_gap_minimum_tendsto hX hb i j)

noncomputable def unitRamp (r : ℝ) : ℝ := max 0 (min 1 r)

theorem continuous_unitRamp : Continuous unitRamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem unitRamp_nonneg (r : ℝ) : 0 ≤ unitRamp r := le_max_left _ _

theorem unitRamp_le_one (r : ℝ) : unitRamp r ≤ 1 := max_le (by norm_num) (min_le_left _ _)

theorem unitRamp_eq_one {r : ℝ} (hr : 1 ≤ r) : unitRamp r = 1 := by
  simp only [unitRamp, min_eq_left hr, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem unitRamp_eq_zero {r : ℝ} (hr : r ≤ 0) : unitRamp r = 0 :=
  max_eq_left ((min_le_right _ _).trans hr)

/-- A continuous survival cutoff for the compact strict row region
`‖z‖≤R`, with every ordered gap at least `ε`. It has transition width `δ`. -/
noncomputable def historyCutoff (ε R δ : ℝ) (S : HistorySummary n) : ℝ :=
  unitRamp ((R - S.1) / δ) *
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), unitRamp ((S.2 i j - ε) / δ)

theorem continuous_historyCutoff (ε R δ : ℝ) : Continuous (historyCutoff (n := n) ε R δ) := by
  apply Continuous.mul
  · exact continuous_unitRamp.comp ((continuous_const.sub continuous_fst).div_const δ)
  · exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      continuous_unitRamp.comp (show Continuous (fun S : HistorySummary n => (S.2 i j - ε) / δ) by fun_prop)

theorem historyCutoff_mem_Icc (ε R δ : ℝ) (S : HistorySummary n) :
    historyCutoff ε R δ S ∈ Icc (0 : ℝ) 1 := by
  have hp0 : 0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), unitRamp ((S.2 i j - ε) / δ) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => unitRamp_nonneg _
  have hp1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), unitRamp ((S.2 i j - ε) / δ)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun j _ => unitRamp_nonneg _)
      (fun i _ => Finset.prod_le_one₀ (fun j _ => unitRamp_nonneg _) (fun j _ => unitRamp_le_one _))
  refine ⟨mul_nonneg (unitRamp_nonneg _) hp0, ?_⟩
  exact (mul_le_mul_of_nonneg_left hp1 (unitRamp_nonneg _)).trans
    (by simpa only [mul_one] using unitRamp_le_one ((R - S.1) / δ))

theorem historyCutoff_eq_one {ε R δ : ℝ} (hδ : 0 < δ) (S : HistorySummary n)
    (hnorm : S.1 ≤ R - δ) (hgap : ∀ i j : Fin n, i < j → ε + δ ≤ S.2 i j) :
    historyCutoff ε R δ S = 1 := by
  have hn : unitRamp ((R - S.1) / δ) = 1 := unitRamp_eq_one ((le_div_iff₀ hδ).mpr (by linarith))
  rw [historyCutoff, hn, one_mul]
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j hj
  apply unitRamp_eq_one
  apply (le_div_iff₀ hδ).mpr
  have hg := hgap i j (Finset.mem_filter.mp hj).2
  linarith

theorem historyCutoff_eq_zero_of_norm {ε R δ : ℝ} (hδ : 0 < δ) (S : HistorySummary n)
    (hnorm : R ≤ S.1) : historyCutoff ε R δ S = 0 := by
  have hn : unitRamp ((R - S.1) / δ) = 0 :=
    unitRamp_eq_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnorm) hδ.le)
  rw [historyCutoff, hn, zero_mul]

theorem historyCutoff_eq_zero_of_gap {ε R δ : ℝ} (hδ : 0 < δ) (S : HistorySummary n)
    (i j : Fin n) (hij : i < j) (hgap : S.2 i j ≤ ε) : historyCutoff ε R δ S = 0 := by
  have hg : unitRamp ((S.2 i j - ε) / δ) = 0 :=
    unitRamp_eq_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgap) hδ.le)
  unfold historyCutoff
  rw [Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) hg), mul_zero]

theorem historyCutoff_tendsto {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b) (ε R δ : ℝ) :
    Tendsto (fun m => historyCutoff ε R δ (gridSummary b x W T m)) atTop
      (𝓝 (historyCutoff ε R δ (pathSummary X T))) :=
  continuous_history_test_tendsto hX hb _ (continuous_historyCutoff ε R δ)

theorem pathMaximum_le_iff (φ : Row n → ℝ) (hφ : Continuous φ)
    (X : Time → Row n) (hX : Continuous X) (T : Time) (r : ℝ) :
    pathMaximum φ X T ≤ r ↔ ∀ t ≤ T, φ (X t) ≤ r := by
  have hc := (isCompact_Icc : IsCompact (Icc (0 : Time) T)).image (hφ.comp hX)
  have hne : ((fun t => φ (X t)) '' Icc (0 : Time) T).Nonempty := ⟨_, 0, ⟨bot_le, bot_le⟩, rfl⟩
  constructor
  · intro h t ht
    exact (le_csSup hc.bddAbove (show φ (X t) ∈ (fun t => φ (X t)) '' Icc 0 T from
      ⟨t, ⟨bot_le, ht⟩, rfl⟩)).trans h
  · intro h
    apply csSup_le hne
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht.2

theorem le_pathMinimum_iff (φ : Row n → ℝ) (hφ : Continuous φ)
    (X : Time → Row n) (hX : Continuous X) (T : Time) (r : ℝ) :
    r ≤ pathMinimum φ X T ↔ ∀ t ≤ T, r ≤ φ (X t) := by
  have hc := (isCompact_Icc : IsCompact (Icc (0 : Time) T)).image (hφ.comp hX)
  have hne : ((fun t => φ (X t)) '' Icc (0 : Time) T).Nonempty := ⟨_, 0, ⟨bot_le, bot_le⟩, rfl⟩
  constructor
  · intro h t ht
    exact h.trans (csInf_le hc.bddBelow (show φ (X t) ∈ (fun t => φ (X t)) '' Icc 0 T from
      ⟨t, ⟨bot_le, ht⟩, rfl⟩))
  · intro h
    apply le_csInf hne
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht.2

/-- The cutoff is exactly one on histories that remain in the compact strict
subdomain with the specified margin throughout the continuous time interval. -/
theorem historyCutoff_path_eq_one {ε R δ : ℝ} (hδ : 0 < δ)
    (X : Time → Row n) (hX : Continuous X) (T : Time)
    (hnorm : ∀ t ≤ T, ‖X t‖ ≤ R - δ)
    (hgap : ∀ t ≤ T, ∀ i j : Fin n, i < j → ε + δ ≤ X t j - X t i) :
    historyCutoff ε R δ (pathSummary X T) = 1 := by
  apply historyCutoff_eq_one hδ
  · exact (pathMaximum_le_iff _ continuous_norm X hX T _).mpr hnorm
  · intro i j hij
    exact (le_pathMinimum_iff (pairGap i j) (pairGap_lipschitz i j).continuous X hX T _).mpr
      (fun t ht => hgap t ht i j hij)

def rowRegion (ε R : ℝ) (z : Row n) : Prop :=
  ‖z‖ ≤ R ∧ ∀ i j : Fin n, i < j → ε ≤ z j - z i

def pathSurvives (ε R : ℝ) (X : Time → Row n) (T : Time) : Prop :=
  ∀ t ≤ T, rowRegion ε R (X t)

def gridSurvives (ε R : ℝ) (b : Row n → Row n) (x : Row n) (W : Field n)
    (T : Time) (m : ℕ) : Prop := ∀ j ≤ m + 1, rowRegion ε R (gridPath b x W T m j)

/-- A uniform tolerance sandwich for all pair gaps and the norm, simultaneously.
This avoids asserting convergence of a discontinuous boundary-hit indicator. -/
theorem compact_survival_straddled {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b) :
    ∀ η > 0, ∀ᶠ m : ℕ in atTop, ∀ ε R : ℝ,
      (pathSurvives (ε + η) (R - η) X T → gridSurvives ε R b x W T m) ∧
      (gridSurvives (ε + η) (R - η) b x W T m → pathSurvives ε R X T) := by
  intro η hη
  have hnorm := sensor_survival_straddled hX hb (fun z => ‖z‖) rowNorm_lipschitz η hη
  have hgap : ∀ᶠ m : ℕ in atTop, ∀ i j : Fin n, ∀ r : ℝ,
      ((∀ t ≤ T, r + η ≤ pairGap i j (X t)) → ∀ k ≤ m + 1, r ≤ pairGap i j (gridPath b x W T m k)) ∧
      ((∀ k ≤ m + 1, r + η ≤ pairGap i j (gridPath b x W T m k)) → ∀ t ≤ T, r ≤ pairGap i j (X t)) ∧
      ((∀ t ≤ T, pairGap i j (X t) ≤ r - η) → ∀ k ≤ m + 1, pairGap i j (gridPath b x W T m k) ≤ r) ∧
      ((∀ k ≤ m + 1, pairGap i j (gridPath b x W T m k) ≤ r - η) → ∀ t ≤ T, pairGap i j (X t) ≤ r) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      sensor_survival_straddled hX hb (pairGap i j) (pairGap_lipschitz i j) η hη
  filter_upwards [hnorm, hgap] with m hn hg
  intro ε R
  constructor
  · intro h k hk
    refine ⟨(hn R).2.2.1 (fun t ht => (h t ht).1) k hk, ?_⟩
    intro i j hij
    exact (hg i j ε).1 (fun t ht => (h t ht).2 i j hij) k hk
  · intro h t ht
    refine ⟨(hn R).2.2.2 (fun k hk => (h k hk).1) t ht, ?_⟩
    intro i j hij
    exact (hg i j ε).2.1 (fun k hk => (h k hk).2 i j hij) t ht

theorem rowRegion_strict {ε R : ℝ} (hε : 0 < ε) {z : Row n} (hz : rowRegion ε R z) :
    StrictMono z := fun i j hij => sub_pos.mp (hε.trans_le (hz.2 i j hij))

theorem isCompact_rowRegion (ε R : ℝ) : IsCompact {z : Row n | rowRegion ε R z} := by
  have hc : IsClosed {z : Row n | rowRegion ε R z} := by
    unfold rowRegion
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _h =>
        isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply i)))
  apply (isCompact_closedBall (0 : Row n) R).of_isClosed_subset hc
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1

end EulerPathTests
end HuaPickrell
