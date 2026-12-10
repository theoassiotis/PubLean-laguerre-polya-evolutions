module

public import HuaPickrell.AdditiveStrictStart
public import HuaPickrell.AdditiveContinuation
public import HuaPickrell.CoincidentStarts
public import HuaPickrell.FinitePaths
public import HuaPickrell.ShiftedBasis
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic

/-! Restarting the common-noise entrance limit from a countable family of strict rows. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology

namespace HuaPickrell

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private noncomputable def gapCap (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹

private theorem gapCap_pos (m : ℕ) : 0 < gapCap m := by unfold gapCap; positivity

private theorem gapCap_le_one (m : ℕ) : gapCap m ≤ 1 := by
  exact (inv_le_one₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr
    (by linarith only [Nat.cast_nonneg (α := ℝ) m])

private def restartRegion (m : ℕ) : Set (Chamber n) :=
  {z | 0 ≤ additiveExitSensor (gapCap m) m z.val}

private theorem measurableSet_restartRegion (m : ℕ) :
    MeasurableSet (restartRegion (n := n) m) :=
  (isClosed_le continuous_const ((continuous_additiveExitSensor _ _).comp continuous_subtype_val)).measurableSet

private def indexRow (n : ℕ) : Chamber n :=
  ⟨fun i => (i.val : ℝ), fun i j h => by
    change (i.val : ℝ) ≤ (j.val : ℝ)
    exact_mod_cast (show i.val ≤ j.val from h)⟩

private theorem indexRow_gap {i j : Fin n} (h : i < j) :
    (1 : ℝ) ≤ (indexRow n).val j - (indexRow n).val i := by
  have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
  change (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ)
  linarith only [h']

open scoped Classical in
private noncomputable def boundedRestartRow (m : ℕ) (z : Chamber n) : Chamber n :=
  if z ∈ restartRegion m then z else indexRow n

private theorem measurable_boundedRestartRow (m : ℕ) :
    Measurable (boundedRestartRow (n := n) m) := by
  classical
  change Measurable ((restartRegion m).piecewise id (fun _ => indexRow n))
  exact measurable_id.piecewise (measurableSet_restartRegion m) measurable_const

private theorem boundedRestartRow_safe (m : ℕ) (z : Chamber n) :
    additiveRadiusSq (boundedRestartRow m z).val ≤ max (m : ℝ) (additiveRadiusSq (indexRow n).val) ∧
      ∀ i j : Fin n, i < j → gapCap m ≤ (boundedRestartRow m z).val j - (boundedRestartRow m z).val i := by
  by_cases h : z ∈ restartRegion m
  · rw [boundedRestartRow, ite_eq_left h]
    obtain ⟨hRad, hGap⟩ := (additiveExitSensor_nonneg_iff (gapCap m) m z.val).mp h
    exact ⟨hRad.trans (le_max_left _ _), hGap⟩
  · rw [boundedRestartRow, ite_eq_right h]
    exact ⟨le_max_right _ _, fun i j hij => (gapCap_le_one m).trans (indexRow_gap hij)⟩

private theorem exists_boundedRestartRow_eq (z : Chamber n) (hz : Strict z) :
    ∃ m : ℕ, boundedRestartRow m z = z := by
  obtain ⟨η, hη, hg⟩ := exists_positive_uniform_gap z.val hz
  obtain ⟨m, hm⟩ := exists_nat_gt (max (additiveRadiusSq z.val) η⁻¹)
  have hRad := (le_max_left (additiveRadiusSq z.val) η⁻¹).trans hm.le
  have hinv : η⁻¹ ≤ (m : ℝ) + 1 := by
    linarith only [(le_max_right (additiveRadiusSq z.val) η⁻¹).trans hm.le]
  have hgap : gapCap m ≤ η := (inv_le_comm₀ hη (by positivity)).mp hinv
  have hmem : z ∈ restartRegion m := (additiveExitSensor_nonneg_iff _ _ _).mpr
    ⟨hRad, fun i j hij => hgap.trans (hg i j hij)⟩
  exact ⟨m, ite_eq_left hmem⟩

private theorem exists_boundedRestart (s : ℂ) (D : BrownianBasis n Ω μ)
    (Y : Time → Ω → Chamber n) (hYa : StronglyAdapted D.filtration Y) (r : Time) (m : ℕ) :
    ∃ Z : Time → Ω → Chamber n,
      IsAdditiveHPSolutionFrom s (D.shift r) (fun ω => boundedRestartRow m (Y r ω)) Z ∧
      ∀ᵐ ω ∂μ, ∀ t : Time, Strict (Z t ω) := by
  let R := max (m : ℝ) (additiveRadiusSq (indexRow n).val)
  have hR : 0 ≤ R := (additiveRadiusSq_nonneg (indexRow n).val).trans (le_max_right _ _)
  have ha : StronglyMeasurable[(D.shift r).filtration 0] (fun ω => boundedRestartRow m (Y r ω)) := by
    have hh : StronglyMeasurable[D.filtration r] (fun ω => boundedRestartRow m (Y r ω)) :=
      ((measurable_boundedRestartRow m).comp (hYa r).measurable).stronglyMeasurable
    have hF : (D.shift r).filtration 0 = D.filtration r := by
      rw [BrownianBasis.shift_filtration, add_zero]
    rw [hF]
    exact hh
  exact exists_strictAdditiveFrom s (D.shift r) _ ha (gapCap m) R (gapCap_pos m) hR
    (Eventually.of_forall fun ω => boundedRestartRow_safe m (Y r ω))

private def ratTime (q : ℚ) : Time := (q : ℝ).toNNReal

private theorem strict_time_before_rat (Y : Time → Chamber n) (hY : Continuous Y)
    (hs : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), Strict (Y u.toNNReal))
    {t : Time} (ht : 0 < t) : ∃ q : ℚ, ratTime q < t ∧ Strict (Y (ratTime q)) := by
  let J := Ioo (0 : ℝ) (t : ℝ)
  let U := J ∩ (fun u : ℝ => Y u.toNNReal) ⁻¹' {y | Strict y}
  have hU : IsOpen U := isOpen_Ioo.inter ((isOpen_setOf_strict n).preimage
    (hY.comp continuous_real_toNNReal))
  have hJ : volume J ≠ 0 := by
    rw [show J = Ioo (0 : ℝ) (t : ℝ) from rfl, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr (show 0 < (t : ℝ) from ht)).ne'
  have hRestr : volume.restrict J ≠ 0 := by
    intro h0
    apply hJ
    rw [← Measure.restrict_apply_univ, h0]
    simp
  let _ : NeBot (ae (volume.restrict J)) := ae_neBot.mpr hRestr
  have hAE : ∀ᵐ u ∂volume.restrict J, u ∈ U := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet J),
      ae_mono (Measure.restrict_mono (show J ⊆ Ioi (0 : ℝ) from fun _ h => h.1) le_rfl) hs] with u hu hs'
    exact ⟨hu, hs'⟩
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).exists_mem_open hU hAE.exists
  have hq0 : 0 < (q : ℝ) := hq.1.1
  have hqt : (q : ℝ) < (t : ℝ) := hq.1.2
  refine ⟨q, ?_, hq.2⟩
  change ((q : ℝ).toNNReal : ℝ) < (t : ℝ)
  simpa only [Real.coe_toNNReal _ hq0.le] using hqt

/-- The additive drift on a translated prefix is integrable and gives the translated integral. -/
theorem shift_additive_drift_data (s : ℂ) (Y : Time → Chamber n) (r t : Time) (i : Fin n)
    (hI : ∀ v : Time, IntervalIntegrable (fun u : ℝ => additiveParticleDrift s i (Y u.toNNReal))
      volume 0 (v : ℝ)) :
    IntervalIntegrable (fun u : ℝ => additiveParticleDrift s i (Y (r + u.toNNReal))) volume 0 (t : ℝ) ∧
      (∫ u in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (Y (r + u.toNNReal))) =
        ∫ u in Ioc (r : ℝ) ((r + t : Time) : ℝ), additiveParticleDrift s i (Y u.toNNReal) := by
  let F := fun u : ℝ => additiveParticleDrift s i (Y u.toNNReal)
  have he (u : ℝ) (hu : 0 ≤ u) : r + u.toNNReal = ((r : ℝ) + u).toNNReal := by
    rw [Real.toNNReal_add r.coe_nonneg hu, Real.toNNReal_coe]
  have h' : IntervalIntegrable (fun u : ℝ => F ((r : ℝ) + u)) volume 0 (t : ℝ) := by
    simpa only [NNReal.coe_add, sub_self, add_sub_cancel_left] using
      ((hI r).symm.trans (hI (r + t))).comp_add_left (r : ℝ)
  constructor
  · apply h'.congr_uIoo
    intro u hu
    rw [uIoo_of_le t.coe_nonneg] at hu
    change additiveParticleDrift s i (Y (((r : ℝ) + u).toNNReal)) =
      additiveParticleDrift s i (Y (r + u.toNNReal))
    rw [he u hu.1.le]
  · rw [← intervalIntegral.integral_of_le t.coe_nonneg,
      ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (le_self_add : r ≤ r + t))]
    calc
      _ = ∫ u in (0 : ℝ)..(t : ℝ), F ((r : ℝ) + u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le t.coe_nonneg] at hu
        change additiveParticleDrift s i (Y (r + u.toNNReal)) =
          additiveParticleDrift s i (Y (((r : ℝ) + u).toNNReal))
        rw [he u hu.1]
      _ = _ := by rw [intervalIntegral.integral_comp_add_left, add_zero, NNReal.coe_add]

open CoincidentStarts

/-- An almost-everywhere strict continuous entrance path admits a rational strict time
before any positive time. A countable family of strict restarts covers those times. -/
theorem entranceCandidate_strict_positive {s : ℂ} (D : BrownianBasis n Ω μ)
    {x : Chamber n} {Y : Time → Ω → Chamber n} (hY : IsAdditiveEntranceCandidate s D x Y) :
    ∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (Y t ω) := by
  choose Z hZ hStrict using fun (q : ℚ) (m : ℕ) =>
    exists_boundedRestart s D Y hY.adapted (ratTime q) m
  have hGood (q : ℚ) (m : ℕ) := ((hZ q m).initial).and
    ((hZ q m).continuous.and ((hZ q m).driftIntegrable.and ((hZ q m).equation.and (hStrict q m))))
  filter_upwards [hY.continuous, hY.strict, hY.driftIntegrable, hY.localEquation,
    ae_all_iff.mpr (fun q => ae_all_iff.mpr (hGood q))] with ω hYc hYs hYi hYeq hω
  intro t ht
  obtain ⟨q, hq, hYq⟩ := strict_time_before_rat (fun u => Y u ω) hYc hYs ht
  let r := ratTime q
  obtain ⟨m, hm⟩ := exists_boundedRestartRow_eq (Y r ω) hYq
  obtain ⟨hZ0, hZc, hZi, hZeq, hZs⟩ := hω q m
  let U := fun u => Y (r + u) ω
  let V := fun u => Z q m u ω
  let W := fun u (i : Fin n) => Real.sqrt 2 * (D.shift r).B i u ω
  have hUc : Continuous U := hYc.comp (continuous_const.add continuous_id)
  have h0 : U 0 = V 0 := by
    change Y (r + 0) ω = Z q m 0 ω
    rw [add_zero]
    exact (hZ0.trans hm).symm
  have hUi (u : Time) (i : Fin n) :=
    (shift_additive_drift_data s (fun v => Y v ω) r u i (fun v => hYi v i)).1
  have hUeq (u : Time) (hu : ∀ v ∈ Icc 0 u, Strict (U v)) (i : Fin n) :
      (U u).val i = (U 0).val i + (W u i - W 0 i) +
        ∫ v in Ioc (0 : ℝ) (u : ℝ), additiveParticleDrift s i (U v.toNNReal) := by
    have hSeg (v : Time) (hv : v ∈ Icc r (r + u)) : Strict (Y v ω) := by
      have hAdd : r + (v - r) = v := add_tsub_cancel_of_le hv.1
      have hLe : v - r ≤ u := tsub_le_iff_right.mpr (by simpa only [add_comm r u] using hv.2)
      have hs := hu (v - r) ⟨bot_le, hLe⟩
      simpa only [U, hAdd] using hs
    have hh := hYeq r (r + u) le_self_add hSeg i
    change (Y (r + u) ω).val i = (Y (r + 0) ω).val i + (W u i - W 0 i) + _
    rw [(shift_additive_drift_data s (fun v => Y v ω) r u i (fun v => hYi v i)).2]
    simpa only [W, BrownianBasis.shift_B_zero, BrownianBasis.shift_B, add_zero, sub_self, mul_zero,
      sub_zero] using hh
  have hVeq (u : Time) (i : Fin n) :
      (V u).val i = (V 0).val i + (W u i - W 0 i) +
        ∫ v in Ioc (0 : ℝ) (u : ℝ), additiveParticleDrift s i (V v.toNNReal) := by
    change (Z q m u ω).val i = (Z q m 0 ω).val i + (W u i - W 0 i) + _
    rw [hZ0]
    have hv := hZeq u i
    simpa only [W, mul_sub] using hv
  have hU := (AdditiveContinuation.eq_and_strict_of_strict_comparison s hUc hZc W h0 hZs
    hUi hZi hUeq hVeq).2 (t - r)
  have hAdd : r + (t - r) = t := add_tsub_cancel_of_le hq.le
  simpa only [U, hAdd] using hU

universe u

theorem strictAdditiveExistenceInput : StrictAdditiveExistenceInput.{u} := by
  intro s n _ Ω _ μ _ D x hx
  obtain ⟨Y, hY, _⟩ := exists_strictAdditive s D x hx
  exact ⟨Y, hY⟩

theorem candidateEntranceInput : CandidateEntranceInput.{u} := by
  intro s n _ Ω _ μ _ D x Y hY
  exact entranceCandidate_strict_positive D hY



theorem singularStartInput : SingularStartInput.{u} :=
  singularStartInput_of_strict_and_candidateEntrance strictAdditiveExistenceInput candidateEntranceInput

end HuaPickrell
