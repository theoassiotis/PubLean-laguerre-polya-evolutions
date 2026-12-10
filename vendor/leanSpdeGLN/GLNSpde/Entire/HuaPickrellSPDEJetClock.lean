import GLNSpde.Entire.HuaPickrellSPDEJetPrimitive
import ISDE.Probability.GoodHittingLevels
import Mathlib.Topology.ContinuousMap.Compact

/-! One raw bounded clock for both spectral sites, both conjugates, the
compact discs used for Cauchy formulas, and a continuous safety margin. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Metric
open scoped NNReal ComplexConjugate

namespace GLNSpde
open Draft LaguerreGeneral.Internal

private abbrev HPJetDiscUnion (z w : ℂ) (ρ : ℝ) := hpJetSpectralSet z w ρ

private theorem isCompact_hpJetSpectralSet (z w : ℂ) (ρ : ℝ) :
    IsCompact (hpJetSpectralSet z w ρ) :=
  (((isCompact_closedBall z ρ).union (isCompact_closedBall w ρ)).union
    (isCompact_closedBall (conj z) ρ)).union (isCompact_closedBall (conj w) ρ)

private instance hpJetDiscUnion_compact (z w : ℂ) (ρ : ℝ) : CompactSpace (HPJetDiscUnion z w ρ) :=
  isCompact_iff_compactSpace.mp (isCompact_hpJetSpectralSet z w ρ)

/-- The minimum absolute value on the four closed jet discs. -/
def hpJetFloor (z w : ℂ) (ρ : ℝ) (f : LP (1/2)) : ℝ :=
  sInf ((fun u : ℂ => ‖f.1.1 u‖) '' hpJetSpectralSet z w ρ)

theorem continuous_hpJetFloor (z w : ℂ) (ρ : ℝ) : Continuous (hpJetFloor z w ρ) :=
  (isCompact_hpJetSpectralSet z w ρ).continuous_sInf
    (continuous_entire_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).norm

theorem hpJetFloor_le {z w : ℂ} {ρ : ℝ} (f : LP (1/2)) {u : ℂ}
    (hu : u ∈ hpJetSpectralSet z w ρ) : hpJetFloor z w ρ f ≤ ‖f.1.1 u‖ :=
  csInf_le ⟨0, fun _ ⟨v, _, hv⟩ => hv ▸ norm_nonneg (f.1.1 v)⟩ (mem_image_of_mem _ hu)

theorem hpJetFloor_pos_iff {z w : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (f : LP (1/2)) :
    0 < hpJetFloor z w ρ f ↔ ∀ u ∈ hpJetSpectralSet z w ρ, f.1.1 u ≠ 0 := by
  have hne : (hpJetSpectralSet z w ρ).Nonempty :=
    ⟨z, hpJetSpectralSet_contains (by simp [hpJetCenters]) (Metric.mem_closedBall_self hρ)⟩
  unfold hpJetFloor
  rw [(isCompact_hpJetSpectralSet z w ρ).lt_sInf_iff_of_continuous hne
    (f.1.1.continuous.norm.continuousOn) 0]
  simp only [norm_pos_iff]

private def hpJetNoiseRestrict (z w : ℂ) (ρ : ℝ) (f : Entire) : C(HPJetDiscUnion z w ρ, ℂ) :=
  f.1.comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem continuous_hpJetNoiseRestrict (z w : ℂ) (ρ : ℝ) :
    Continuous (hpJetNoiseRestrict z w ρ) :=
  (ContinuousMap.uniformContinuous_comp_left
    (⟨Subtype.val, continuous_subtype_val⟩ : C(HPJetDiscUnion z w ρ, ℂ))).continuous.comp
    continuous_subtype_val

private def hpJetBracketRestrict (z w : ℂ) (ρ : ℝ) (B : C(ℂ × ℂ, ℂ)) :
    C(HPJetDiscUnion z w ρ × HPJetDiscUnion z w ρ, ℂ) :=
  B.comp ⟨fun q => (q.1.val, q.2.val),
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)⟩

private theorem continuous_hpJetBracketRestrict (z w : ℂ) (ρ : ℝ) :
    Continuous (hpJetBracketRestrict z w ρ) :=
  (ContinuousMap.uniformContinuous_comp_left
    (⟨fun q => (q.1.val, q.2.val), (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩ :
      C(HPJetDiscUnion z w ρ × HPJetDiscUnion z w ρ, ℂ × ℂ))).continuous

private def hpJetDriftCap (s z w : ℂ) (f : LP (1/2)) : ℝ :=
  ∑ i : HPJetIndex, ‖hpSpectralJetDrift s z w i f‖

private def hpJetCovarianceCap (z w : ℂ) (f : LP (1/2)) : ℝ :=
  ∑ i : HPJetIndex, ∑ j : HPJetIndex, ‖hpSpectralJetRealCovariance z w i j f‖

private theorem continuous_hpJetDriftCap (s z w : ℂ) : Continuous (hpJetDriftCap s z w) :=
  continuous_finsetSum _ fun i _ => (continuous_hpSpectralJetDrift s z w i).norm

private theorem continuous_hpJetCovarianceCap (z w : ℂ) : Continuous (hpJetCovarianceCap z w) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_hpSpectralJetRealCovariance z w i j).norm

private def hpJetSize (s z w : ℂ) (ρ : ℝ) (t : Time) (p : HPJetPath) : ℝ :=
  max ‖hpJetNoiseRestrict z w ρ (hpResidualPath s p t)‖
    (max ‖hpJetBracketRestrict z w ρ (hpJetBracketAt t p)‖
      (max (hpJetDriftCap s z w (p t)) (hpJetCovarianceCap z w (p t))))

private theorem continuous_hpJetSize_path (s z w : ℂ) (ρ : ℝ) (p : HPJetPath) :
    Continuous (fun t => hpJetSize s z w ρ t p) := by
  unfold hpJetSize
  exact ((continuous_hpJetNoiseRestrict z w ρ).comp (hpResidualPath s p).continuous).norm.max
    (((continuous_hpJetBracketRestrict z w ρ).comp (continuous_hpJetBracketAt_path p)).norm.max
      (((continuous_hpJetDriftCap s z w).comp p.continuous).max
        ((continuous_hpJetCovarianceCap z w).comp p.continuous)))

private theorem stronglyAdapted_hpJetSize (s z w : ℂ) (ρ : ℝ) :
    StronglyAdapted pathFiltration (hpJetSize s z w ρ) := by
  intro t
  let : MeasurableSpace HPJetPath := pathFiltration t
  have hR := (continuous_hpJetNoiseRestrict z w ρ).norm.comp_stronglyMeasurable
    (stronglyAdapted_hpResidualEntire s t)
  have hB := (continuous_hpJetBracketRestrict z w ρ).norm.comp_stronglyMeasurable
    (stronglyAdapted_hpJetBracketAt t)
  have he := pathFiltration_measurable_eval (S := LP (1/2)) t t le_rfl
  have hD := (continuous_hpJetDriftCap s z w).measurable.comp he
  have hC := (continuous_hpJetCovarianceCap z w).measurable.comp he
  exact (hR.measurable.max (hB.measurable.max (hD.max hC))).stronglyMeasurable

private def hpJetSafetyMargin (s z w : ℂ) (ρ : ℝ) (R : ℝ≥0)
    (safe : LP (1/2) → ℝ) (t : Time) (p : HPJetPath) : ℝ :=
  min ((R : ℝ) - hpJetSize s z w ρ t p) (safe (p t))

private theorem continuous_hpJetSafetyMargin (s z w : ℂ) (ρ : ℝ) (R : ℝ≥0)
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) (p : HPJetPath) :
    Continuous (fun t => hpJetSafetyMargin s z w ρ R safe t p) :=
  (continuous_const.sub (continuous_hpJetSize_path s z w ρ p)).min (hSafe.comp p.continuous)

/-- The joint jet clock stops at the first cap or safety-margin contact.
It is zero whenever the initial size already exceeds the cap or the
initial safety margin is nonpositive. -/
def hpBoundedJetStop (s z w : ℂ) (ρ : ℝ) (R : ℝ≥0)
    (safe : LP (1/2) → ℝ) (T : Time) (p : HPJetPath) : Time :=
  boundedClosedExitTime (hpJetSafetyMargin s z w ρ R safe) T p

theorem isStoppingTime_hpBoundedJetStop (s z w : ℂ) (ρ : ℝ) (R : ℝ≥0)
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) (T : Time) :
    IsStoppingTime pathFiltration (fun p => (hpBoundedJetStop s z w ρ R safe T p : WithTop Time)) := by
  let X (p : HPJetPath) : Path ℝ :=
    ⟨fun t => hpJetSafetyMargin s z w ρ R safe t p, continuous_hpJetSafetyMargin s z w ρ R hSafe p⟩
  have hX : StronglyAdapted pathFiltration (fun t p => X p t) := by
    intro t
    let : MeasurableSpace HPJetPath := pathFiltration t
    have hr := (stronglyAdapted_hpJetSize s z w ρ t).measurable
    have hs := hSafe.measurable.comp (pathFiltration_measurable_eval t t le_rfl)
    exact ((measurable_const.sub hr).min hs).stronglyMeasurable
  convert ISDE.isStoppingTime_cappedDownwardHitTime pathFiltration X hX T 0 using 1
  funext p
  congr 1
  simpa only [hpBoundedJetStop, X, sub_zero, ContinuousMap.coe_mk] using
    ISDE.boundedClosedExitTime_eq_cappedDownwardHitTime X T 0 p

theorem hpBoundedJetStop_le_cap (s z w : ℂ) (ρ : ℝ) (R : ℝ≥0)
    (safe : LP (1/2) → ℝ) (T : Time) (p : HPJetPath) :
    hpBoundedJetStop s z w ρ R safe T p ≤ T :=
  boundedClosedExitTime_le _ _ _

private theorem hpBoundedJetStop_nonneg_margin {s z w : ℂ} {ρ : ℝ} {R : ℝ≥0}
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) {T : Time} {p : HPJetPath}
    {t : Time} (ht0 : 0 < t) (ht : t ≤ hpBoundedJetStop s z w ρ R safe T p) :
    0 ≤ hpJetSafetyMargin s z w ρ R safe t p := by
  apply boundedClosedExitTime_nonneg_through _ T p (continuous_hpJetSafetyMargin s z w ρ R hSafe p) _ t ht
  exact (boundedClosedExitTime_before _ _ _ _ (ht0.trans_le ht)).le

theorem hpBoundedJetStop_safe {s z w : ℂ} {ρ : ℝ} {R : ℝ≥0}
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) {T : Time} {p : HPJetPath}
    {t : Time} (ht0 : 0 < t) (ht : t ≤ hpBoundedJetStop s z w ρ R safe T p) :
    0 ≤ safe (p t) :=
  (hpBoundedJetStop_nonneg_margin hSafe ht0 ht).trans (min_le_right _ _)

theorem hpBoundedJetStop_discNorm_ge {s z w : ℂ} {ρ δ : ℝ} {R : ℝ≥0}
    {T : Time} {p : HPJetPath} {t : Time} (ht0 : 0 < t)
    (ht : t ≤ hpBoundedJetStop s z w ρ R (fun f => hpJetFloor z w ρ f - δ) T p)
    {u : ℂ} (hu : u ∈ hpJetSpectralSet z w ρ) : δ ≤ ‖(p t).1.1 u‖ :=
  (sub_nonneg.mp (hpBoundedJetStop_safe ((continuous_hpJetFloor z w ρ).sub continuous_const) ht0 ht)).trans
    (hpJetFloor_le (p t) hu)

/-- The same clock bounds the entire residual on the union of spectral
discs, its integrated complex covariance on their square, and all real rates. -/
def hpBoundedJetStop_bounds (s z w : ℂ) (ρ : ℝ) (R : ℝ≥0)
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) (T : Time) :
    HPStoppedJetBounds s z w ρ (hpBoundedJetStop s z w ρ R safe T) := by
  have hSize (p : HPJetPath) (t : Time) (ht0 : 0 < t)
      (ht : t ≤ hpBoundedJetStop s z w ρ R safe T p) : hpJetSize s z w ρ t p ≤ (R : ℝ) :=
    sub_nonneg.mp ((hpBoundedJetStop_nonneg_margin hSafe ht0 ht).trans (min_le_left _ _))
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro p t ht u hu
    rcases eq_zero_or_pos t with rfl | h
    · simp [hpResidualPath_eval, timeIntegral]
    have h₀ := (hpJetNoiseRestrict z w ρ (hpResidualPath s p t)).norm_coe_le_norm ⟨u, hu⟩
    exact h₀.trans ((le_max_left _ _).trans (hSize p t h ht))
  · intro p t ht u hu v hv
    rcases eq_zero_or_pos t with rfl | h
    · simp [hpJetBracketPrimitive, timeIntegral]
    have h₀ := (hpJetBracketRestrict z w ρ (hpJetBracketAt t p)).norm_coe_le_norm (⟨u, hu⟩, ⟨v, hv⟩)
    exact h₀.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hSize p t h ht)))
  · intro p t ht0 ht i
    have hi : ‖hpSpectralJetDrift s z w i (p t)‖ ≤ hpJetDriftCap s z w (p t) :=
      Finset.single_le_sum (fun j _ => norm_nonneg (hpSpectralJetDrift s z w j (p t)))
        (Finset.mem_univ i)
    exact hi.trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (hSize p t ht0 ht))))
  · intro p t ht0 ht i j
    have hj : ‖hpSpectralJetRealCovariance z w i j (p t)‖ ≤
        ∑ k : HPJetIndex, ‖hpSpectralJetRealCovariance z w i k (p t)‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (hpSpectralJetRealCovariance z w i k (p t)))
        (Finset.mem_univ j)
    have hi : (∑ k : HPJetIndex, ‖hpSpectralJetRealCovariance z w i k (p t)‖) ≤
        hpJetCovarianceCap z w (p t) :=
      Finset.single_le_sum (fun ℓ _ => Finset.sum_nonneg fun k _ =>
        norm_nonneg (hpSpectralJetRealCovariance z w ℓ k (p t))) (Finset.mem_univ i)
    exact hj.trans (hi.trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (hSize p t ht0 ht)))))

/-- On a fixed safe compact time interval, some finite size cap leaves
the joint clock at its full horizon. -/
theorem exists_hpBoundedJetStop_eq_cap (s z w : ℂ) (ρ : ℝ) {safe : LP (1/2) → ℝ}
    {T : Time} {p : HPJetPath} (hSafe : ∀ t ≤ T, 0 < safe (p t)) :
    ∃ n : ℕ, hpBoundedJetStop s z w ρ (n : ℝ≥0) safe T p = T := by
  obtain ⟨u, hu, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : Time) T).Nonempty from ⟨0, le_rfl, bot_le⟩)
    (continuous_hpJetSize_path s z w ρ p).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (hpJetSize s z w ρ u p)
  refine ⟨n, ?_⟩
  have hPos (t : Time) (ht : t ≤ T) :
      0 < hpJetSafetyMargin s z w ρ (n : ℝ≥0) safe t p := by
    have hb := (isMaxOn_iff.mp hMax) t ⟨bot_le, ht⟩
    exact lt_min (sub_pos.mpr (hb.trans_lt (by exact_mod_cast hn))) (hSafe t ht)
  have hEmpty : {t : Time | t ≤ T ∧ hpJetSafetyMargin s z w ρ (n : ℝ≥0) safe t p ≤ 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t h => (hPos t h.1).not_ge h.2
  simp only [hpBoundedJetStop, boundedClosedExitTime, hEmpty, empty_union, csInf_singleton]

end GLNSpde
