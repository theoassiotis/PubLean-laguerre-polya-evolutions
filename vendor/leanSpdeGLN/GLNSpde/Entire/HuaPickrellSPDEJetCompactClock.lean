import GLNSpde.Entire.HuaPickrellSPDEJetClock
import GLNSpde.Entire.HuaPickrellSPDEJetCompactRates

/-! A single raw clock for all spectral sites in a compact contour. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Metric
open scoped NNReal ComplexConjugate

namespace GLNSpde
open Draft LaguerreGeneral.Internal

private abbrev HPJetBall (L : ℝ) := closedBall (0 : ℂ) L

private instance hpJetBall_compact (L : ℝ) : CompactSpace (HPJetBall L) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

/-- Minimum modulus on a compact spectral contour. -/
def hpCompactSpectralFloor (K : Set ℂ) (f : LP (1/2)) : ℝ :=
  sInf ((fun u : ℂ => ‖f.1.1 u‖) '' K)

theorem continuous_hpCompactSpectralFloor {K : Set ℂ} (hK : IsCompact K) :
    Continuous (hpCompactSpectralFloor K) :=
  hK.continuous_sInf
    (continuous_entire_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).norm

theorem hpCompactSpectralFloor_le {K : Set ℂ} (f : LP (1/2)) {u : ℂ} (hu : u ∈ K) :
    hpCompactSpectralFloor K f ≤ ‖f.1.1 u‖ :=
  csInf_le ⟨0, fun _ ⟨v, _, hv⟩ => hv ▸ norm_nonneg (f.1.1 v)⟩ (mem_image_of_mem _ hu)

theorem lt_hpCompactSpectralFloor_iff {K : Set ℂ} (hK : IsCompact K) (h0 : K.Nonempty)
    (f : LP (1/2)) (δ : ℝ) :
    δ < hpCompactSpectralFloor K f ↔ ∀ u ∈ K, δ < ‖f.1.1 u‖ :=
  hK.lt_sInf_iff_of_continuous h0 f.1.1.continuous.norm.continuousOn δ

private def hpCompactStateCost (f : LP (1/2)) (z : ℂ) : ℝ :=
  ‖f.1.1 z‖ + ‖deriv f.1.1 z‖ + ‖deriv (deriv f.1.1) z‖

private theorem continuous_hpCompactStateCost :
    Continuous (fun q : LP (1/2) × ℂ => hpCompactStateCost q.1 q.2) := by
  have hF : Continuous (fun q : LP (1/2) × ℂ => (q.1 : Entire)) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_entire_eval.comp (hF.prodMk continuous_snd)).norm.add
    (continuous_entire_eval.comp ((continuous_entireDeriv.comp hF).prodMk continuous_snd)).norm).add
    (continuous_entire_eval.comp (((continuous_entireDeriv.comp continuous_entireDeriv).comp hF).prodMk
      continuous_snd)).norm

private def hpCompactKernelCost (f : LP (1/2)) (z w : ℂ) : ℝ :=
  ‖covariationDensity f.1.1 z w‖ + ‖deriv (fun a => covariationDensity f.1.1 a w) z‖ +
    ‖deriv (covariationDensity f.1.1 z) w‖ +
    ‖deriv (fun a => deriv (covariationDensity f.1.1 a) w) z‖

private theorem continuous_hpCompactKernelCost :
    Continuous (fun q : LP (1/2) × ℂ × ℂ => hpCompactKernelCost q.1 q.2.1 q.2.2) := by
  have hF : Continuous (fun q : LP (1/2) × ℂ × ℂ => ((q.1 : Entire), q.2.1, q.2.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact (((continuous_covariationDensity_entire.comp hF).norm.add
    (continuous_covariationDensity_deriv_left.comp hF).norm).add
    (continuous_covariationDensity_deriv_right.comp hF).norm).add
    (continuous_covariationDensity_deriv_mixed.comp hF).norm

private def hpCompactJetCost (s : ℂ) (f : LP (1/2)) (z w : ℂ) : ℝ :=
  ((∑ i : HPJetIndex, ‖hpJetStateVector z w f i‖) +
    (hpCompactStateCost f z + hpCompactKernelCost f z w)) +
    ((∑ i : HPJetIndex, ‖hpSpectralJetDrift s z w i f‖) +
      ∑ i : HPJetIndex, ∑ j : HPJetIndex, ‖hpSpectralJetRealCovariance z w i j f‖)

private theorem continuous_hpCompactJetCost (s : ℂ) :
    Continuous (fun q : LP (1/2) × ℂ × ℂ => hpCompactJetCost s q.1 q.2.1 q.2.2) :=
  ((continuous_finsetSum _ fun i _ => (continuous_hpJetStateVector_joint i).norm).add
    ((continuous_hpCompactStateCost.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
    continuous_hpCompactKernelCost)).add
    ((continuous_finsetSum _ fun i _ => (continuous_hpSpectralJetDrift_joint s i).norm).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_hpSpectralJetRealCovariance_joint i j).norm))

private theorem hpCompactJetRawCosts_nonneg (f : LP (1/2)) (z w : ℂ) :
    0 ≤ hpCompactStateCost f z + hpCompactKernelCost f z w := by
  unfold hpCompactStateCost hpCompactKernelCost
  positivity

attribute [local irreducible] hpCompactJetCost

private def hpCompactJetCostMap (s : ℂ) (L : ℝ) (f : LP (1/2)) :
    C(HPJetBall L × HPJetBall L, ℝ) := by
  have h₁ : Continuous (fun q : HPJetBall L × HPJetBall L => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun q : HPJetBall L × HPJetBall L => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have h : Continuous (fun q : HPJetBall L × HPJetBall L => (f, q.1.val, q.2.val)) :=
    continuous_const.prodMk (h₁.prodMk h₂)
  refine ⟨fun q => hpCompactJetCost s f q.1.val q.2.val, ?_⟩
  simpa only [Function.comp_def] using (continuous_hpCompactJetCost s).comp h

private theorem continuous_hpCompactJetCostMap (s : ℂ) (L : ℝ) :
    Continuous (hpCompactJetCostMap s L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let P := LP (1/2) × (HPJetBall L × HPJetBall L)
  have h₁ : Continuous (fun q : P => q.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have h₂ : Continuous (fun q : P => q.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have h : Continuous (fun q : P => (q.1, q.2.1.val, q.2.2.val)) :=
    continuous_fst.prodMk (h₁.prodMk h₂)
  change Continuous (fun q : P => hpCompactJetCost s q.1 q.2.1.val q.2.2.val)
  exact (continuous_hpCompactJetCost s).comp h

private def hpCompactJetResidualMap (L : ℝ) (f : Entire) : C(HPJetBall L, ℂ) :=
  f.1.comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem continuous_hpCompactJetResidualMap (L : ℝ) :
    Continuous (hpCompactJetResidualMap L) :=
  (ContinuousMap.uniformContinuous_comp_left
    (⟨Subtype.val, continuous_subtype_val⟩ : C(HPJetBall L, ℂ))).continuous.comp continuous_subtype_val

private def hpCompactJetBracketMap (L : ℝ) (B : C(ℂ × ℂ, ℂ)) :
    C(HPJetBall L × HPJetBall L, ℂ) :=
  B.comp ⟨fun q => (q.1.val, q.2.val),
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)⟩

private theorem continuous_hpCompactJetBracketMap (L : ℝ) :
    Continuous (hpCompactJetBracketMap L) :=
  (ContinuousMap.uniformContinuous_comp_left
    (⟨fun q => (q.1.val, q.2.val), (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩ : C(HPJetBall L × HPJetBall L, ℂ × ℂ))).continuous

private def hpCompactJetSize (s : ℂ) (L : ℝ) (t : Time) (p : HPJetPath) : ℝ :=
  max ‖hpCompactJetResidualMap L (hpResidualPath s p t)‖
    (max ‖hpCompactJetBracketMap L (hpJetBracketAt t p)‖ ‖hpCompactJetCostMap s L (p t)‖)

private theorem continuous_hpCompactJetSize_path (s : ℂ) (L : ℝ) (p : HPJetPath) :
    Continuous (fun t => hpCompactJetSize s L t p) :=
  ((continuous_hpCompactJetResidualMap L).comp (hpResidualPath s p).continuous).norm.max
    (((continuous_hpCompactJetBracketMap L).comp (continuous_hpJetBracketAt_path p)).norm.max
      (((continuous_hpCompactJetCostMap s L).comp p.continuous).norm))

private theorem stronglyAdapted_hpCompactJetSize (s : ℂ) (L : ℝ) :
    StronglyAdapted pathFiltration (hpCompactJetSize s L) := by
  intro t
  let : MeasurableSpace HPJetPath := pathFiltration t
  have hR := (continuous_hpCompactJetResidualMap L).norm.comp_stronglyMeasurable
    (stronglyAdapted_hpResidualEntire s t)
  have hB := (continuous_hpCompactJetBracketMap L).norm.comp_stronglyMeasurable
    (stronglyAdapted_hpJetBracketAt t)
  have hC := (continuous_hpCompactJetCostMap s L).norm.measurable.comp
    (pathFiltration_measurable_eval t t le_rfl)
  exact (hR.measurable.max (hB.measurable.max hC)).stronglyMeasurable

private def hpCompactJetMargin (s : ℂ) (L : ℝ) (N : ℝ≥0) (safe : LP (1/2) → ℝ)
    (t : Time) (p : HPJetPath) : ℝ :=
  min ((N : ℝ) - hpCompactJetSize s L t p) (safe (p t))

private theorem continuous_hpCompactJetMargin_path (s : ℂ) (L : ℝ) (N : ℝ≥0)
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) (p : HPJetPath) :
    Continuous (fun t => hpCompactJetMargin s L N safe t p) :=
  (continuous_const.sub (continuous_hpCompactJetSize_path s L p)).min (hSafe.comp p.continuous)

private theorem stronglyAdapted_hpCompactJetMargin (s : ℂ) (L : ℝ) (N : ℝ≥0)
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) :
    StronglyAdapted pathFiltration (hpCompactJetMargin s L N safe) := by
  intro t
  let : MeasurableSpace HPJetPath := pathFiltration t
  have hSize := (stronglyAdapted_hpCompactJetSize s L t).measurable
  have hs := hSafe.measurable.comp (pathFiltration_measurable_eval t t le_rfl)
  exact ((measurable_const.sub hSize).min hs).stronglyMeasurable

/-- Common size and safety exit for all pairs in the prescribed spectral ball. -/
def hpCompactJetStop (s : ℂ) (L : ℝ) (N : ℝ≥0) (safe : LP (1/2) → ℝ)
    (T : Time) (p : HPJetPath) : Time :=
  boundedClosedExitTime (hpCompactJetMargin s L N safe) T p

theorem isStoppingTime_hpCompactJetStop (s : ℂ) (L : ℝ) (N : ℝ≥0)
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) (T : Time) :
    IsStoppingTime pathFiltration (fun p => (hpCompactJetStop s L N safe T p : WithTop Time)) := by
  let X (p : HPJetPath) : Path ℝ :=
    ⟨fun t => hpCompactJetMargin s L N safe t p, continuous_hpCompactJetMargin_path s L N hSafe p⟩
  have hX : StronglyAdapted pathFiltration (fun t p => X p t) :=
    stronglyAdapted_hpCompactJetMargin s L N hSafe
  convert ISDE.isStoppingTime_cappedDownwardHitTime pathFiltration X hX T 0 using 1
  funext p
  congr 1
  simpa only [hpCompactJetStop, X, sub_zero, ContinuousMap.coe_mk] using
    ISDE.boundedClosedExitTime_eq_cappedDownwardHitTime X T 0 p

theorem hpCompactJetStop_le (s : ℂ) (L : ℝ) (N : ℝ≥0) (safe : LP (1/2) → ℝ)
    (T : Time) (p : HPJetPath) : hpCompactJetStop s L N safe T p ≤ T :=
  boundedClosedExitTime_le _ _ _

/-- Initial event on which size and safety are valid even at time zero. -/
def hpCompactJetStartEvent (s : ℂ) (L : ℝ) (N : ℝ≥0) (safe : LP (1/2) → ℝ) : Set HPJetPath :=
  {p | 0 < hpCompactJetMargin s L N safe 0 p}

theorem measurableSet_hpCompactJetStartEvent (s : ℂ) (L : ℝ) (N : ℝ≥0)
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) :
    MeasurableSet[pathFiltration 0] (hpCompactJetStartEvent s L N safe) := by
  let : MeasurableSpace HPJetPath := pathFiltration 0
  exact measurableSet_lt measurable_const ((stronglyAdapted_hpCompactJetMargin s L N hSafe 0).measurable)

/-- A positive compact-jet lifetime implies that the initial data
passed its size and safety tests. -/
theorem mem_hpCompactJetStartEvent_of_stop_pos
    {s : ℂ} {L : ℝ} {N : ℝ≥0} {safe : LP (1/2) → ℝ} {T : Time} {p : HPJetPath}
    (h : 0 < hpCompactJetStop s L N safe T p) :
    p ∈ hpCompactJetStartEvent s L N safe :=
  boundedClosedExitTime_before _ T p 0 h

private theorem hpCompactJetStop_nonneg_margin_of_pos {s : ℂ} {L : ℝ} {N : ℝ≥0}
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) {T : Time} {p : HPJetPath}
    {t : Time} (ht0 : 0 < t) (ht : t ≤ hpCompactJetStop s L N safe T p) :
    0 ≤ hpCompactJetMargin s L N safe t p := by
  exact boundedClosedExitTime_nonneg_through _ T p
    (continuous_hpCompactJetMargin_path s L N hSafe p)
    (boundedClosedExitTime_before _ _ _ _ (ht0.trans_le ht)).le t ht

private theorem hpCompactJetStop_nonneg_margin {s : ℂ} {L : ℝ} {N : ℝ≥0}
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) {T : Time} {p : HPJetPath}
    (hp : p ∈ hpCompactJetStartEvent s L N safe) {t : Time}
    (ht : t ≤ hpCompactJetStop s L N safe T p) : 0 ≤ hpCompactJetMargin s L N safe t p :=
  boundedClosedExitTime_nonneg_through _ T p (continuous_hpCompactJetMargin_path s L N hSafe p) hp.le t ht

private theorem hpCompactJetCost_le_of_margin {s : ℂ} {L : ℝ} {N : ℝ≥0}
    {safe : LP (1/2) → ℝ} {p : HPJetPath} {t : Time}
    (hM : 0 ≤ hpCompactJetMargin s L N safe t p) {z w : ℂ}
    (hz : z ∈ HPJetBall L) (hw : w ∈ HPJetBall L) : hpCompactJetCost s (p t) z w ≤ (N : ℝ) := by
  have h := (hpCompactJetCostMap s L (p t)).norm_coe_le_norm (⟨z, hz⟩, ⟨w, hw⟩)
  exact (le_abs_self _).trans (h.trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (sub_nonneg.mp (hM.trans (min_le_left _ _))))))

private theorem hpJetSpectralSet_subset_hpJetBall {z w : ℂ} {ρ L : ℝ}
    (hz : ‖z‖ + ρ ≤ L) (hw : ‖w‖ + ρ ≤ L) : hpJetSpectralSet z w ρ ⊆ HPJetBall L := by
  have hBall (u : ℂ) (hu : ‖u‖ + ρ ≤ L) : closedBall u ρ ⊆ closedBall (0 : ℂ) L := by
    intro y hy
    have hTri := dist_triangle y u (0 : ℂ)
    rw [dist_zero_right, dist_zero_right] at hTri
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖y‖ ≤ dist y u + ‖u‖ := hTri
      _ ≤ ρ + ‖u‖ := add_le_add (mem_closedBall.mp hy) le_rfl
      _ = ‖u‖ + ρ := add_comm _ _
      _ ≤ L := hu
  unfold hpJetSpectralSet
  exact union_subset (union_subset (union_subset (hBall z hz) (hBall w hw))
    (hBall (conj z) (by simpa only [Complex.norm_conj] using hz)))
    (hBall (conj w) (by simpa only [Complex.norm_conj] using hw))

/-- Uniform spectral, drift and covariance bounds for any pair of sites whose
Cauchy discs fit inside the common ball. -/
def hpCompactJetStop_bounds (s : ℂ) (L : ℝ) (N : ℝ≥0)
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) (T : Time)
    {z w : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hz : ‖z‖ + ρ ≤ L) (hw : ‖w‖ + ρ ≤ L) :
    HPStoppedJetBounds s z w ρ (hpCompactJetStop s L N safe T) := by
  have hU := hpJetSpectralSet_subset_hpJetBall hz hw
  have hz' : z ∈ HPJetBall L := mem_closedBall.mpr (by simpa using (le_add_of_nonneg_right hρ).trans hz)
  have hw' : w ∈ HPJetBall L := mem_closedBall.mpr (by simpa using (le_add_of_nonneg_right hρ).trans hw)
  have hSize (p : HPJetPath) (t : Time) (ht0 : 0 < t) (ht : t ≤ hpCompactJetStop s L N safe T p) :
      hpCompactJetSize s L t p ≤ (N : ℝ) :=
    sub_nonneg.mp ((hpCompactJetStop_nonneg_margin_of_pos hSafe ht0 ht).trans (min_le_left _ _))
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro p t ht u hu
    rcases eq_zero_or_pos t with rfl | h
    · simp [hpResidualPath_eval, timeIntegral]
    exact ((hpCompactJetResidualMap L (hpResidualPath s p t)).norm_coe_le_norm ⟨u, hU hu⟩).trans
      ((le_max_left _ _).trans (hSize p t h ht))
  · intro p t ht u hu v hv
    rcases eq_zero_or_pos t with rfl | h
    · simp [hpJetBracketPrimitive, timeIntegral]
    exact ((hpCompactJetBracketMap L (hpJetBracketAt t p)).norm_coe_le_norm (⟨u, hU hu⟩, ⟨v, hU hv⟩)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (hSize p t h ht)))
  · intro p t ht0 ht i
    have hi : ‖hpSpectralJetDrift s z w i (p t)‖ ≤ ∑ j : HPJetIndex, ‖hpSpectralJetDrift s z w j (p t)‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (hpSpectralJetDrift s z w j (p t))) (Finset.mem_univ i)
    apply hi.trans
    apply le_trans _ (hpCompactJetCost_le_of_margin (hpCompactJetStop_nonneg_margin_of_pos hSafe ht0 ht) hz' hw')
    unfold hpCompactJetCost
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left
      (add_nonneg (by positivity) (hpCompactJetRawCosts_nonneg (p t) z w)))
  · intro p t ht0 ht i j
    have hj : ‖hpSpectralJetRealCovariance z w i j (p t)‖ ≤
        ∑ k : HPJetIndex, ‖hpSpectralJetRealCovariance z w i k (p t)‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (hpSpectralJetRealCovariance z w i k (p t))) (Finset.mem_univ j)
    have hi : (∑ k : HPJetIndex, ‖hpSpectralJetRealCovariance z w i k (p t)‖) ≤
        ∑ ℓ : HPJetIndex, ∑ k : HPJetIndex, ‖hpSpectralJetRealCovariance z w ℓ k (p t)‖ :=
      Finset.single_le_sum (fun ℓ _ => Finset.sum_nonneg fun k _ =>
        norm_nonneg (hpSpectralJetRealCovariance z w ℓ k (p t))) (Finset.mem_univ i)
    apply (hj.trans hi).trans
    apply le_trans _ (hpCompactJetCost_le_of_margin (hpCompactJetStop_nonneg_margin_of_pos hSafe ht0 ht) hz' hw')
    unfold hpCompactJetCost
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_left
      (add_nonneg (by positivity) (hpCompactJetRawCosts_nonneg (p t) z w)))

/-- Every pair on the compact contour has the same bounded zero-free chart,
including time zero on the raw initial event. -/
theorem hpCompactJetStop_chart {s : ℂ} {L : ℝ} {N : ℝ≥0}
    {K : Set ℂ} (hK : IsCompact K) (δ : ℝ) {T : Time} {z w : ℂ}
    (hz : z ∈ K) (hw : w ∈ K) (hzL : ‖z‖ ≤ L) (hwL : ‖w‖ ≤ L)
    {p : HPJetPath} (hp : p ∈ hpCompactJetStartEvent s L N (fun f => hpCompactSpectralFloor K f - δ))
    (t : Time) :
    let τ := hpCompactJetStop s L N (fun f => hpCompactSpectralFloor K f - δ) T
    ‖hpStoppedJetProcess z w τ t p‖ ≤ (N : ℝ) ∧
      δ ≤ ‖(p (min t (τ p))).val.val z‖ ∧ δ ≤ ‖(p (min t (τ p))).val.val w‖ := by
  let τ := hpCompactJetStop s L N (fun f => hpCompactSpectralFloor K f - δ) T
  let u := min t (τ p)
  have hSafe : Continuous (fun f => hpCompactSpectralFloor K f - δ) :=
    (continuous_hpCompactSpectralFloor hK).sub continuous_const
  have hM := hpCompactJetStop_nonneg_margin hSafe hp (min_le_right t (τ p))
  have hF : δ ≤ hpCompactSpectralFloor K (p u) := sub_nonneg.mp (hM.trans (min_le_right _ _))
  have hz' : z ∈ HPJetBall L := mem_closedBall.mpr (by simpa using hzL)
  have hw' : w ∈ HPJetBall L := mem_closedBall.mpr (by simpa using hwL)
  have hC := hpCompactJetCost_le_of_margin hM hz' hw'
  refine ⟨(pi_norm_le_iff_of_nonneg N.coe_nonneg).mpr (fun i => ?_),
    hF.trans (hpCompactSpectralFloor_le (p u) hz), hF.trans (hpCompactSpectralFloor_le (p u) hw)⟩
  change ‖hpJetStateVector z w (p u) i‖ ≤ (N : ℝ)
  have hi : ‖hpJetStateVector z w (p u) i‖ ≤ ∑ j : HPJetIndex, ‖hpJetStateVector z w (p u) j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (hpJetStateVector z w (p u) j)) (Finset.mem_univ i)
  apply hi.trans
  apply le_trans _ hC
  unfold hpCompactJetCost
  exact (le_add_of_nonneg_right (hpCompactJetRawCosts_nonneg (p u) z w)).trans
    (le_add_of_nonneg_right (by positivity))

private theorem hpCompactRawCosts_le_of_margin {s : ℂ} {L : ℝ} {N : ℝ≥0}
    {safe : LP (1/2) → ℝ} {p : HPJetPath} {t : Time}
    (hM : 0 ≤ hpCompactJetMargin s L N safe t p) {z w : ℂ}
    (hz : ‖z‖ ≤ L) (hw : ‖w‖ ≤ L) :
    hpCompactStateCost (p t) z + hpCompactKernelCost (p t) z w ≤ (N : ℝ) := by
  have hz' : z ∈ HPJetBall L := mem_closedBall.mpr (by simpa using hz)
  have hw' : w ∈ HPJetBall L := mem_closedBall.mpr (by simpa using hw)
  apply le_trans _ (hpCompactJetCost_le_of_margin hM hz' hw')
  unfold hpCompactJetCost
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

/-- Bounds for the value and first two derivatives through the common clock
on the initial event, including at time zero. -/
theorem hpCompactJetStop_stateJets {s : ℂ} {L : ℝ} {N : ℝ≥0}
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) {T : Time} {z : ℂ}
    (hzL : ‖z‖ ≤ L) {p : HPJetPath} (hp : p ∈ hpCompactJetStartEvent s L N safe)
    {u : Time} (hu : u ≤ hpCompactJetStop s L N safe T p) :
    ‖(p u).val.val z‖ ≤ (N : ℝ) ∧
      ‖deriv (p u).val.val z‖ ≤ (N : ℝ) ∧ ‖deriv (deriv (p u).val.val) z‖ ≤ (N : ℝ) := by
  have hM := hpCompactJetStop_nonneg_margin hSafe hp hu
  have hC : hpCompactStateCost (p u) z ≤ (N : ℝ) :=
    (le_add_of_nonneg_right (show 0 ≤ hpCompactKernelCost (p u) z z by
      unfold hpCompactKernelCost; positivity)).trans (hpCompactRawCosts_le_of_margin hM hzL hzL)
  unfold hpCompactStateCost at hC
  refine ⟨?_, ?_, ?_⟩
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hC)
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hC)
  · exact (le_add_of_nonneg_left (by positivity)).trans hC

/-- Bounds for the value and first two derivatives through the common clock,
with a positive lower bound on the chosen contour when `δ > 0`. -/
theorem hpCompactJetStop_contourBound {s : ℂ} {L : ℝ} {N : ℝ≥0}
    {K : Set ℂ} (hK : IsCompact K) (δ : ℝ) {T : Time} {z : ℂ}
    (hz : z ∈ K) (hzL : ‖z‖ ≤ L) {p : HPJetPath}
    (hp : p ∈ hpCompactJetStartEvent s L N (fun f => hpCompactSpectralFloor K f - δ))
    {u : Time} (hu : u ≤ hpCompactJetStop s L N (fun f => hpCompactSpectralFloor K f - δ) T p) :
    δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ (N : ℝ) ∧
      ‖deriv (p u).val.val z‖ ≤ (N : ℝ) ∧ ‖deriv (deriv (p u).val.val) z‖ ≤ (N : ℝ) := by
  have hSafe : Continuous (fun f => hpCompactSpectralFloor K f - δ) :=
    (continuous_hpCompactSpectralFloor hK).sub continuous_const
  have hM := hpCompactJetStop_nonneg_margin hSafe hp hu
  have hF : δ ≤ hpCompactSpectralFloor K (p u) := sub_nonneg.mp (hM.trans (min_le_right _ _))
  exact ⟨hF.trans (hpCompactSpectralFloor_le _ hz), hpCompactJetStop_stateJets hSafe hzL hp hu⟩

/-- Bounds for the unscaled analytic covariance kernel and both first and
mixed derivatives, uniform on the common enlarged compact ball. -/
theorem hpCompactJetStop_covariationJets {s : ℂ} {L : ℝ} {N : ℝ≥0}
    {safe : LP (1/2) → ℝ} (hSafe : Continuous safe) {T : Time} {z w : ℂ}
    (hzL : ‖z‖ ≤ L) (hwL : ‖w‖ ≤ L) {p : HPJetPath} {u : Time} (hu0 : 0 < u)
    (hu : u ≤ hpCompactJetStop s L N safe T p) :
    ‖covariationDensity (p u).val.val z w‖ ≤ (N : ℝ) ∧
      ‖deriv (fun a => covariationDensity (p u).val.val a w) z‖ ≤ (N : ℝ) ∧
      ‖deriv (covariationDensity (p u).val.val z) w‖ ≤ (N : ℝ) ∧
      ‖deriv (fun a => deriv (covariationDensity (p u).val.val a) w) z‖ ≤ (N : ℝ) := by
  have hM := hpCompactJetStop_nonneg_margin_of_pos hSafe hu0 hu
  have hC : hpCompactKernelCost (p u) z w ≤ (N : ℝ) :=
    (le_add_of_nonneg_left (show 0 ≤ hpCompactStateCost (p u) z by
      unfold hpCompactStateCost; positivity)).trans (hpCompactRawCosts_le_of_margin hM hzL hwL)
  unfold hpCompactKernelCost at hC
  have h₁ := (le_add_of_nonneg_right (norm_nonneg _)).trans hC
  have h₂ := (le_add_of_nonneg_right (norm_nonneg _)).trans h₁
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h₂,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₂,
    (le_add_of_nonneg_left (by positivity)).trans h₁,
    (le_add_of_nonneg_left (by positivity)).trans hC⟩

/-- If the safety margin stays positive through a fixed horizon for one path,
one integer cap leaves the whole interval available and validates the start. -/
theorem exists_hpCompactJetStop_eq_horizon (s : ℂ) (L : ℝ) {safe : LP (1/2) → ℝ}
    {T : Time} {p : HPJetPath} (hSafe : ∀ t ≤ T, 0 < safe (p t)) :
    ∃ n : ℕ, p ∈ hpCompactJetStartEvent s L (n : ℝ≥0) safe ∧
      hpCompactJetStop s L (n : ℝ≥0) safe T p = T := by
  obtain ⟨u, hu, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : Time) T).Nonempty from ⟨0, le_rfl, bot_le⟩)
    (continuous_hpCompactJetSize_path s L p).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (hpCompactJetSize s L u p)
  have hPos (t : Time) (ht : t ≤ T) :
      0 < hpCompactJetMargin s L (n : ℝ≥0) safe t p := by
    have hb := (isMaxOn_iff.mp hMax) t ⟨bot_le, ht⟩
    exact lt_min (sub_pos.mpr (hb.trans_lt (by exact_mod_cast hn))) (hSafe t ht)
  refine ⟨n, hPos 0 bot_le, ?_⟩
  have hEmpty : {t : Time | t ≤ T ∧ hpCompactJetMargin s L (n : ℝ≥0) safe t p ≤ 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t h => (hPos t h.1).not_ge h.2
  simp only [hpCompactJetStop, boundedClosedExitTime, hEmpty, empty_union, csInf_singleton]

end GLNSpde
