module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianCompactKilledPositivity
public import InterlacingDiffusions.Stochastic.CompactPrefixLamperti
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactRestartLaw

/-! Strictly positive compact-killed mass on every interior interval under (R). -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ} {V : ℝ≥0}

private theorem lamperti_strictMonoOn (R : ScalarDiffusionRegularOn a b I)
    {c : ℝ} (hc : c ∈ I) : StrictMonoOn (scalarLampertiPrimitive a c) I :=
  strictMonoOn_of_deriv_pos R.ordConnected.convex
    (R.lampertiPrimitive_contDiffOn hc).continuousOn fun y hy => by
      have hyI := interior_subset hy
      rw [(R.hasDerivAt_lampertiPrimitive hc hyI).deriv]
      exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive y hyI)))

/-- At a small enough fixed time, a Brownian tube inside the Lamperti
interval enforces strict survival and terminal membership in the source band. -/
private theorem compactKilledLaw_pos_of_lamperti_band
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I) {c : ℝ} (hc : c ∈ I)
    {x : ℝ} (hx : x ∈ Ioo l u)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x V)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ r, ‖S.noise r ω‖ ≤ (C : ℝ))
    (K : ℝ≥0) (hK : ∀ z ∈ Icc l u, |scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z| ≤ (K : ℝ))
    {t : ℝ≥0} (ht : 0 < t) (htV : t < V) {v w e : ℝ}
    (hlv : l < v) (hvw : v < w) (hwu : w < u)
    (hStart : scalarLampertiPrimitive a c x ∈ Ioo
      (scalarLampertiPrimitive a c l + e) (scalarLampertiPrimitive a c u - e))
    (hBand : scalarLampertiPrimitive a c v + e < scalarLampertiPrimitive a c w - e)
    (hDrift : (K : ℝ) * (t : ℝ) < e) :
    0 < S.killedLaw t (Ioo v w) := by
  let φ := scalarLampertiPrimitive a c
  let α := φ l + e
  let β := φ u - e
  let D := Ioo (φ v + e) (φ w - e)
  let Y := fun r ω => φ x + B r ω
  let τ := scalarInteriorExit S.path l u V
  let ρ := scalarInteriorExit Y α β V
  have hV : 0 < V := ht.trans htV
  have hlu := hlv.trans (hvw.trans hwu)
  have hl := hI ⟨le_rfl,hlu.le⟩
  have hu := hI ⟨hlu.le,le_rfl⟩
  have hv := hI ⟨hlv.le,(hvw.trans hwu).le⟩
  have hw := hI ⟨(hlv.trans hvw).le,hwu.le⟩
  have hMono := lamperti_strictMonoOn R hc
  have hmB (r) := ((hBa r).mono (ℱ.le r)).measurable
  have hD : MeasurableSet D := measurableSet_Ioo
  have hSub : D ⊆ Ioo α β := Ioo_subset_Ioo
    (by dsimp [α, φ]; linarith [hMono hl hv hlv]) (sub_le_sub_right (hMono hw hu hwu).le e)
  have hPositive : 0 < brownianCompactKilledLaw P B α β (φ x) V t D := by
    apply pos_iff_ne_zero.mpr
    intro hZero
    have hNull := (volume_restrict_absolutelyContinuous_brownianCompactKilledLaw hB hmB hStart ht htV) hZero
    rw [Measure.restrict_apply hD, inter_eq_left.mpr hSub, Real.volume_Ioo] at hNull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hBand)).ne' hNull
  have hmY : Measurable (Y t) := (hmB t).const_add _
  have hmS : Measurable (S.path t) := ((S.adapted t).mono (ℱ.le t)).measurable
  rw [brownianCompactKilledLaw, Measure.map_apply hmY hD, Measure.restrict_apply (hmY hD)] at hPositive
  rw [ScalarStoppedPrefixSDE.killedLaw, Measure.map_apply hmS measurableSet_Ioo,
    Measure.restrict_apply (hmS measurableSet_Ioo)]
  refine hPositive.trans_le (measure_mono_ae ?_)
  have hRep := (S.lamperti_prefix_of_regular C hC hV hx.1 hx.2 R hI c hc).2
  filter_upwards [hRep,hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω hB0 hEvent
  have hAliveBrown : t < ρ ω := hEvent.2
  have hBrownBounds (r : ℝ≥0) (hr : r ≤ t) : Y r ω ∈ Ioo α β := by
    have h := boundedClosedExitTime_before (scalarInteriorSensor Y α β) V ω r (hr.trans_lt hAliveBrown)
    change 0 < min (Y r ω-α) (β-Y r ω) at h
    exact ⟨sub_pos.mp (lt_min_iff.mp h).1, sub_pos.mp (lt_min_iff.mp h).2⟩
  have hNear (r : ℝ≥0) (hr : r ≤ τ ω) (hrt : r ≤ t) : |φ (S.path r ω)-Y r ω| < e := by
    let f := fun q : ℝ => scalarDiffusionGenerator a b φ (S.path q.toNNReal ω)
    have hDr := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (r : ℝ)) (f := f) (by simp [Real.volume_Ioc]) (fun q hq => by
        rw [Real.norm_eq_abs]
        exact hK _ (S.prefix_bounds hV hx.1 hx.2 ω
          ((Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hr)))
    have hang : |∫ q in Ioc (0 : ℝ) (r : ℝ), f q| ≤ (K : ℝ) * (r : ℝ) := by
      simpa only [Real.norm_eq_abs, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal r.coe_nonneg] using hDr
    have hEq := hω r hr
    simp only [hB0, sub_zero] at hEq
    have heq : φ (S.path r ω)-Y r ω = ∫ q in Ioc (0 : ℝ) (r : ℝ), f q := by
      dsimp [Y, f, φ]
      linarith only [hEq]
    rw [heq]
    exact (hang.trans (mul_le_mul_of_nonneg_left hrt K.coe_nonneg)).trans_lt hDrift
  have hAlive : t < τ ω := by
    by_contra! hStopped
    have hHit := boundedClosedExitTime_touch (scalarInteriorSensor S.path l u) V ω
      (scalarInteriorSensor_continuous S.path l u ω (S.continuous_path ω)) (hStopped.trans_lt htV)
    have hBounds := S.prefix_bounds hV hx.1 hx.2 ω (show τ ω ≤ τ ω from le_rfl)
    have hSmall := abs_lt.mp (hNear (τ ω) le_rfl hStopped)
    have hBrown := hBrownBounds (τ ω) hStopped
    have hlo : φ l < φ (S.path (τ ω) ω) := by linarith [hSmall.1, hBrown.1]
    have hup : φ (S.path (τ ω) ω) < φ u := by linarith [hSmall.2, hBrown.2]
    change min (S.path (τ ω) ω-l) (u-S.path (τ ω) ω) ≤ 0 at hHit
    rcases min_le_iff.mp hHit with h | h
    · have heq : S.path (τ ω) ω = l := le_antisymm (sub_nonpos.mp h) hBounds.1
      exact (ne_of_gt hlo) (congrArg φ heq)
    · have heq : S.path (τ ω) ω = u := le_antisymm hBounds.2 (sub_nonpos.mp h)
      exact (ne_of_lt hup) (congrArg φ heq)
  have hSmall := abs_lt.mp (hNear t hAlive.le le_rfl)
  have hEnd : Y t ω ∈ D := hEvent.1
  have hlo : φ v < φ (S.path t ω) := by linarith [hSmall.1,hEnd.1]
  have hup : φ (S.path t ω) < φ w := by linarith [hSmall.2,hEnd.2]
  have hz := hI (S.prefix_bounds hV hx.1 hx.2 ω hAlive.le)
  refine ⟨⟨?_,?_⟩,hAlive⟩
  · exact lt_of_not_ge (fun hn => hlo.not_ge (hMono.monotoneOn hz hv hn))
  · exact lt_of_not_ge (fun hn => hup.not_ge (hMono.monotoneOn hw hz hn))

namespace CompactScalarKernelFamily

variable (F : CompactScalarKernelFamily a b l u V hB ℱ hBa hind)

/-- Every open interval compactly inside the source domain receives positive
mass from each interior start at every positive time below the compact cap. -/
theorem kernel_pos_Ioo_of_regular
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) {v w : ℝ} (hlv : l < v) (hvw : v < w) (hwu : w < u)
    {t : ℝ≥0} (ht : 0 < t) (htV : t < V) : 0 < F.kernel (x,t) (Ioo v w) := by
  have hlu := hlv.trans (hvw.trans hwu)
  have hl := hI ⟨le_rfl,hlu.le⟩
  have hu := hI ⟨hlu.le,le_rfl⟩
  have hv := hI ⟨hlv.le,(hvw.trans hwu).le⟩
  have hw := hI ⟨(hlv.trans hvw).le,hwu.le⟩
  have hx := hI ⟨x.property.1.le,x.property.2.le⟩
  let φ := scalarLampertiPrimitive a x.val
  have hMono := lamperti_strictMonoOn R hx
  have hxlo : 0 < φ x.val - φ l := sub_pos.mpr (hMono hl hx x.property.1)
  have hxup : 0 < φ u - φ x.val := sub_pos.mpr (hMono hx hu x.property.2)
  have hvlo : 0 < φ v - φ l := sub_pos.mpr (hMono hl hv hlv)
  have hwup : 0 < φ u - φ w := sub_pos.mpr (hMono hw hu hwu)
  have hSpan : 0 < (φ w - φ v)/2 := div_pos (sub_pos.mpr (hMono hv hw hvw)) (by norm_num)
  let M := min (min (φ x.val - φ l) (φ u - φ x.val))
    (min (min (φ v - φ l) (φ u - φ w)) ((φ w - φ v)/2))
  have hM : 0 < M := lt_min (lt_min hxlo hxup) (lt_min (lt_min hvlo hwup) hSpan)
  let e := M/2
  have he : 0 < e := div_pos hM (by norm_num)
  have heM : e < M := by dsimp [e]; linarith
  have heX : e < min (φ x.val-φ l) (φ u-φ x.val) := heM.trans_le (min_le_left _ _)
  have heJ : e < min (φ v-φ l) (φ u-φ w) := heM.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have heS : e < (φ w-φ v)/2 := heM.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hBand : φ v + e < φ w - e := by linarith
  let J := Ioo v w
  have hJm : MeasurableSet J := measurableSet_Ioo
  have hJsub : J ⊆ Ioo l u := Ioo_subset_Ioo hlv.le hwu.le
  have hStart (q : Ioo l u) (hq : q.val = x.val ∨ q.val ∈ J) :
      φ q.val ∈ Ioo (φ l + e) (φ u - e) := by
    rcases hq with h | h
    · rw [h]
      have heX' := lt_min_iff.mp heX
      exact ⟨by linarith [heX'.1], by linarith [heX'.2]⟩
    · have hqI := hI ⟨q.property.1.le,q.property.2.le⟩
      have heJ' := lt_min_iff.mp heJ
      have hqlo := hMono hv hqI h.1
      have hqup := hMono hqI hw h.2
      exact ⟨by linarith [heJ'.1], by linarith [heJ'.2]⟩
  obtain ⟨K,hK⟩ := R.exists_lamperti_generator_bound hx hI
  have hLim : Tendsto (fun n : ℕ => (K : ℝ) * (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
        (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul ((K : ℝ) * (t : ℝ))
  obtain ⟨n,hn⟩ := (hLim.eventually (gt_mem_nhds he)).exists
  let d := t / ((n : ℝ≥0) + 1)
  have hd : 0 < d := div_pos ht (by positivity)
  have hDrift : (K : ℝ) * (d : ℝ) < e := by
    dsimp [d]
    rw [NNReal.coe_natCast, ← mul_div_assoc]
    exact hn
  have hFinish : ((n : ℝ≥0) + 1) * d = t := by
    dsimp [d]
    rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  have hTime (m : ℕ) (hm : m ≤ n) : ((m : ℝ≥0) + 1) * d ≤ t :=
    (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hm) (1 : ℝ≥0)) hd.le).trans_eq hFinish
  have hdV : d < V := (by simpa using hTime 0 (Nat.zero_le n) : d ≤ t).trans_lt htV
  have hSmall (q : Ioo l u) (hq : q.val = x.val ∨ q.val ∈ J) : 0 < F.kernel (q,d) J := by
    rw [F.kernel_apply]
    exact compactKilledLaw_pos_of_lamperti_band R hI hx q.property (F.stopped q)
      (F.cap q) (F.bounded q) K hK hd hdV hlv hvw hwu (hStart q hq) hBand hDrift
  let G := extendStartKernel measurableSet_Ioo F.kernel
  have hG : Measurable (fun y : ℝ => G (y,d)) :=
    G.measurable.comp (measurable_id.prodMk measurable_const)
  have hGm : Measurable (fun y => G (y,d) J) :=
    (Measure.measurable_coe hJm).comp hG
  have hNext (s : ℝ≥0) (hs : s+d < V) (hPos : 0 < F.kernel (x,s) J) :
      0 < F.kernel (x,s+d) J := by
    have hEq : F.kernel (x,s+d) = (F.kernel (x,s)).bind (fun y => G (y,d)) := by
      simpa only [F.kernel_apply, ScalarStoppedPrefixSDE.killedLaw, univ_inter] using
        F.restart_of_regular R hI hnull x s d hs (D := univ) MeasurableSet.univ
    rw [hEq, Measure.bind_apply hJm hG.aemeasurable]
    apply (lintegral_pos_iff_support hGm).mpr
    refine hPos.trans_le (measure_mono ?_)
    intro y hy
    have hyI := hJsub hy
    have heq := extendStartKernel_apply_of_mem measurableSet_Ioo F.kernel (y,d) hyI
    exact (show 0 < G (y,d) J from (congrArg (fun μ : Measure ℝ => μ J) heq).symm ▸
      hSmall ⟨y,hyI⟩ (Or.inr hy)).ne'
  have hParts (m : ℕ) (hm : m ≤ n) : 0 < F.kernel (x, ((m : ℝ≥0) + 1)*d) J := by
    induction m with
    | zero => simpa using hSmall x (Or.inl rfl)
    | succ m ih =>
      have hEq : ((m : ℝ≥0)+1)*d+d = ((m.succ : ℝ≥0)+1)*d := by
        rw [Nat.cast_succ]
        ring
      rw [← hEq]
      apply hNext _ (hEq ▸ (hTime m.succ hm).trans_lt htV)
      exact ih ((Nat.le_succ m).trans hm)
  simpa only [hFinish] using hParts n le_rfl

/-- The actual compact-killed kernel charges every open set that meets the
compact interior, for every positive time below the cap. -/
theorem kernel_pos_of_isOpen
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) {t : ℝ≥0} (ht : 0 < t) (htV : t < V)
    {O : Set ℝ} (hO : IsOpen O) (hON : (O ∩ Ioo l u).Nonempty) : 0 < F.kernel (x,t) O := by
  obtain ⟨y,hy⟩ := hON
  obtain ⟨v₀,w₀,hy₀,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hO.inter isOpen_Ioo).mem_nhds hy)
  let v := (v₀+y)/2
  let w := (y+w₀)/2
  have hv : v ∈ Ioo v₀ w₀ := ⟨by dsimp [v]; linarith [hy₀.1],
    by dsimp [v]; linarith [hy₀.1,hy₀.2]⟩
  have hw : w ∈ Ioo v₀ w₀ := ⟨by dsimp [w]; linarith [hy₀.1,hy₀.2],
    by dsimp [w]; linarith [hy₀.2]⟩
  have hvw : v < w := by dsimp [v,w]; linarith [hy₀.1,hy₀.2]
  exact (F.kernel_pos_Ioo_of_regular R hI hnull x (hsub hv).2.1 hvw (hsub hw).2.2 ht htV).trans_le
    (measure_mono ((Ioo_subset_Ioo hv.1.le hw.2.le).trans (hsub.trans inter_subset_left)))

end CompactScalarKernelFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
