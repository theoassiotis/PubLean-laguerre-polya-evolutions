import ISDE.Finite.ParticleSameNoiseApproximation
import ISDE.Finite.ParticleNoiseLimit
import ISDE.Finite.ParticleEntranceDrift
import Mathlib.Topology.MetricSpace.Thickening

/-! On a positive compact interval, a strictly ordered limit stays a
positive distance from the collision set. This gives literal convergence
of the drift integrals along the same-noise simple approximants. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

private theorem isOpen_strictOrderedRows (N : ℕ) : IsOpen {y : Fin N → ℝ | StrictAnti y} := by
  unfold StrictAnti
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply i)

private theorem continuousOn_drift_on_strictOrderedRows (η : ℝ) (i : Fin N) :
    ContinuousOn (fun y => unscaledInteractingDrift η y i) {y : Fin N → ℝ | StrictAnti y} := by
  apply ContinuousOn.add
  · exact (((continuous_apply i : Continuous (fun x : Fin N → ℝ => x i)).const_mul (-(η/2))).add
      (continuous_const (y := (1/2:ℝ)))).continuousOn
  · apply continuousOn_finsetSum
    intro j _
    by_cases hij : j = i
    · simpa only [interaction, ite_eq_left hij] using
        (continuous_const.continuousOn : ContinuousOn (fun _ : Fin N → ℝ => (0:ℝ)) {y | StrictAnti y})
    simp only [interaction, ite_eq_right hij]
    exact ((continuous_apply i).mul (continuous_apply j)).continuousOn.div
      ((continuous_apply i).sub (continuous_apply j)).continuousOn fun y hy =>
        sub_ne_zero.mpr fun h => hij (hy.injective h).symm

/-- Ordinary integrals of the singular drift converge on each positive
time window of a locally uniform simple sequence with a simple limit. -/
theorem tendsto_particleDrift_integral_positiveInterval (η : ℝ) (i : Fin N)
    (Y : ℝ≥0 → Fin N → ℝ) (X : ℕ → ℝ≥0 → Fin N → ℝ)
    (hYc : Continuous Y) (hXc : ∀ n, Continuous (X n))
    (hY : ∀ t > 0, StrictAnti (Y t)) (hX : ∀ n t, StrictAnti (X n t))
    (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t)
    (hU : TendstoUniformlyOn X Y atTop (Icc 0 t)) :
    Tendsto (fun n => ∫ r in Ioc (s:ℝ) (t:ℝ), unscaledInteractingDrift η (X n r.toNNReal) i)
      atTop (𝓝 (∫ r in Ioc (s:ℝ) (t:ℝ), unscaledInteractingDrift η (Y r.toNNReal) i)) := by
  let K := Y '' Icc s t
  let U := {y : Fin N → ℝ | StrictAnti y}
  let b (y : Fin N → ℝ) := unscaledInteractingDrift η y i
  have hK : IsCompact K := isCompact_Icc.image hYc
  have hKU : K ⊆ U := by
    rintro _ ⟨u,hu,rfl⟩
    exact hY u (hs.trans_le hu.1)
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open (isOpen_strictOrderedRows N) hKU
  have hb : ContinuousOn b U := continuousOn_drift_on_strictOrderedRows η i
  obtain ⟨C,hC⟩ := hK.cthickening.exists_bound_of_continuousOn (hb.mono hδU)
  have hXmeas (n : ℕ) : IntegrableOn (fun r : ℝ => b (X n r.toNNReal)) (Ioc (s:ℝ) (t:ℝ)) := by
    have hc : ContinuousOn (fun r : ℝ => b (X n r.toNNReal)) (Icc (s:ℝ) (t:ℝ)) :=
      hb.comp ((hXc n).comp continuous_real_toNNReal).continuousOn (fun _ _ => hX n _)
    exact (ContinuousOn.intervalIntegrable_of_Icc (NNReal.coe_le_coe.mpr hst) hc).1
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun n => (hXmeas n).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hδ] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrs : s ≤ r.toNNReal := NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hr.1.le)]
      exact hr.1.le)
    have hrt : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).mpr hr.2
    have hM : Y r.toNNReal ∈ K := mem_image_of_mem Y ⟨hrs,hrt⟩
    exact hC _ (Metric.mem_cthickening_of_dist_le _ _ δ K hM
      (by simpa only [dist_comm] using (hn _ ⟨zero_le,hrt⟩).le))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hs' : 0 < r.toNNReal := Real.toNNReal_pos.mpr (s.coe_nonneg.trans_lt hr.1)
    have ht' : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).mpr hr.2
    exact (hb.continuousAt ((isOpen_strictOrderedRows N).mem_nhds (hY _ hs'))).tendsto.comp
      (hU.tendsto_at ⟨zero_le,ht'⟩)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
private theorem ae_particleLimit_equation_at_positive_endpoints
    (D : SourceBrownianBasis N Ω P) (η : ℝ) (xn : ℕ → strictPositiveFiniteChamber N)
    (X : ∀ n, StrictParticleSolution D η (xn n)) (Y : ℝ≥0 → Ω → Fin N → ℝ)
    (hYa : StronglyAdapted D.filtration Y) (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (hYs : ∀ᵐ w ∂P, ∀ t > 0, StrictAnti (Y t w))
    (hU : ∀ᵐ w ∂P, ∀ T, TendstoUniformlyOn (fun n t => (X n).X t w) (fun t => Y t w) atTop (Icc 0 T))
    (s t : ℝ≥0) (i : Fin N) (hs : 0 < s) (hst : s ≤ t) :
    ∀ᵐ w ∂P, Y t w i = Y s w i +
      (∫ r in Ioc (s:ℝ) (t:ℝ), unscaledInteractingDrift η (Y r.toNNReal w) i) +
      (unscaledParticleLocalIto D Y hYa hYc i t w - unscaledParticleLocalIto D Y hYa hYc i s w) := by
  let K (n : ℕ) (u : ℝ≥0) (w : Ω) := (X n).X u w i
  let L (u : ℝ≥0) (w : Ω) := Y u w i
  have hKa (n : ℕ) : StronglyAdapted D.filtration (K n) := fun u =>
    (continuous_apply i).comp_stronglyMeasurable ((X n).adapted u)
  have hLa : StronglyAdapted D.filtration L := fun u =>
    (continuous_apply i).comp_stronglyMeasurable (hYa u)
  have hKc (n : ℕ) : ∀ᵐ w ∂P, Continuous (fun u => K n u w) :=
    (X n).continuous.mono fun _ h => (continuous_apply i).comp h
  have hLc : ∀ᵐ w ∂P, Continuous (fun u => L u w) :=
    hYc.mono fun _ h => (continuous_apply i).comp h
  have hUL : ∀ᵐ w ∂P, ∀ T, TendstoUniformlyOn (fun n u => K n u w) (fun u => L u w) atTop (Icc 0 T) := by
    filter_upwards [hU] with w hw T
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hw T) ε hε] with n hn u hu
    have hLe : dist (L u w) (K n u w) ≤ dist (Y u w) ((X n).X u w) := by
      simpa only [dist_eq_norm, Pi.sub_apply] using norm_le_pi_norm (Y u w - (X n).X u w) i
    exact hLe.trans_lt (hn u hu)
  let Jn (n : ℕ) := unscaledParticleLocalIto D (X n).X (X n).adapted (X n).continuous i
  let J := unscaledParticleLocalIto D Y hYa hYc i
  have hConv (T : ℝ≥0) : TendstoInMeasure P (fun n => Jn n T) atTop (J T) :=
    continuousLocalIto_tendstoInMeasure_of_ae_locallyUniform (D.brownian i)
      D.filtration (D.adapted i) (D.independent i) K L hKa hLa hKc hLc hUL T
  obtain ⟨σ,hσ,htσ⟩ := (hConv t).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,hsτ⟩ := ((hConv s).comp hσ.tendsto_atTop).exists_seq_tendsto_ae
  let k := σ ∘ τ
  have hk : Tendsto k atTop atTop := hσ.tendsto_atTop.comp hτ.tendsto_atTop
  have hXc := ae_all_iff.mpr fun n => (X n).continuous
  have hXs := ae_all_iff.mpr fun n => (X n).strict
  have hXe := ae_all_iff.mpr fun n => (X n).equation
  have hXi := ae_all_iff.mpr fun n => (X n).ae_driftIntegrable
  filter_upwards [hXc,hXs,hXe,hXi,hYc,hYs,hU,htσ,hsτ] with w hwXc hwXs hwXe hwXi hwYc hwYs hwU hwt hws
  let a (n : ℕ) (r : ℝ) := unscaledInteractingDrift η ((X n).X r.toNNReal w) i
  let b (r : ℝ) := unscaledInteractingDrift η (Y r.toNNReal w) i
  have hDrift : Tendsto (fun n => ∫ r in Ioc (s:ℝ) (t:ℝ), a (k n) r) atTop
      (𝓝 (∫ r in Ioc (s:ℝ) (t:ℝ), b r)) :=
    (tendsto_particleDrift_integral_positiveInterval η i (fun u => Y u w)
      (fun n u => (X n).X u w) hwYc hwXc hwYs (fun n u => (hwXs n u).1) s t hs hst (hwU t)).comp hk
  have hXlim (u : ℝ≥0) (hu : u ≤ t) : Tendsto (fun n => (X (k n)).X u w i) atTop (𝓝 (Y u w i)) :=
    ((continuous_apply i).tendsto _).comp (((hwU t).tendsto_at ⟨zero_le,hu⟩).comp hk)
  have hJt : Tendsto (fun n => Jn (k n) t w) atTop (𝓝 (J t w)) := hwt.comp hτ.tendsto_atTop
  have hJs : Tendsto (fun n => Jn (k n) s w) atTop (𝓝 (J s w)) := hws
  have hSplit (n : ℕ) : (X n).X t w i = (X n).X s w i +
      (∫ r in Ioc (s:ℝ) (t:ℝ), a n r) + (Jn n t w - Jn n s w) := by
    have ht := hwXe n t i
    have hs' := hwXe n s i
    change (X n).X t w i = (xn n).val i + (∫ r in Ioc (0:ℝ) (t:ℝ), a n r) + Jn n t w at ht
    change (X n).X s w i = (xn n).val i + (∫ r in Ioc (0:ℝ) (s:ℝ), a n r) + Jn n s w at hs'
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (hwXi n i 0 (s:ℝ)) (hwXi n i (s:ℝ) (t:ℝ))
    rw [intervalIntegral.integral_of_le s.coe_nonneg, intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst),
      intervalIntegral.integral_of_le t.coe_nonneg] at hAdd
    change (∫ r in Ioc (0:ℝ) (s:ℝ), a n r) + (∫ r in Ioc (s:ℝ) (t:ℝ), a n r) =
      (∫ r in Ioc (0:ℝ) (t:ℝ), a n r) at hAdd
    linarith only [ht,hs',hAdd]
  exact tendsto_nhds_unique (hXlim t le_rfl)
    ((((hXlim s hst).add hDrift).add (hJt.sub hJs)).congr (fun n => (hSplit (k n)).symm))

private theorem intervalIntegrable_particleDrift_of_positiveEndpoints (η : ℝ) (i : Fin N)
    (Y : ℝ≥0 → Fin N → ℝ) (hYc : Continuous Y) (hYs : ∀ t > 0, StrictAnti (Y t))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r : ℝ => unscaledInteractingDrift η (Y r.toNNReal) i) volume a b := by
  have hc : ContinuousOn (fun r : ℝ => unscaledInteractingDrift η (Y r.toNNReal) i) (uIcc a b) := by
    apply (continuousOn_drift_on_strictOrderedRows η i).comp (hYc.comp continuous_real_toNNReal).continuousOn
    intro r hr
    exact hYs _ (Real.toNNReal_pos.mpr ((lt_min ha hb).trans_le hr.1))
  exact intervalIntegrable_iff.mpr
    ((ContinuousOn.intervalIntegrable_of_Icc (μ := volume) (min_le_max (a := a) (b := b)) hc).1)

set_option maxHeartbeats 1800000 in
/-- If the common-noise compact-uniform limit of strict solutions is
nonnegative and is strictly ordered at positive times, the literal SDE
holds from zero with locally integrable coordinate drifts. -/
theorem strictParticleLimit_aeEquation_of_strict_positive_times
    (D : SourceBrownianBasis N Ω P) (η : ℝ) (xn : ℕ → strictPositiveFiniteChamber N)
    (X : ∀ n, StrictParticleSolution D η (xn n)) (Y : ℝ≥0 → Ω → Fin N → ℝ)
    (hYa : StronglyAdapted D.filtration Y) (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (hYs : ∀ᵐ w ∂P, ∀ t > 0, StrictAnti (Y t w)) (hYp : ∀ᵐ w ∂P, ∀ t i, 0 ≤ Y t w i)
    (hU : ∀ᵐ w ∂P, ∀ T, TendstoUniformlyOn (fun n t => (X n).X t w) (fun t => Y t w) atTop (Icc 0 T)) :
    AEUnscaledParticleDriftIntegrable (P := P) η Y ∧ AEUnscaledParticleEquation D η Y hYa hYc := by
  let J (t : ℝ≥0) (w : Ω) (i : Fin N) := unscaledParticleLocalIto D Y hYa hYc i t w
  have hJa (i : Fin N) : StronglyAdapted D.filtration (fun t w => Y t w i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hYa t)
  have hYci (i : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => Y t w i) :=
    hYc.mono fun _ h => (continuous_apply i).comp h
  have hJci (i : Fin N) : ∀ᵐ w ∂P, Continuous (fun t => J t w i) :=
    (continuousLocalIto_spec (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      (fun t w => Y t w i) (hJa i) (hYci i)).2.1
  have hJc : ∀ᵐ w ∂P, Continuous (fun t => J t w) :=
    (ae_all_iff.mpr hJci).mono fun _ h => continuous_pi h
  have hJ0i (i : Fin N) : ∀ᵐ w ∂P, J 0 w i = 0 :=
    continuousLocalIto_zero_time (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      (fun t w => Y t w i) (hJa i) (hYci i)
  let f (w : Ω) (i : Fin N) (r : ℝ) := unscaledInteractingDrift η (Y r.toNNReal w) i
  let G (w : Ω) (i : Fin N) (u : ℝ≥0) := Y u w i - J u w i - ∫ r in (1:ℝ)..(u:ℝ), f w i r
  have hG (u : ℝ≥0) (hu : 0 < u) (i : Fin N) : ∀ᵐ w ∂P, G w i u = G w i 1 := by
    by_cases h : 1 ≤ u
    · have he := ae_particleLimit_equation_at_positive_endpoints D η xn X Y hYa hYc hYs hU 1 u i one_pos h
      filter_upwards [he] with w hw
      change Y u w i = Y 1 w i + (∫ r in Ioc (1:ℝ) (u:ℝ), f w i r) + (J u w i - J 1 w i) at hw
      simp only [G, NNReal.coe_one, intervalIntegral.integral_same, sub_zero,
        intervalIntegral.integral_of_le (by exact_mod_cast h : (1:ℝ) ≤ (u:ℝ))]
      linarith only [hw]
    · have h' := le_of_lt (not_le.mp h)
      have he := ae_particleLimit_equation_at_positive_endpoints D η xn X Y hYa hYc hYs hU u 1 i hu h'
      filter_upwards [he] with w hw
      change Y 1 w i = Y u w i + (∫ r in Ioc (u:ℝ) (1:ℝ), f w i r) + (J 1 w i - J u w i) at hw
      simp only [G, NNReal.coe_one, intervalIntegral.integral_same, sub_zero]
      rw [intervalIntegral.integral_symm (u:ℝ) (1:ℝ),
        intervalIntegral.integral_of_le (by exact_mod_cast h' : (u:ℝ) ≤ (1:ℝ))]
      linarith only [hw]
  let S := Ioi (0:ℝ≥0)
  let : Nonempty S := ⟨⟨1,show (0:ℝ≥0) < 1 from one_pos⟩⟩
  let d := TopologicalSpace.denseSeq S
  have hd : ∀ᵐ w ∂P, ∀ (i : Fin N) (n : ℕ), G w i (d n) = G w i 1 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => hG _ (d n).property i
  have hAll : ∀ᵐ w ∂P, (∀ (i : Fin N) (a b : ℝ), IntervalIntegrable (f w i) volume a b) ∧
      ∀ t i, Y t w i = Y 0 w i + (∫ r in Ioc (0:ℝ) (t:ℝ), f w i r) + J t w i := by
    filter_upwards [hYc,hYs,hYp,hJc,ae_all_iff.mpr hJ0i,hd] with w hwYc hwYs hwYp hwJc hwJ0 hwd
    have hInt (i : Fin N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (f w i) volume a b :=
      intervalIntegrable_particleDrift_of_positiveEndpoints η i (fun t => Y t w) hwYc hwYs ha hb
    have hGc (i : Fin N) : ContinuousOn (G w i) S := by
      apply ((continuous_apply i).comp (hwYc.sub hwJc)).continuousOn.sub
      intro u hu
      let a := min 1 (u:ℝ)/2
      let b := max 1 (u:ℝ)+1
      have hu₀ : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u from hu)
      have ha : 0 < a := half_pos (lt_min one_pos hu₀)
      have hamin : a < min 1 (u:ℝ) := half_lt_self (lt_min one_pos hu₀)
      have hmaxb : max 1 (u:ℝ) < b := lt_add_one _
      have hab : a ≤ b := (hamin.trans ((min_le_max (a := (1:ℝ)) (b := (u:ℝ))).trans_lt hmaxb)).le
      have h1 : (1:ℝ) ∈ uIcc a b := by
        rw [uIcc_of_le hab]
        exact ⟨(hamin.trans_le (min_le_left _ _)).le, ((le_max_left _ _).trans_lt hmaxb).le⟩
      have hNc : uIcc a b ∈ 𝓝 (u:ℝ) := by
        rw [uIcc_of_le hab]
        exact Icc_mem_nhds (hamin.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hmaxb)
      have hBc := (intervalIntegral.continuousOn_primitive_interval' (hInt i ha (hu₀.trans_le (le_max_right _ _) |>.trans hmaxb)) h1)
        (u:ℝ) (mem_of_mem_nhds hNc)
      exact ((hBc.continuousAt hNc).comp continuous_subtype_val.continuousAt).continuousWithinAt
    have hConst (i : Fin N) (u : ℝ≥0) (hu : 0 < u) : G w i u = G w i 1 := by
      have hEq := (TopologicalSpace.denseRange_denseSeq (α := S)).equalizer
        (continuousOn_iff_continuous_domRestrict.mp (hGc i)) (continuous_const (y := G w i 1))
        (funext (hwd i))
      exact congrFun hEq ⟨u,hu⟩
    have hEq (s t : ℝ≥0) (i : Fin N) (hs : 0 < s) (hst : s ≤ t) :
        Y t w i = Y s w i + (∫ r in Ioc (s:ℝ) (t:ℝ), f w i r) + (J t w i - J s w i) := by
      have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
      have ht' : 0 < (t:ℝ) := by exact_mod_cast hs.trans_le hst
      have hAdd := intervalIntegral.integral_add_adjacent_intervals (hInt i one_pos hs') (hInt i hs' ht')
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)] at hAdd
      have hGst := (hConst i s hs).trans ((hConst i t (hs.trans_le hst)).symm)
      dsimp only [G] at hGst
      linarith only [hGst,hAdd]
    obtain ⟨hI,hE⟩ := unscaledParticleEquation_from_positive_times η (fun t => Y t w) (fun t => J t w)
      hwYc hwJc hwYs hwYp hEq
    exact ⟨hI,fun t i => by simpa only [hwJ0 i,sub_zero] using hE t i⟩
  exact ⟨hAll.mono fun _ h => h.1,hAll.mono fun _ h => h.2⟩

end ISDE.Finite
