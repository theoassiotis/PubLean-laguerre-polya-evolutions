module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSemigroup
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual interior lifetime has no atom at a finite deterministic time.
Measurable survival jumps give a zero atom at almost every time and start.
Chapman–Kolmogorov and positive-time absolute continuity propagate this to
every interior start and every finite time. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def timeBelow (u : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  u - (1/2 : ℝ≥0)^(n+1)

private theorem timeBelow_monotone (u : ℝ≥0) : Monotone (timeBelow u) := by
  apply monotone_nat_of_le_succ
  intro n
  apply tsub_le_tsub_left
  rw [pow_succ (1/2 : ℝ≥0) (n+1)]
  exact mul_le_of_le_one_right zero_le (by norm_num)

private theorem timeBelow_lt {u : ℝ≥0} (hu : 0 < u) (n : ℕ) : timeBelow u n < u :=
  tsub_lt_self hu (pow_pos (by norm_num) _)

private theorem timeBelow_tendsto (u : ℝ≥0) : Tendsto (timeBelow u) atTop (𝓝 u) := by
  have h := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1/2 : ℝ≥0) < 1)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => u - (1/2 : ℝ≥0)^(n+1)) atTop (𝓝 u)
  simpa only [tsub_zero, Function.comp_def] using (tendsto_const_nhds (x := u)).sub h

private theorem measurable_timeBelow (n : ℕ) : Measurable (fun u => timeBelow u n) :=
  measurable_id.sub measurable_const

/-- The possible mass of a finite lifetime atom is the left jump of its
strict-survival mass. The approaching sequence can be shifted by a fixed time. -/
private theorem lifetimeAtom_eq_survival_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ζ : Ω → WithTop ℝ≥0) (hζ : Measurable ζ)
    (u : ℝ≥0) (s : ℕ → ℝ≥0) (hsm : Monotone s) (hlt : ∀ n, s n < u)
    (hlim : Tendsto s atTop (𝓝 u)) :
    P {ω | ζ ω = (u : WithTop ℝ≥0)} =
      (⨅ n, P {ω | (s n : WithTop ℝ≥0) < ζ ω}) - P {ω | (u : WithTop ℝ≥0) < ζ ω} := by
  let U (v : ℝ≥0) := {ω | (v : WithTop ℝ≥0) < ζ ω}
  let V := {ω | (u : WithTop ℝ≥0) ≤ ζ ω}
  have hUm (v : ℝ≥0) : MeasurableSet (U v) := measurableSet_lt measurable_const hζ
  have hmono : Antitone (fun n => U (s n)) := fun _ _ hin ω hw =>
    (WithTop.coe_le_coe.mpr (hsm hin)).trans_lt hw
  have hEq : (⋂ n, U (s n)) = V := by
    ext ω
    simp only [mem_iInter, U, V, mem_ofPred_eq]
    constructor
    · intro hω
      have hc : Tendsto (fun n => (s n : WithTop ℝ≥0)) atTop (𝓝 (u : WithTop ℝ≥0)) :=
        (WithTop.continuous_coe.tendsto u).comp hlim
      exact le_of_tendsto' hc fun n => (hω n).le
    · exact fun hv n => (WithTop.coe_lt_coe.mpr (hlt n)).trans_le hv
  have hV : P V = ⨅ n, P (U (s n)) := by
    rw [← hEq]
    exact hmono.measure_iInter (fun n => (hUm (s n)).nullMeasurableSet)
      ⟨0,measure_ne_top P _⟩
  have hdiff : V \ U u = {ω | ζ ω = (u : WithTop ℝ≥0)} := by
    ext ω
    simp only [V, U, Set.mem_sdiff, mem_ofPred_eq, not_lt]
    exact ⟨fun h => h.2.antisymm h.1, fun h => h ▸ ⟨le_rfl,le_rfl⟩⟩
  have hsub : U u ⊆ V := fun ω h => show (u : WithTop ℝ≥0) ≤ ζ ω from le_of_lt h
  rw [← hdiff, measure_sdiff hsub (hUm u).nullMeasurableSet (measure_ne_top P _), hV]

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

private def survivalJump (q : ℝ × ℝ) : ℝ≥0∞ :=
  (⨅ n, F.realStartKernel R (q.1,timeBelow q.2.toNNReal n) univ) -
    F.realStartKernel R (q.1,q.2.toNNReal) univ

private theorem measurable_survivalJump : Measurable (F.survivalJump R) := by
  have h (u : ℝ → ℝ≥0) (hu : Measurable u) :
      Measurable (fun q : ℝ × ℝ => F.realStartKernel R (q.1,u q.2) univ) :=
    (Kernel.measurable_coe _ MeasurableSet.univ).comp
      (measurable_fst.prodMk (hu.comp measurable_snd))
  exact (Measurable.iInf fun n => h _ ((measurable_timeBelow n).comp measurable_real_toNNReal)).sub
    (h _ measurable_real_toNNReal)

private theorem survivalJump_eq_of_mem (x : I) (r : ℝ) :
    F.survivalJump R (x.val,r) = P {ω | (F.interior x).lifetime ω = (r.toNNReal : WithTop ℝ≥0)} := by
  let X := F.interior x
  have he (u : ℝ≥0) : F.realStartKernel R (x.val,u) univ =
      P {ω | (u : WithTop ℝ≥0) < X.lifetime ω} := by
    rw [F.realStartKernel_apply_of_mem R (x.val,u) x.property, X.killedLaw_mass]
  unfold survivalJump
  simp_rw [he]
  by_cases ht : 0 < r.toNNReal
  · exact (lifetimeAtom_eq_survival_sub P X.lifetime X.lifetime_isStoppingTime.measurable'
      r.toNNReal (timeBelow r.toNNReal) (timeBelow_monotone _) (timeBelow_lt ht)
      (timeBelow_tendsto _)).symm
  · have hr : r.toNNReal = 0 := le_antisymm (not_lt.mp ht) zero_le
    have hEmpty : {ω | X.lifetime ω = ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact (X.lifetime_pos ω).ne'
    rw [hr, hEmpty, measure_empty]
    simp only [timeBelow, zero_tsub, iInf_const, tsub_self]

private theorem ae_time_survivalJump_zero (x : ℝ) :
    ∀ᵐ r ∂(volume : Measure ℝ), F.survivalJump R (x,r) = 0 := by
  by_cases hx : x ∈ I
  · let y : I := ⟨x,hx⟩
    let X := F.interior y
    have hEq : MeasurableSet {q : ℝ × Ω | X.lifetime q.2 ≠ (q.1.toNNReal : WithTop ℝ≥0)} :=
      (measurableSet_eq_fun (X.lifetime_isStoppingTime.measurable'.comp measurable_snd)
        (WithTop.continuous_coe.measurable.comp (measurable_real_toNNReal.comp measurable_fst))).compl
    have hω (ω : Ω) : ∀ᵐ r ∂(volume : Measure ℝ), X.lifetime ω ≠ (r.toNNReal : WithTop ℝ≥0) := by
      by_cases htop : X.lifetime ω = ⊤
      · exact Eventually.of_forall fun _ he => WithTop.coe_ne_top (htop.symm.trans he).symm
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp htop
      have hu0 : 0 < u := WithTop.coe_lt_coe.mp (hu.symm ▸ X.lifetime_pos ω)
      have huAE : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ (u : ℝ) := by rw [ae_iff]; simp
      filter_upwards [huAE] with r hr he
      exact hr ((Real.toNNReal_eq_iff_eq_coe hu0.ne').mp (WithTop.coe_inj.mp (hu.trans he).symm))
    have h := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P) hEq).mpr
      (Eventually.of_forall hω)
    filter_upwards [h] with r hr
    rw [show F.survivalJump R (x,r) = P {ω | X.lifetime ω = (r.toNNReal : WithTop ℝ≥0)} from
      F.survivalJump_eq_of_mem R y r]
    simpa only [not_ne_iff] using ae_iff.mp hr
  · exact Eventually.of_forall fun r => by
      have he (u : ℝ≥0) : F.realStartKernel R (x,u) = 0 := F.realStartKernel_apply_of_notMem R (x,u) hx
      simp [survivalJump, he]

private theorem ae_time_ae_start_survivalJump_zero :
    ∀ᵐ r ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ), F.survivalJump R (x,r) = 0 := by
  have hm : MeasurableSet {q : ℝ × ℝ | F.survivalJump R q = 0} :=
    measurableSet_eq_fun (F.measurable_survivalJump R) measurable_const
  exact (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hm).mp
    (Eventually.of_forall (F.ae_time_survivalJump_zero R))

include R in
private theorem realStartKernel_survival_antitone (y : ℝ) :
    Antitone (fun t => F.realStartKernel R (y,t) univ) := by
  intro s t hst
  change F.realStartKernel R (y,t) univ ≤ F.realStartKernel R (y,s) univ
  by_cases hy : y ∈ I
  · let X := F.interior ⟨y,hy⟩
    rw [F.realStartKernel_apply_of_mem R (y,t) hy, F.realStartKernel_apply_of_mem R (y,s) hy,
      X.killedLaw_mass, X.killedLaw_mass]
    exact measure_mono fun _ h => (WithTop.coe_le_coe.mpr hst).trans_lt h
  · rw [F.realStartKernel_apply_of_notMem R (y,t) hy, F.realStartKernel_apply_of_notMem R (y,s) hy]

include R in
/-- There is no atom at any fixed finite time in the actual lifetime law.
The state where the process is killed need not have been classified. -/
theorem lifetime_measure_eq_time_zero
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) (t : ℝ≥0) : P {ω | (F.interior x).lifetime ω = (t : WithTop ℝ≥0)} = 0 := by
  let X := F.interior x
  by_cases ht : 0 < t
  · have : NeZero ((volume : Measure ℝ) (Ioo 0 (t : ℝ))) := ⟨by
      rw [Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by exact_mod_cast ht)⟩
    obtain ⟨r,hr,hGood⟩ := ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo).and
      (ae_restrict_of_ae (s := Ioo 0 (t : ℝ)) (F.ae_time_ae_start_survivalJump_zero R))).exists
    let q := r.toNNReal
    have hq0 : 0 < q := Real.toNNReal_pos.mpr hr.1
    have hq : q < t := by
      apply NNReal.coe_lt_coe.mp
      change (r.toNNReal : ℝ) < (t : ℝ)
      rw [Real.coe_toNNReal r hr.1.le]
      exact hr.2
    let s := t-q
    have hs : 0 < s := tsub_pos_of_lt hq
    have hst : s+q = t := tsub_add_cancel_of_le hq.le
    let ν := F.kernel R (x,s)
    let : IsFiniteMeasure ν := ⟨(F.kernel_mass_le_one R (x,s)).trans_lt ENNReal.one_lt_top⟩
    have hνac : ν ≪ volume := DriftTilt.lifetimeKilledLaw_absolutelyContinuous_of_regular X R hs
    let K (v : ℝ≥0) := fun y : ℝ => F.realStartKernel R (y,v)
    let G (v : ℝ≥0) (y : ℝ) := K v y univ
    have hKm (v : ℝ≥0) : Measurable (K v) :=
      (F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const)
    have hGm (v : ℝ≥0) : Measurable (G v) := (Measure.measurable_coe MeasurableSet.univ).comp (hKm v)
    have hAnti : Antitone (fun n y => G (timeBelow q n) y) := fun _ _ h y =>
      F.realStartKernel_survival_antitone R y (timeBelow_monotone q h)
    have hPoint : ∀ᵐ y ∂ν, (⨅ n, G (timeBelow q n) y) = G q y := by
      filter_upwards [hνac.ae_le hGood] with y hzero
      change (⨅ n, G (timeBelow q n) y) - G q y = 0 at hzero
      exact le_antisymm (tsub_eq_zero_iff_le.mp hzero)
        (le_iInf fun n => F.realStartKernel_survival_antitone R y (timeBelow_lt hq0 n).le)
    have hFin : (∫⁻ y, G (timeBelow q 0) y ∂ν) ≠ ⊤ := by
      apply ne_top_of_le_ne_top
        (show (∫⁻ _y, (1 : ℝ≥0∞) ∂ν) ≠ ⊤ from by simp)
      exact lintegral_mono fun y => F.realStartKernel_mass_le_one R (y,timeBelow q 0)
    have hInt : (⨅ n, ∫⁻ y, G (timeBelow q n) y ∂ν) = ∫⁻ y, G q y ∂ν := by
      rw [← lintegral_iInf (fun n => hGm (timeBelow q n)) hAnti hFin]
      exact lintegral_congr_ae hPoint
    have hCK (v : ℝ≥0) : P {ω | ((s+v : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω} =
        ∫⁻ y, G v y ∂ν := by
      calc
        _ = F.kernel R (x,s+v) univ := (X.killedLaw_mass (s+v)).symm
        _ = _ := by
          rw [F.chapman_kolmogorov R hnull, Measure.bind_apply MeasurableSet.univ (hKm v).aemeasurable]
    have hLimit : Tendsto (fun n => s+timeBelow q n) atTop (𝓝 t) :=
      hst ▸ (timeBelow_tendsto q).const_add s
    have hMono : Monotone (fun n => s+timeBelow q n) :=
      fun _ _ h => add_le_add_right (timeBelow_monotone q h) s
    have hlt (n : ℕ) : s+timeBelow q n < t :=
      (add_lt_add_right (timeBelow_lt hq0 n) s).trans_eq hst
    calc
      _ = (⨅ n, P {ω | ((s+timeBelow q n : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω}) -
          P {ω | ((s+q : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω} := by
        simpa only [hst] using lifetimeAtom_eq_survival_sub P X.lifetime
          X.lifetime_isStoppingTime.measurable' t _ hMono hlt hLimit
      _ = 0 := by simp_rw [hCK, hInt, tsub_self]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    apply ae_eq_empty.mp
    exact Eventually.of_forall fun ω => by
      change (X.lifetime ω = (t : WithTop ℝ≥0)) = (ω ∈ (∅ : Set Ω))
      rw [ht0, mem_empty_iff_false]
      exact eq_false (X.lifetime_pos ω).ne'

/-- Each bounded continuous test of the actual interior killed kernel is
continuous in observation time, for every real starting state. -/
theorem continuous_integral_realStartKernel
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : ℝ) (g : ℝ →ᵇ ℝ) :
    Continuous (fun t : ℝ≥0 => ∫ y, g y ∂F.realStartKernel R (x,t)) := by
  by_cases hx : x ∈ I
  · let z : I := ⟨x,hx⟩
    let X := F.interior z
    let A (t : ℝ≥0) := {ω | (t : WithTop ℝ≥0) < X.lifetime ω}
    let Y (t : ℝ≥0) := (A t).indicator (fun ω => g (X.path t ω))
    have hA (t : ℝ≥0) : MeasurableSet (A t) := ℱ.le t _ (X.survival_measurableSet t)
    have hXm (t : ℝ≥0) : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
    have hY (t : ℝ≥0) : (∫ y, g y ∂F.realStartKernel R (x,t)) = ∫ ω, Y t ω ∂P := by
      rw [F.realStartKernel_apply_of_mem R (x,t) hx, ScalarInteriorFamily.killedLaw]
      change (∫ y, g y ∂Measure.map (X.path t) (P.restrict (A t))) = _
      rw [integral_map (hXm t).aemeasurable g.continuous.aestronglyMeasurable,
        ← integral_indicator (hA t)]
    simp_rw [hY]
    apply continuous_iff_continuousAt.mpr
    intro t
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
    · exact Eventually.of_forall fun s =>
        ((g.continuous.measurable.comp (hXm s)).indicator (hA s)).aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun ω => by
        by_cases hw : ω ∈ A s
        · simpa only [Y, indicator_of_mem hw] using g.norm_coe_le_norm (X.path s ω)
        · simp only [Y, indicator_of_notMem hw, norm_zero, norm_nonneg]
    · exact integrable_const _
    · have hne : ∀ᵐ ω ∂P, X.lifetime ω ≠ (t : WithTop ℝ≥0) := by
        rw [ae_iff]
        simpa only [not_ne_iff] using F.lifetime_measure_eq_time_zero R hnull z t
      filter_upwards [X.path_continuousAt_before_lifetime, hne] with ω hc hω
      by_cases ht : (t : WithTop ℝ≥0) < X.lifetime ω
      · have hh : {s : ℝ≥0 | (s : WithTop ℝ≥0) < X.lifetime ω} ∈ 𝓝 t :=
          (isOpen_lt WithTop.continuous_coe continuous_const).mem_nhds ht
        have hm : ω ∈ A t := ht
        rw [show Y t ω = g (X.path t ω) from indicator_of_mem hm _]
        apply (g.continuous.continuousAt.comp (hc t ht)).tendsto.congr'
        filter_upwards [hh] with s hs
        have hm : ω ∈ A s := hs
        exact (indicator_of_mem hm (fun ω => g (X.path s ω))).symm
      · have ht' : X.lifetime ω < (t : WithTop ℝ≥0) := lt_of_le_of_ne (le_of_not_gt ht) hω
        have hh : {s : ℝ≥0 | X.lifetime ω < (s : WithTop ℝ≥0)} ∈ 𝓝 t :=
          (isOpen_lt continuous_const WithTop.continuous_coe).mem_nhds ht'
        have hm : ω ∉ A t := ht
        rw [show Y t ω = 0 from indicator_of_notMem hm _]
        apply tendsto_const_nhds.congr'
        filter_upwards [hh] with s hs
        have hm : ω ∉ A s := not_lt_of_gt hs
        exact (indicator_of_notMem hm (fun ω => g (X.path s ω))).symm
  · have he (t : ℝ≥0) : F.realStartKernel R (x,t) = 0 :=
      F.realStartKernel_apply_of_notMem R (x,t) hx
    simp_rw [he, integral_zero_measure]
    exact continuous_const

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
