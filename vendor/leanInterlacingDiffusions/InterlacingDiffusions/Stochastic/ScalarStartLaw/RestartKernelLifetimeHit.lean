module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival
public import InterlacingDiffusions.Stochastic.CompactExitDynkinGreen

/-! A hit of the nearer wall of an interior compact interval, before a fixed
cap, gives an actual surviving restart of a lifetime path. The complement
is controlled by the scale harmonic test and the Green exit-time bound. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A finite stopping time is measurable in its own stopped sigma algebra as
a finite-valued clock. -/
theorem stopping_time_nnreal_stopped_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) : Measurable[hr.measurableSpace] r := by
  let : MeasurableSpace Ω := hr.measurableSpace
  apply measurable_of_Iic
  intro u
  simpa only [preimage, mem_Iic, WithTop.coe_le_coe] using hr.measurableSet_le' u

namespace LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

private theorem exists_local_prefix_of_lifetime
    (y : I) {l u : ℝ} (hl : l ∈ I) (hu : u ∈ I) (hly : l < y.val) (hyu : y.val < u)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ Q : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u y.val δ,
      ∃ C : ℝ≥0, (∀ᵐ ω ∂P, ∀ t, ‖Q.noise t ω‖ ≤ (C : ℝ)) ∧
        ∀ᵐ ω ∂P, let r := scalarInteriorExit Q.path l u δ ω
          (r : WithTop ℝ≥0) < (F.interior y).lifetime ω ∧
            ∀ t ≤ r, Q.path t ω = (F.interior y).path t ω := by
  let X := F.interior y
  let D := exhaustionAtStart E (startingStage E y) (mem_startingStage E y)
  obtain ⟨nl,hnl⟩ := E.covers l hl
  obtain ⟨nu,hnu⟩ := E.covers u hu
  obtain ⟨nd,hnd⟩ := scalarInteriorHorizon_covers δ
  let k := max (max nl nu) nd
  have hdl : D.lower k < l := by
    exact (stage_inside ((le_max_left nl nu).trans ((le_max_left _ nd).trans (le_max_left k _))) hnl).1
  have hdu : u < D.upper k := by
    exact (stage_inside ((le_max_right nl nu).trans ((le_max_left _ nd).trans (le_max_left k _))) hnu).2
  have hdk : δ < scalarInteriorHorizon k := hnd.trans_le (scalarInteriorHorizon_monotone (le_max_right _ _))
  let S := X.prefix_data k
  let r := scalarInteriorExit S.path l u δ
  have hCap (ω : Ω) : r ω ≤ δ := boundedClosedExitTime_le _ _ _
  have hBounds (ω : Ω) (t : ℝ≥0) (ht : t ≤ r ω) : S.path t ω ∈ Icc l u :=
    scalarInteriorExit_bounds S.path l u δ ω (S.continuous_path ω) hδ
      (by rw [S.initial]; exact hly) (by rw [S.initial]; exact hyu) ht
  have hLife (ω : Ω) : r ω < X.clock k ω := by
    apply (scalarInteriorExit_survives_iff S.path (D.lower k) (D.upper k) ((hCap ω).trans_lt hdk) ω
      (S.continuous_path ω)).mpr
    intro t ht
    have hh := hBounds ω t ht
    exact ⟨hdl.trans_le hh.1,hh.2.trans_lt hdu⟩
  let Q : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u y.val δ := {
    path := S.path
    noise := S.noise
    drift := S.drift
    integral := S.integral
    adapted := S.adapted
    continuous_path := S.continuous_path
    initial := S.initial
    noise_adapted := S.noise_adapted
    noise_continuous := S.noise_continuous
    drift_adapted := S.drift_adapted
    drift_continuous := S.drift_continuous
    noise_prefix := S.noise_prefix.mono (fun ω hω t ht => hω t (ht.trans (hLife ω).le))
    drift_prefix := S.drift_prefix.mono (fun ω hω t ht => hω t (ht.trans (hLife ω).le))
    integral_adapted := S.integral_adapted
    integral_martingale := S.integral_martingale
    integral_continuous := S.integral_continuous
    integral_memLp := S.integral_memLp
    integral_terminal := S.integral_terminal
    equation := S.equation.mono (fun ω hω t ht => hω t (ht.trans (hLife ω).le)) }
  refine ⟨Q,X.noise_cap k,X.noise_bound k,?_⟩
  filter_upwards [X.path_prefix] with ω hp
  exact ⟨(X.clock_lt_lifetime_coverage ω (r ω)).mpr ⟨k,hLife ω⟩,
    fun t ht => (hp k t (ht.trans (hLife ω).le)).symm⟩

/-- Starting within a compact subinterval, the stopped event of reaching the
selected wall before the cap gives the actual live state at restart. The
probability of the complementary event satisfies the scale and Green bound. -/
theorem exists_capped_interior_wall_hit (R : ScalarDiffusionRegularOn a b I)
    (y : I) {l u z : ℝ} (hl : l ∈ I) (hu : u ∈ I)
    (hly : l < y.val) (hyu : y.val < u) (hz : z = l ∨ z = u)
    {c₀ : ℝ} (hc₀ : c₀ ∈ I) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (A : Set Ω),
      MeasurableSet[hr.measurableSpace] A ∧ (∀ ω, r ω ≤ δ) ∧
      (∀ᵐ ω ∂P, ω ∈ A → (r ω : WithTop ℝ≥0) < (F.interior y).lifetime ω ∧
        (F.interior y).path (r ω) ω = z) ∧
      P.real Aᶜ ≤ scalarDirichletPotential a b c₀ 1 l u (fun _ => 1) y.val / (δ : ℝ) +
        |scalarScalePrimitive a b c₀ 1 y.val-scalarScalePrimitive a b c₀ 1 z| /
          (scalarScalePrimitive a b c₀ 1 u-scalarScalePrimitive a b c₀ 1 l) := by
  obtain ⟨Q,C,hC,hQ⟩ := F.exists_local_prefix_of_lifetime y hl hu hly hyu hδ
  let r := scalarInteriorExit Q.path l u δ
  let L := fun ω => Q.path (r ω) ω
  have hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) := Q.exit_isStoppingTime
  have hrm := stopping_time_nnreal_stopped_measurable hr
  have hLm : Measurable[hr.measurableSpace] L := by
    convert measurable_stoppedValue (Q.adapted.isStronglyProgressive_of_continuous Q.continuous_path) hr using 1
    funext ω
    simp only [L, stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hCap (ω : Ω) : r ω ≤ δ := boundedClosedExitTime_le _ _ _
  have hlu := hly.trans hyu
  have hSeg : Icc l u ⊆ I := R.ordConnected.out hl hu
  have hBounds (ω : Ω) : L ω ∈ Icc l u := Q.prefix_bounds hδ hly hyu ω le_rfl
  let A := {ω | r ω < δ} ∩ {ω | L ω = z}
  let BadCap := {ω | r ω = δ}
  let BadWall := {ω | r ω < δ} ∩ {ω | L ω ≠ z}
  have hA : MeasurableSet[hr.measurableSpace] A := by
    let : MeasurableSpace Ω := hr.measurableSpace
    exact (measurableSet_lt hrm measurable_const).inter (hLm (measurableSet_singleton z))
  have hcm : MeasurableSet BadCap := (hrm.mono hr.measurableSpace_le le_rfl) (measurableSet_singleton δ)
  have hwm : MeasurableSet BadWall := by
    have hr' := hrm.mono hr.measurableSpace_le le_rfl
    have hL' := hLm.mono hr.measurableSpace_le le_rfl
    exact (measurableSet_lt hr' measurable_const).inter (hL' (measurableSet_singleton z)).compl
  refine ⟨r,hr,A,hA,hCap,?_,?_⟩
  · filter_upwards [hQ] with ω hω hAω
    exact ⟨hω.1,(hω.2 (r ω) le_rfl).symm.trans hAω.2⟩
  · have hGreen := Q.expected_exit_le_green_potential R C hC hδ hly hyu (k := 1) hc₀ (by norm_num) hl hu
    have hDelay : P.real BadCap ≤ scalarDirichletPotential a b c₀ 1 l u (fun _ => 1) y.val / (δ : ℝ) := by
      have hI : (∫ ω, BadCap.indicator (fun _ => (δ : ℝ)) ω ∂P) ≤ ∫ ω, (r ω : ℝ) ∂P := by
        apply integral_mono ((integrable_const _).indicator hcm) hGreen.1
        intro ω
        by_cases hw : ω ∈ BadCap
        · have he : r ω = δ := hw
          rw [indicator_of_mem hw]
          change (δ : ℝ) ≤ (r ω : ℝ)
          rw [he]
        · simpa only [indicator_of_notMem hw] using (r ω).coe_nonneg
      rw [integral_indicator hcm,setIntegral_const,smul_eq_mul] at hI
      exact (le_div_iff₀ (NNReal.coe_pos.mpr hδ)).mpr (hI.trans hGreen.2)
    let s := scalarScalePrimitive a b c₀ 1
    have hs : StrictMonoOn s I := R.scalePrimitive_strictMonoOn hc₀ (by norm_num)
    have hden : 0 < s u-s l := sub_pos.mpr (hs hl hu hlu)
    have hTest := Q.exit_dynkin_local C hC hδ hly hyu (fun v hv => (R.positive v (hSeg hv)).le)
      R.isOpen s (R.scalePrimitive_contDiffOn hc₀ 1) hSeg
    have hZero (ω : Ω) : (∫ v in Ioc (0 : ℝ) (r ω : ℝ),
        scalarDiffusionGenerator a b s (Q.path v.toNNReal ω)) = 0 := by
      calc
        _ = ∫ _ in Ioc (0 : ℝ) (r ω : ℝ), (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro v hv
          exact R.scalePrimitive_generator_zero hc₀ (hSeg
            (Q.prefix_bounds hδ hly hyu ω (Real.toNNReal_le_iff_le_coe.mpr hv.2)))
        _ = 0 := integral_zero _ _
    have hMean : (∫ ω, s (L ω) ∂P) = s y.val := by
      have he := hTest.2.2
      change (∫ ω, s (L ω) ∂P) - s y.val =
        ∫ ω, (∫ v in Ioc (0 : ℝ) (r ω : ℝ), scalarDiffusionGenerator a b s
          (Q.path v.toNNReal ω)) ∂P at he
      simp only [hZero,integral_zero] at he
      exact sub_eq_zero.mp he
    let w (ω : Ω) := |s (L ω)-s z| / (s u-s l)
    have hwInt : Integrable w P := ((hTest.1.sub (integrable_const (s z))).abs).div_const _
    have hLoc : Integrable (fun ω => s (L ω)) P := hTest.1
    have hwMean : (∫ ω, w ω ∂P) = |s y.val-s z| / (s u-s l) := by
      change (∫ ω, |s (L ω)-s z| / (s u-s l) ∂P) = _
      rcases hz with hzl | hzu
      · have hω (ω : Ω) : 0 ≤ s (L ω)-s z := by
          rw [hzl]
          exact sub_nonneg.mpr (hs.monotoneOn hl (hSeg (hBounds ω)) (hBounds ω).1)
        have hy : 0 ≤ s y.val-s z := by rw [hzl]; exact sub_nonneg.mpr (hs hl y.property hly).le
        have hAbs : (fun ω => |s (L ω)-s z|) = fun ω => s (L ω)-s z :=
          funext fun ω => abs_of_nonneg (hω ω)
        rw [integral_div,hAbs,integral_sub hLoc (integrable_const _),hMean,integral_const,
          probReal_univ,one_smul,abs_of_nonneg hy]
      · have hω (ω : Ω) : s (L ω)-s z ≤ 0 := by
          rw [hzu]
          exact sub_nonpos.mpr (hs.monotoneOn (hSeg (hBounds ω)) hu (hBounds ω).2)
        have hy : s y.val-s z ≤ 0 := by rw [hzu]; exact sub_nonpos.mpr (hs y.property hu hyu).le
        have hAbs : (fun ω => |s (L ω)-s z|) = fun ω => -(s (L ω)-s z) :=
          funext fun ω => abs_of_nonpos (hω ω)
        rw [integral_div,hAbs,integral_neg,integral_sub hLoc (integrable_const _),hMean,integral_const,
          probReal_univ,one_smul,abs_of_nonpos hy]
    have hWall : P.real BadWall ≤ |s y.val-s z| / (s u-s l) := by
      have hI : (∫ ω, BadWall.indicator (fun _ => (1 : ℝ)) ω ∂P) ≤ ∫ ω, w ω ∂P := by
        apply integral_mono ((integrable_const _).indicator hwm) hwInt
        intro ω
        by_cases hBad : ω ∈ BadWall
        · have hend := Q.exit_endpoint_of_lt_cap hδ hly hyu ω hBad.1
          have hz' : L ω ≠ z := hBad.2
          have hOne : w ω = 1 := by
            change |s (L ω)-s z| / (s u-s l) = 1
            rcases hz with rfl | rfl
            · have he : L ω = u := hend.resolve_left hz'
              rw [he,abs_of_pos hden,div_self hden.ne']
            · have he : L ω = l := hend.resolve_right hz'
              rw [he,abs_sub_comm,abs_of_pos hden,div_self hden.ne']
          rw [indicator_of_mem hBad,hOne]
        · rw [indicator_of_notMem hBad]
          exact div_nonneg (abs_nonneg _) hden.le
      rw [integral_indicator hwm,setIntegral_const,smul_eq_mul,mul_one,hwMean] at hI
      exact hI
    have hBad : Aᶜ ⊆ BadCap ∪ BadWall := by
      intro ω hω
      by_cases hlt : r ω < δ
      · exact Or.inr ⟨hlt,fun h => hω ⟨hlt,h⟩⟩
      · exact Or.inl ((hCap ω).antisymm (not_lt.mp hlt))
    exact (measureReal_mono hBad).trans ((measureReal_union_le _ _).trans (add_le_add hDelay hWall))

/-- For all starts sufficiently close to an interior state, reaching that
state alive before the chosen cap fails with at most the prescribed probability.
The stopping time and stopped hit event come from the actual local prefix. -/
theorem eventually_nhds_capped_interior_hit (R : ScalarDiffusionRegularOn a b I)
    (x : I) {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : I in 𝓝 x,
      ∃ (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (A : Set Ω),
        MeasurableSet[hr.measurableSpace] A ∧ (∀ ω, r ω ≤ δ) ∧
        (∀ᵐ ω ∂P, ω ∈ A → (r ω : WithTop ℝ≥0) < (F.interior y).lifetime ω ∧
          (F.interior y).path (r ω) ω = x.val) ∧ P.real Aᶜ < ε := by
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (R.isOpen.mem_nhds x.property)
  let l := x.val-d/2
  let u := x.val+d/2
  have hlx : l < x.val := by dsimp [l]; linarith only [hd]
  have hxu : x.val < u := by dsimp [u]; linarith only [hd]
  have hl : l ∈ I := hball (by
    rw [Metric.mem_ball,Real.dist_eq]
    dsimp [l]
    rw [abs_of_nonpos (by linarith only [hd])]
    linarith only [hd])
  have hu : u ∈ I := hball (by
    rw [Metric.mem_ball,Real.dist_eq]
    dsimp [u]
    rw [abs_of_nonneg (by linarith only [hd])]
    linarith only [hd])
  let s := scalarScalePrimitive a b x.val 1
  let Bnd (l' u' : ℝ) (y : I) :=
    scalarDirichletPotential a b x.val 1 l' u' (fun _ => 1) y.val/(δ : ℝ) +
      |s y.val-s x.val|/(s u'-s l')
  have hBCont (l' u' : ℝ) (hl' : l' ∈ I) : Continuous (Bnd l' u') := by
    have hs : Continuous (fun y : I => s y.val) :=
      continuousOn_iff_continuous_domRestrict.mp (R.scalePrimitive_contDiffOn x.property 1).continuousOn
    have hG : Continuous (fun y : I => scalarDirichletPotential a b x.val 1 l' u' (fun _ => 1) y.val) :=
      continuousOn_iff_continuous_domRestrict.mp ((R.dirichletPotential_contDiffOn
        (r := u') (k := 1) (f := fun _ => 1) continuousOn_const x.property (by norm_num) hl').continuousOn)
    exact (hG.div_const _).add ((hs.sub continuous_const).abs.div_const _)
  have hBL : Bnd l x.val x = 0 := by
    have hG := (R.dirichletPotential_boundary x.property (k := 1) (by norm_num) hl x.property hlx
      (fun _ => (1:ℝ))).2
    simp [Bnd,hG]
  have hBU : Bnd x.val u x = 0 := by
    have hG := (R.dirichletPotential_boundary x.property (k := 1) (by norm_num) x.property hu hxu
      (fun _ => (1:ℝ))).1
    simp [Bnd,hG]
  have hBLAt : ContinuousAt (Bnd l x.val) x := (hBCont l x.val hl).continuousAt
  have hBUAt : ContinuousAt (Bnd x.val u) x := (hBCont x.val u x.property).continuousAt
  obtain ⟨dL,hdL,hL⟩ := Metric.continuousAt_iff.mp hBLAt ε hε
  obtain ⟨dU,hdU,hU⟩ := Metric.continuousAt_iff.mp hBUAt ε hε
  let d₀ := min (d/2) (min dL dU)
  apply Metric.mem_nhds_iff.mpr
  refine ⟨d₀,lt_min (by positivity) (lt_min hdL hdU),?_⟩
  intro y hy
  have hxy : dist y x < d₀ := hy
  have hIn : y.val ∈ Ioo l u := by
    have hh : dist y.val x.val < d/2 := hxy.trans_le (min_le_left _ _)
    rw [Real.dist_eq,abs_lt] at hh
    exact ⟨by dsimp [l]; linarith only [hh.1],by dsimp [u]; linarith only [hh.2]⟩
  have hFinish (l' u' : ℝ) (hl' : l' ∈ I) (hu' : u' ∈ I)
      (hly : l' < y.val) (hyu : y.val < u') (hz : x.val = l' ∨ x.val = u')
      (hBound : Bnd l' u' y < ε) :
      ∃ (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (A : Set Ω),
        MeasurableSet[hr.measurableSpace] A ∧ (∀ ω, r ω ≤ δ) ∧
        (∀ᵐ ω ∂P, ω ∈ A → (r ω : WithTop ℝ≥0) < (F.interior y).lifetime ω ∧
          (F.interior y).path (r ω) ω = x.val) ∧ P.real Aᶜ < ε := by
    obtain ⟨r,hr,D,hD,hCap,hHit,hBad⟩ := F.exists_capped_interior_wall_hit R y hl' hu' hly hyu hz x.property hδ
    exact ⟨r,hr,D,hD,hCap,hHit,hBad.trans_lt hBound⟩
  rcases lt_trichotomy y.val x.val with hlt | heq | hgt
  · apply hFinish l x.val hl x.property hIn.1 hlt (Or.inr rfl)
    have hdy : dist y x < dL := hxy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hb := hL hdy
    rw [Real.dist_eq,hBL,sub_zero] at hb
    exact (abs_lt.mp hb).2
  · have h : y = x := Subtype.ext heq
    subst y
    refine ⟨fun _ => 0,isStoppingTime_const ℱ 0,univ,MeasurableSet.univ,fun _ => zero_le,?_,?_⟩
    · exact Eventually.of_forall fun ω _ => ⟨(F.interior x).lifetime_pos ω,(F.interior x).path_initial ω⟩
    · simpa only [compl_univ, measureReal_empty] using hε
  · apply hFinish x.val u x.property hu hgt hIn.2 (Or.inl rfl)
    have hdy : dist y x < dU := hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hb := hU hdy
    rw [Real.dist_eq,hBU,sub_zero] at hb
    exact (abs_lt.mp hb).2

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
