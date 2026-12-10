module

public import LaguerrePolyaEvolutions.SignedMomentEstimate
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import GLNSpde.Stochastic.BoundedLocalMartingale
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Specialized bounded L² maximal estimates from the checked maximal-event
inequality, layer cake and rational-grid approximation of continuous paths. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace LaguerrePolyaEvolutions

/-- Layer cake turns the weak maximal-event inequality into the product estimate
used by the bounded L² Doob argument. -/
theorem bounded_weak_maximal_product_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgi : Integrable g μ)
    (hweak : ∀ ε : ℝ≥0, (ε : ℝ≥0∞)*μ {ω | (ε : ℝ) ≤ f ω} ≤
      ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ f ω}, g ω ∂μ)) :
    (∫⁻ ω, ENNReal.ofReal (f ω^2) ∂μ) ≤
      2*∫⁻ ω, ENNReal.ofReal (f ω*g ω) ∂μ := by
  let ν := μ.withDensity (fun ω => ENNReal.ofReal (g ω))
  have htail (t : ℝ) (ht : 0 < t) :
      μ {ω | t ≤ f ω}*ENNReal.ofReal (2*t) ≤ 2*ν {ω | t ≤ f ω} := by
    let ε : ℝ≥0 := ⟨t,ht.le⟩
    have hh := hweak ε
    have hε : (ε : ℝ) = t := rfl
    have hs : MeasurableSet {ω | t ≤ f ω} := measurableSet_le measurable_const hf
    have he : ENNReal.ofReal (∫ ω in {ω | t ≤ f ω}, g ω ∂μ) = ν {ω | t ≤ f ω} := by
      rw [withDensity_apply _ hs]
      exact ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (ae_of_all _ hg0)
    rw [hε, he] at hh
    have htcoe : (ε : ℝ≥0∞) = ENNReal.ofReal t := by
      rw [← hε]
      simp
    rw [htcoe] at hh
    calc
      _ = 2*(ENNReal.ofReal t*μ {ω | t ≤ f ω}) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
        ring
      _ ≤ _ := mul_le_mul le_rfl hh zero_le zero_le
  have hl := lintegral_comp_eq_lintegral_meas_le_mul_of_measurable μ hf0 hf
    (g := fun t : ℝ => 2*t) (fun _ _ => (show Continuous (fun t : ℝ => 2*t) by fun_prop).intervalIntegrable _ _) (by fun_prop) (fun t ht => by positivity)
  have hprim (x : ℝ) : (∫ t in (0 : ℝ)..x, 2*t) = x^2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp_rw [hprim] at hl
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {ω | t ≤ f ω}*ENNReal.ofReal (2*t) := hl
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), 2*ν {ω | t ≤ f ω} := by
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact htail t ht
    _ = 2*∫⁻ t in Ioi (0 : ℝ), ν {ω | t ≤ f ω} := by rw [lintegral_const_mul' _ _ (by norm_num)]
    _ = 2*∫⁻ ω, ENNReal.ofReal (f ω) ∂ν := by
      rw [← lintegral_eq_lintegral_meas_le ν (ae_of_all _ hf0) hf.aemeasurable]
    _ = _ := by
      rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul μ (hg.ennreal_ofReal) (hf.ennreal_ofReal)]
      congr 1
      apply lintegral_congr
      intro ω
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hg0 ω)]
      rw [mul_comm]

/-- Young's inequality finishes the bounded L² maximal estimate once the weak
maximal-event inequality is known. No Hölder or BDG theorem is assumed. -/
theorem bounded_weak_maximal_L2 {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (C : ℝ) (hC : 0 ≤ C) (hfC : ∀ ω, f ω ≤ C) (hgC : ∀ ω, g ω ≤ C)
    (hweak : ∀ ε : ℝ≥0, (ε : ℝ≥0∞)*μ {ω | (ε : ℝ) ≤ f ω} ≤
      ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ f ω}, g ω ∂μ)) :
    (∫ ω, f ω^2 ∂μ) ≤ 4*∫ ω, g ω^2 ∂μ := by
  have hfi : Integrable (fun ω => f ω^2) μ := Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable
    (C^2) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hf0 ω, hfC ω])
  have hgi : Integrable (fun ω => g ω^2) μ := Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable
    (C^2) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hg0 ω, hgC ω])
  have hg1 : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]; exact hgC ω)
  have hfg : Integrable (fun ω => f ω*g ω) μ := Integrable.of_bound (hf.mul hg).aestronglyMeasurable
    (C^2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 ω) (hg0 ω))]
      simpa only [pow_two] using mul_le_mul (hfC ω) (hgC ω) (hg0 ω) hC)
  have hprod := bounded_weak_maximal_product_bound μ f g hf hg hf0 hg0 hg1 hweak
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun ω => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hfg (ae_of_all _ fun ω => mul_nonneg (hf0 ω) (hg0 ω))] at hprod
  have hfg0 : 0 ≤ ∫ ω, f ω*g ω ∂μ := integral_nonneg fun ω => mul_nonneg (hf0 ω) (hg0 ω)
  have hp : (∫ ω, f ω^2 ∂μ) ≤ 2*∫ ω, f ω*g ω ∂μ := by
    have ht : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [ht, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hprod
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hprod
  have hy := integral_mono (hfg.const_mul 2) ((hfi.div_const 2).add (hgi.const_mul 2))
    (fun ω => by
      change 2*(f ω*g ω) ≤ f ω^2/2+2*g ω^2
      nlinarith [sq_nonneg (f ω-2*g ω)])
  simp only [Pi.add_apply] at hy
  rw [integral_const_mul, integral_add (hfi.div_const 2) (hgi.const_mul 2),
    integral_div, integral_const_mul] at hy
  linarith

/-- Specialized finite-grid L² Doob inequality for a bounded nonnegative
submartingale, obtained from Mathlib's checked maximal-event inequality. -/
theorem bounded_nonneg_submartingale_finite_L2 {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ m} {f : ℕ → Ω → ℝ}
    (hsub : Submartingale f F μ) (h0 : ∀ k ω, 0 ≤ f k ω)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ k ω, f k ω ≤ C) (n : ℕ) :
    (∫ ω, ((Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => f k ω))^2 ∂μ) ≤
      4*∫ ω, (f n ω)^2 ∂μ := by
  let S : Ω → ℝ := fun ω => (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => f k ω)
  have hSm : Measurable S := Finset.measurable_range_sup'' (fun k _ =>
    (hsub.stronglyMeasurable k).measurable.le (F.le k))
  have hSn (ω : Ω) : 0 ≤ S ω :=
    (h0 0 ω).trans (Finset.le_sup' (fun k => f k ω) (by simp))
  have hSC (ω : Ω) : S ω ≤ C := by
    apply Finset.sup'_le
    intro k _
    exact hbound k ω
  exact bounded_weak_maximal_L2 μ S (f n) hSm
    ((hsub.stronglyMeasurable n).measurable.le (F.le n)) hSn (h0 n) C hC hSC (hbound n)
    (fun ε => maximal_ineq hsub (fun k ω => h0 k ω) n)

/-- Absolute value preserves the submartingale inequality, by checked
conditional Jensen for absolute value. -/
theorem martingale_norm_submartingale {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ι : Type} [Preorder ι]
    {F : Filtration ι m} {M : ι → Ω → ℝ} (hM : Martingale M F μ) :
    Submartingale (fun k ω => ‖M k ω‖) F μ := by
  refine ⟨fun k => (hM.stronglyAdapted k).norm, ?_, fun k => (hM.integrable k).norm⟩
  intro i j hij
  have h := abs_condExp_ae_le_condExp_abs (μ := μ) (m := F i) (M j)
  filter_upwards [h, hM.2 i j hij] with ω hω heq
  simp only [Pi.abs_apply, Real.norm_eq_abs, heq] at hω ⊢
  convert! hω using 1

/-- Bounded real martingales satisfy the constant-four L² estimate on every
finite deterministic grid indexed by `ℕ`. -/
theorem bounded_martingale_finite_L2 {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    (hM : Martingale M F μ) (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ k ω, ‖M k ω‖ ≤ C) (n : ℕ) :
    (∫ ω, ((Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => ‖M k ω‖))^2 ∂μ) ≤
      4*∫ ω, (M n ω)^2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    bounded_nonneg_submartingale_finite_L2 (martingale_norm_submartingale hM)
      (fun k ω => norm_nonneg _) C hC hbound n

open GLNSpde.Draft

private noncomputable def maximalTimeGrid (T : Time) (N j : ℕ) : Time :=
  min ((j : Time)/((N : Time)+1)) T

private noncomputable def maximalGridEnd (T : Time) (N : ℕ) : ℕ :=
  Nat.ceil (((N : Time)+1)*T)

private theorem maximalTimeGrid_mono (T : Time) (N : ℕ) : Monotone (maximalTimeGrid T N) := by
  intro i j hij
  unfold maximalTimeGrid
  gcongr

private theorem maximalTimeGrid_end (T : Time) (N : ℕ) :
    maximalTimeGrid T N (maximalGridEnd T N) = T := by
  apply min_eq_right
  exact (LaguerreGeneral.Internal.upwardTimeGrid_bounds N T).1

private noncomputable def gridFiltration {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration Time m) (T : Time) (N : ℕ) : Filtration ℕ m where
  seq j := F (maximalTimeGrid T N j)
  mono' _ _ hij := F.mono (maximalTimeGrid_mono T N hij)
  le' j := F.le (maximalTimeGrid T N j)

private noncomputable def pathGridMaximum (p : Path ℝ) (T : Time) (N : ℕ) : ℝ :=
  (Finset.range (maximalGridEnd T N+1)).sup' Finset.nonempty_range_add_one
    (fun j => ‖p (maximalTimeGrid T N j)‖)

private theorem norm_le_prefixNorm (p : Path ℝ) {T t : Time} (ht : t ≤ T) :
    ‖p t‖ ≤ GLNSpde.prefixNorm T p := by
  let : CompactSpace (Icc (0 : Time) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (0 : Time) T, Time))).norm_coe_le_norm
    ⟨t,bot_le,ht⟩

private theorem prefixNorm_le_of_bound (p : Path ℝ) {T : Time} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ≤ T, ‖p t‖ ≤ C) : GLNSpde.prefixNorm T p ≤ C := by
  let : CompactSpace (Icc (0 : Time) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (ContinuousMap.norm_le _ hC).mpr (fun t => hb t.1 t.2.2)

private theorem pathGridMaximum_nonneg (p : Path ℝ) (T : Time) (N : ℕ) :
    0 ≤ pathGridMaximum p T N :=
  (norm_nonneg (p (maximalTimeGrid T N 0))).trans
    (Finset.le_sup' (fun j => ‖p (maximalTimeGrid T N j)‖)
      (by simp : (0 : ℕ) ∈ Finset.range (maximalGridEnd T N+1)))

private theorem pathGridMaximum_le (p : Path ℝ) (T : Time) (N : ℕ) :
    pathGridMaximum p T N ≤ GLNSpde.prefixNorm T p := by
  apply Finset.sup'_le
  intro j _
  exact norm_le_prefixNorm p (min_le_right _ _)

/-- Checked rational grids recover the compact-prefix supremum of each continuous path. -/
private theorem pathGridMaximum_tendsto_prefixNorm (p : Path ℝ) (T : Time) :
    Tendsto (pathGridMaximum p T) atTop (𝓝 (GLNSpde.prefixNorm T p)) := by
  obtain ⟨s,hs,hmax⟩ := (isCompact_Icc (a := (0 : Time)) (b := T)).exists_isMaxOn
    ⟨0,le_rfl,bot_le⟩ p.continuous.norm.continuousOn
  have he : GLNSpde.prefixNorm T p = ‖p s‖ := by
    exact le_antisymm (prefixNorm_le_of_bound p (norm_nonneg _) (fun t ht => hmax ⟨bot_le,ht⟩))
      (norm_le_prefixNorm p hs.2)
  let j : ℕ → ℕ := fun N => Nat.ceil (((N : Time)+1)*s)
  have hj (N : ℕ) : j N ≤ maximalGridEnd T N := by
    apply Nat.ceil_mono
    gcongr
    exact hs.2
  have htime : Tendsto (fun N => maximalTimeGrid T N (j N)) atTop (𝓝 s) := by
    change Tendsto (fun N => min (LaguerreGeneral.Internal.upwardTimeGrid N s) T) atTop (𝓝 s)
    have h := (LaguerreGeneral.Internal.upwardTimeGrid_tendsto s).min
      (show Tendsto (fun _ : ℕ => T) atTop (𝓝 T) from tendsto_const_nhds)
    simpa only [min_eq_left hs.2] using h
  have hnorm := p.continuous.norm.continuousAt.tendsto.comp htime
  rw [← he] at hnorm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hnorm tendsto_const_nhds
  · intro N
    exact Finset.le_sup' (fun k => ‖p (maximalTimeGrid T N k)‖)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hj N)))
  · exact pathGridMaximum_le p T

/-- Specialized continuous-time L² Doob inequality for a uniformly bounded
real martingale on a finite horizon. The finite-grid estimate is passed through
checked upward rational grids by dominated convergence. -/
theorem bounded_continuous_martingale_L2_maximal {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration Time m) (M : Ω → Path ℝ)
    (hM : Martingale (fun t ω => M ω t) F μ)
    (T : Time) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ω t, t ≤ T → ‖M ω t‖ ≤ C) :
    (∫ ω, (GLNSpde.prefixNorm T (M ω))^2 ∂μ) ≤ 4*∫ ω, (M ω T)^2 ∂μ := by
  have hgrid (N : ℕ) : Martingale (fun j ω => M ω (maximalTimeGrid T N j))
      (gridFiltration F T N) μ :=
    ⟨fun j => hM.stronglyAdapted _, fun i j hij => hM.2 _ _ (maximalTimeGrid_mono T N hij)⟩
  have hmaxm (N : ℕ) : Measurable (fun ω => pathGridMaximum (M ω) T N) :=
    Finset.measurable_range_sup'' (fun j _ =>
      ((hgrid N).stronglyMeasurable j).norm.measurable.le ((gridFiltration F T N).le j))
  have hmaxC (N : ℕ) (ω : Ω) : pathGridMaximum (M ω) T N ≤ C :=
    (pathGridMaximum_le (M ω) T N).trans (prefixNorm_le_of_bound _ hC (hb ω))
  have hbound (N : ℕ) : (∫ ω, (pathGridMaximum (M ω) T N)^2 ∂μ) ≤
      4*∫ ω, (M ω T)^2 ∂μ := by
    have h := bounded_martingale_finite_L2 (hgrid N) C hC
      (fun j ω => hb ω _ (min_le_right _ _)) (maximalGridEnd T N)
    simpa only [pathGridMaximum, maximalTimeGrid_end] using h
  have hlim : Tendsto (fun N => ∫ ω, (pathGridMaximum (M ω) T N)^2 ∂μ) atTop
      (𝓝 (∫ ω, (GLNSpde.prefixNorm T (M ω))^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C^2)
    · exact fun N => (hmaxm N).pow_const 2 |>.aestronglyMeasurable
    · exact integrable_const _
    · intro N
      apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [pathGridMaximum_nonneg (M ω) T N, hmaxC N ω]
    · exact ae_of_all _ (fun ω => (pathGridMaximum_tendsto_prefixNorm (M ω) T).pow 2)
  exact le_of_tendsto' hlim hbound

/-- The bounded compact-prefix square is integrable; this is proved independently
of the numerical maximal estimate using its measurable finite-grid limits. -/
theorem bounded_continuous_martingale_sup_square_integrable {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration Time m) (M : Ω → Path ℝ)
    (hM : Martingale (fun t ω => M ω t) F μ)
    (T : Time) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ω t, t ≤ T → ‖M ω t‖ ≤ C) :
    Integrable (fun ω => (GLNSpde.prefixNorm T (M ω))^2) μ := by
  have hm (N : ℕ) : AEStronglyMeasurable (fun ω => (pathGridMaximum (M ω) T N)^2) μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.pow_const
    exact Finset.measurable_range_sup'' (fun j _ =>
      (hM.stronglyMeasurable (maximalTimeGrid T N j)).norm.measurable.le (F.le _))
  have ha := aestronglyMeasurable_of_tendsto_ae atTop hm
    (ae_of_all μ (fun ω => (pathGridMaximum_tendsto_prefixNorm (M ω) T).pow 2))
  apply Integrable.of_bound ha (C^2)
  apply ae_of_all
  intro ω
  have hn : 0 ≤ GLNSpde.prefixNorm T (M ω) := by unfold GLNSpde.prefixNorm; exact norm_nonneg _
  have hle := prefixNorm_le_of_bound (M ω) hC (hb ω)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

/-- The original `F₀` cutoff is retained as an unnormalised set integral on the
same filtration. -/
theorem bounded_continuous_martingale_L2_maximal_initial_event {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration Time m) (M : Ω → Path ℝ)
    (hM : Martingale (fun t ω => M ω t) F μ) {A : Set Ω} (hA : MeasurableSet[F 0] A)
    (T : Time) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ω t, t ≤ T → ‖M ω t‖ ≤ C) :
    (∫ ω in A, (GLNSpde.prefixNorm T (M ω))^2 ∂μ) ≤
      4*∫ ω in A, (M ω T)^2 ∂μ :=
  bounded_continuous_martingale_L2_maximal (μ.restrict A) F M
    (martingale_restrict_initial_event hM hA) T C hC hb

private theorem stoppedRealPath_eq_stoppedProcess {Ω : Type} (M : Ω → Path ℝ)
    (σ : Ω → Time) :
    (fun t ω => stoppedRealPath (M ω) (σ ω) t) =
      stoppedProcess (fun t ω => M ω t) (fun ω => (σ ω : WithTop Time)) := by
  funext t ω
  change M ω (min t (σ ω)) = M ω (min (t : WithTop Time) (σ ω)).untopA
  rw [← WithTop.coe_min]
  simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- The stopped local-martingale version needed for the size residual: its
values before the finite stopping time have a deterministic uniform bound. -/
theorem bounded_stopped_local_martingale_L2_maximal_initial_event
    {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration Time m) (M : Ω → Path ℝ)
    (ha : StronglyAdapted F (fun t ω => M ω t))
    (hloc : isLocalMartingale μ F (fun t ω => M ω t))
    (σ : Ω → Time) (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop Time)))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ω t, t ≤ σ ω → ‖M ω t‖ ≤ C)
    {A : Set Ω} (hA : MeasurableSet[F 0] A) (T : Time) :
    (∫ ω in A, (GLNSpde.prefixNorm T (stoppedRealPath (M ω) (σ ω)))^2 ∂μ) ≤
      4*∫ ω in A, (M ω (min T (σ ω)))^2 ∂μ := by
  have hs := GLNSpde.martingale_stoppedLocal_of_uniformBound ha (fun ω => (M ω).continuous)
    hloc hσ C (fun ω t ht => hb ω t (WithTop.coe_le_coe.mp ht))
  have htrue : Martingale (fun t ω => stoppedRealPath (M ω) (σ ω) t) F μ := by
    rw [stoppedRealPath_eq_stoppedProcess]
    exact hs
  exact bounded_continuous_martingale_L2_maximal_initial_event μ F
    (fun ω => stoppedRealPath (M ω) (σ ω)) htrue hA T C hC
      (fun ω t _ => hb ω (min t (σ ω)) (min_le_right _ _))

end LaguerrePolyaEvolutions
