module

public import LaguerreEvolution.Internal.GeometricMartingaleControl
public import LaguerreEvolution.Internal.MeanSquareGeometricLimit
public import LaguerreEvolution.Internal.L2MartingaleMesh
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Actual continuous limits of fast L² martingale sequences

The sequence hypotheses are martingale, continuity, square-integrability and
geometric terminal increment energies. Maximal inequalities and the actual
geometric-probability control produce compact-uniform path convergence.
No sample-path convergence or pre-existing limiting process is assumed.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.L2MartingaleLimit

theorem uniform_limsup_of_summable_increments {α : Type*} [TopologicalSpace α]
    (f : ℕ → α → ℝ) (hf : ∀ n, Continuous (f n)) (a : ℕ → ℝ) (ha : Summable a)
    (hbound : ∀ᶠ n in atTop, ∀ x, ‖f (n + 1) x - f n x‖ ≤ a n) :
    Continuous (fun x => limsup (fun n => f n x) atTop) ∧
      TendstoUniformlyOn f (fun x => limsup (fun n => f n x) atTop) atTop univ := by
  have hc := continuous_limsup_of_summable_increments f hf a ha hbound
  let D := fun n x => f (n + 1) x - f n x
  have hu := tendstoUniformlyOn_tsum_nat_eventually (f := D) (s := univ) ha
    (hbound.mono fun n hn x _ => hn x)
  have htel (N : ℕ) (x : α) : (∑ n ∈ Finset.range N, D n x) = f N x - f 0 x :=
    Finset.sum_range_sub (fun n => f n x) N
  have hp (x : α) : Tendsto (fun N => f N x) atTop (𝓝 (f 0 x + ∑' n, D n x)) := by
    have h := (hu.tendsto_at (mem_univ x)).const_add (f 0 x)
    exact h.congr' (Eventually.of_forall fun N => by rw [htel]; ring)
  refine ⟨hc.1, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with N hN x hx
  have he : limsup (fun n => f n x) atTop - f N x =
      (∑' n, D n x) - ∑ n ∈ Finset.range N, D n x := by
    rw [(hp x).limsup_eq, htel]
    ring
  rw [dist_eq_norm, he]
  simpa only [dist_eq_norm] using hN x hx

/-- Literal pointwise limsup of the full sequence; its convergence and
continuity are supplied by the theorems below. -/
noncomputable def l2MartingaleLimit {Ω : Type*} (M : ℕ → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => limsup (fun k => M k t ω) atTop

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem l2MartingaleLimit_stronglyAdapted (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hM : ∀ k, Martingale (M k) ℱ P) :
    StronglyAdapted ℱ (l2MartingaleLimit M) := by
  intro t
  exact (Measurable.limsup (fun k => (hM k).stronglyMeasurable t |>.measurable)).stronglyMeasurable

theorem increment_energy_on_horizon (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hM : ∀ k, Martingale (M k) ℱ P)
    (h2 : ∀ k t, MemLp (M k t) 2 P) (T : ℝ≥0) (A : ℝ)
    (hE : ∀ k, (∫ ω, (M (k + 1) T ω - M k T ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) :
    ∀ k t, t ≤ T →
      (∫ ω, (M (k + 1) t ω - M k t ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k := by
  intro k t ht
  let D := fun s ω => M (k + 1) s ω - M k s ω
  have hDm : Martingale D ℱ P := (hM (k + 1)).sub (hM k)
  have hD2 (s) : MemLp (D s) 2 P := (h2 (k + 1) s).sub (h2 k s)
  have he := l2Martingale_increment_energy ℱ D hDm hD2 t T ht
  have hn : 0 ≤ ∫ ω, (D T ω - D t ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hmono : (∫ ω, D t ω ^ 2 ∂P) ≤ ∫ ω, D T ω ^ 2 ∂P := by
    linarith only [he, hn]
  exact hmono.trans (hE k)

/-- A single full-measure event gives continuity and uniform convergence on
every compact prefix, produced from terminal increment energy alone. -/
theorem l2MartingaleLimit_common_paths (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hM : ∀ k, Martingale (M k) ℱ P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => M k t ω))
    (h2 : ∀ k t, MemLp (M k t) 2 P)
    (hE : ∀ T, ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
      (∫ ω, (M (k + 1) T ω - M k T ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) :
    ∀ᵐ ω ∂P, Continuous (fun t => l2MartingaleLimit M t ω) ∧
      ∀ T, TendstoUniformlyOn (fun k t => M k t ω) (fun t => l2MartingaleLimit M t ω)
        atTop (Icc 0 T) := by
  choose A hA hAE using hE
  let D := fun k t ω => M (k + 1) t ω - M k t ω
  have hDm (k) : Martingale (D k) ℱ P := (hM (k + 1)).sub (hM k)
  have hDc (k) : ∀ᵐ ω ∂P, Continuous (fun t => D k t ω) := by
    filter_upwards [hc (k + 1), hc k] with ω h₁ h₀
    exact h₁.sub h₀
  have hD2 (k t) : MemLp (D k t) 2 P := (h2 (k + 1) t).sub (h2 k t)
  have hsmall (m : ℕ) := ae_eventually_martingale_small_on_horizon ℱ D hDm hDc hD2
    (m : ℝ≥0) (A m) (hA m) (increment_energy_on_horizon ℱ M hM h2 m (A m) (hAE m))
  filter_upwards [ae_all_iff.mpr hc, ae_all_iff.mpr hsmall] with ω hcω hsmallω
  have hfreeze (m : ℕ) : Continuous (fun t => l2MartingaleLimit M (min t m) ω) ∧
      TendstoUniformlyOn (fun k t => M k (min t m) ω)
        (fun t => l2MartingaleLimit M (min t m) ω) atTop univ := by
    exact uniform_limsup_of_summable_increments (fun k t => M k (min t m) ω)
      (fun k => (hcω k).comp (continuous_id.min continuous_const))
      (fun k => (3 / 4 : ℝ) ^ k)
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(3 / 4 : ℝ)‖ < 1))
      ((hsmallω m).mono fun k hk t => hk (min t m) (min_le_right _ _))
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨m, htm⟩ := exists_nat_gt t
    have he : (fun s => l2MartingaleLimit M s ω) =ᶠ[𝓝 t]
        (fun s => l2MartingaleLimit M (min s m) ω) := by
      filter_upwards [Iio_mem_nhds htm] with s hs
      have hsm : s ≤ (m : ℝ≥0) := le_of_lt hs
      rw [min_eq_left hsm]
    exact (hfreeze m).1.continuousAt.congr_of_eventuallyEq he
  · intro T
    obtain ⟨m, hTm⟩ := exists_nat_gt T
    have hu : TendstoUniformlyOn (fun k t => M k t ω)
        (fun t => l2MartingaleLimit M (min t m) ω) atTop (Icc 0 T) :=
      ((hfreeze m).2.mono (s' := Icc 0 T) (subset_univ _)).congr
        (Eventually.of_forall fun k t ht => by
          dsimp only
          rw [min_eq_left (ht.2.trans hTm.le)])
    exact hu.congr_right (fun t ht => by
      dsimp only
      rw [min_eq_left (ht.2.trans hTm.le)])

theorem l2MartingaleLimit_mean_square (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hM : ∀ k, Martingale (M k) ℱ P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => M k t ω))
    (h2 : ∀ k t, MemLp (M k t) 2 P)
    (hE : ∀ T, ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
      (∫ ω, (M (k + 1) T ω - M k T ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) :
    ∀ t, MemLp (l2MartingaleLimit M t) 2 P ∧
      Tendsto (fun k => ∫ ω, (M k t ω - l2MartingaleLimit M t ω) ^ 2 ∂P) atTop (𝓝 0) := by
  intro t
  obtain ⟨A, hA, hAE⟩ := hE t
  obtain ⟨Z, hZ2, hZlim, _⟩ := mean_square_geometric_limit (fun k => M k t) (fun k => h2 k t) A hA hAE
  have hprob := real_tendstoInMeasure_of_mean_square_tendsto (fun k => M k t) Z
    (fun k => (h2 k t).sub hZ2) hZlim
  have hpath : ∀ᵐ ω ∂P, Tendsto (fun k => M k t ω) atTop (𝓝 (l2MartingaleLimit M t ω)) :=
    (l2MartingaleLimit_common_paths ℱ M hM hc h2 hE).mono fun ω h =>
      (h.2 t).tendsto_at ⟨bot_le, le_rfl⟩
  have heq : l2MartingaleLimit M t =ᵐ[P] Z := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae
      (fun k => ((hM k).stronglyMeasurable t).mono (ℱ.le t) |>.aestronglyMeasurable) hpath) hprob
  refine ⟨(memLp_congr_ae heq).mpr hZ2, ?_⟩
  have he (k) : (∫ ω, (M k t ω - l2MartingaleLimit M t ω) ^ 2 ∂P) =
      ∫ ω, (M k t ω - Z ω) ^ 2 ∂P :=
    integral_congr_ae (heq.mono fun ω h => congrArg (fun z : ℝ => (M k t ω - z) ^ 2) h)
  simpa only [he] using hZlim

theorem condExp_difference_energy_le (m : MeasurableSpace Ω) (F G : Ω → ℝ)
    (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    (∫ ω, (P[F | m] ω - P[G | m] ω) ^ 2 ∂P) ≤
      ∫ ω, (F ω - G ω) ^ 2 ∂P := by
  have hi : Integrable (fun ω => ‖F ω - G ω‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
      (hF.sub hG).integrable_sq
  have hJ := integral_norm_condExp_rpow_le (m := m) (μ := P)
    (f := fun ω => F ω - G ω) (p := 2) (by norm_num) hi
  have hCE : P[fun ω => F ω - G ω | m] =ᵐ[P]
      (fun ω => P[F | m] ω - P[G | m] ω) := by
    simpa only [Pi.sub_def] using
      condExp_sub (hF.integrable (by norm_num)) (hG.integrable (by norm_num)) m
  have he : (∫ ω, ‖P[fun ω => F ω - G ω | m] ω‖ ^ (2 : ℝ) ∂P) =
      ∫ ω, (P[F | m] ω - P[G | m] ω) ^ 2 ∂P := by
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact integral_congr_ae (hCE.mono fun ω h => congrArg (fun z : ℝ => z ^ 2) h)
  rw [he] at hJ
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hJ

/-- The produced continuous adapted limit is a true square-integrable
martingale, using conditional-expectation contraction and the produced L²
limits at the two deterministic times. -/
theorem l2MartingaleLimit_martingale (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hM : ∀ k, Martingale (M k) ℱ P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => M k t ω))
    (h2 : ∀ k t, MemLp (M k t) 2 P)
    (hE : ∀ T, ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
      (∫ ω, (M (k + 1) T ω - M k T ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) :
    Martingale (l2MartingaleLimit M) ℱ P := by
  have hL2 := l2MartingaleLimit_mean_square ℱ M hM hc h2 hE
  refine ⟨l2MartingaleLimit_stronglyAdapted ℱ M hM, ?_⟩
  intro s t hst
  have hCE2 : MemLp P[l2MartingaleLimit M t | ℱ s] 2 P :=
    (hL2 t).1.condExp (by norm_num)
  have hconvCE : Tendsto
      (fun k => ∫ ω, (M k s ω - P[l2MartingaleLimit M t | ℱ s] ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) ?_ (hL2 t).2
    intro k
    have hcontract := condExp_difference_energy_le (ℱ s) (M k t) (l2MartingaleLimit M t)
      (h2 k t) (hL2 t).1
    have he : (∫ ω, (P[M k t | ℱ s] ω - P[l2MartingaleLimit M t | ℱ s] ω) ^ 2 ∂P) =
        ∫ ω, (M k s ω - P[l2MartingaleLimit M t | ℱ s] ω) ^ 2 ∂P :=
      integral_congr_ae ((hM k).condExp_ae_eq hst |>.mono fun ω h =>
        congrArg (fun z : ℝ => (z - P[l2MartingaleLimit M t | ℱ s] ω) ^ 2) h)
    rw [he] at hcontract
    exact hcontract
  have hprobCE := real_tendstoInMeasure_of_mean_square_tendsto (fun k => M k s)
    P[l2MartingaleLimit M t | ℱ s] (fun k => (h2 k s).sub hCE2) hconvCE
  have hprobS := real_tendstoInMeasure_of_mean_square_tendsto (fun k => M k s)
    (l2MartingaleLimit M s) (fun k => (h2 k s).sub (hL2 s).1) (hL2 s).2
  exact tendstoInMeasure_ae_unique hprobCE hprobS

/-- Existence is produced from the analytic sequence hypotheses; the witness
is the literal limsup, not a supplied limiting process. -/
theorem exists_continuous_l2_martingale_limit (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hM : ∀ k, Martingale (M k) ℱ P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => M k t ω))
    (h2 : ∀ k t, MemLp (M k t) 2 P)
    (hE : ∀ T, ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
      (∫ ω, (M (k + 1) T ω - M k T ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) :
    ∃ X : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ X ∧ Martingale X ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧
        ∀ T, TendstoUniformlyOn (fun k t => M k t ω) (fun t => X t ω) atTop (Icc 0 T)) ∧
      ∀ t, MemLp (X t) 2 P ∧
        Tendsto (fun k => ∫ ω, (M k t ω - X t ω) ^ 2 ∂P) atTop (𝓝 0) :=
  ⟨l2MartingaleLimit M, l2MartingaleLimit_stronglyAdapted ℱ M hM,
    l2MartingaleLimit_martingale ℱ M hM hc h2 hE,
    l2MartingaleLimit_common_paths ℱ M hM hc h2 hE,
    l2MartingaleLimit_mean_square ℱ M hM hc h2 hE⟩

end MatrixBougerol.L2MartingaleLimit
