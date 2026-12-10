module

public import GLNSpde.Finite.Trace
public import GLNSpde.Stochastic.GoodAmplitudeExit
public import GLNSpde.Stochastic.BoundedLocalMartingale
import GLNSpde.Entire.GLResidual
import GLNSpde.Finite.PolynomialPath

/-! Rank-uniform control of the trace under the finite weak particle laws. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open MatrixBougerol.DeterministicExponentialIto

namespace GLNSpde

open Draft

/-- The finite enhanced mass with the drift removed by a deterministic
exponential. The rank scale is the one in the finite edge embedding. -/
noncomputable def glDiscountedTrace (θ : ℝ) {n : ℕ} (p : Path (WPlus n)) : Path ℝ :=
  ⟨fun t => Real.exp (-(θ / 2) * (t : ℝ)) * ∑ i, scaledRow (p t).1 i, by
    apply (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_subtype_val).comp p.continuous).div_const _⟩

theorem continuous_glDiscountedTrace (θ : ℝ) (n : ℕ) :
    Continuous (glDiscountedTrace θ : Path (WPlus n) → Path ℝ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : Path (WPlus n) × Time =>
    Real.exp (-(θ / 2) * (q.2 : ℝ)) * ∑ i, scaledRow (q.1 q.2).1 i)
  apply (Real.continuous_exp.comp (continuous_const.mul (NNReal.continuous_coe.comp continuous_snd))).mul
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_eval)).div_const _

theorem glDiscountedTrace_nonneg (θ : ℝ) {n : ℕ} (p : Path (WPlus n)) (t : Time) :
    0 ≤ glDiscountedTrace θ p t :=
  mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun i _ => scaledRow_nonneg (p t) i)

theorem glDiscountedTrace_zero (θ : ℝ) {n : ℕ} (p : Path (WPlus n)) :
    glDiscountedTrace θ p 0 = ∑ i, scaledRow (p 0).1 i := by
  change Real.exp (-(θ / 2) * ((0 : Time) : ℝ)) * _ = _
  simp

theorem measurable_glDiscountedTrace (θ : ℝ) (n : ℕ) (t : Time) :
    Measurable[pathFiltration t] (fun p : Path (WPlus n) => glDiscountedTrace θ p t) := by
  have h (i : Fin n) :
      Measurable[pathFiltration t] (fun p : Path (WPlus n) => scaledRow (p t).1 i) := by
    have hc : Continuous (fun x : WPlus n => scaledRow x.1 i) := by
      have he : Continuous (fun x : Fin n → ℝ => x i) := continuous_apply i
      exact (he.comp continuous_subtype_val).div_const _
    exact hc.measurable.comp (pathFiltration_measurable_eval t t le_rfl)
  exact (Finset.measurable_sum Finset.univ (fun i _ => h i)).const_mul _

/-- The discounted trace minus its starting value is a local martingale in
the actual finite particle filtration, for every supplied weak law of (7). -/
theorem finiteGL_discountedTrace_localMartingale (θ : ℝ) {n : ℕ} (μ : PathLaw (WPlus n))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i)) :
    isLocalMartingale (μ : Measure (Path (WPlus n))) pathFiltration
      (fun t p => glDiscountedTrace θ p t - glDiscountedTrace θ p 0) := by
  obtain ⟨Ω, mΩ, P, F, Y, B, hY, hYlaw, hYa, _, hB, hint, hSDE⟩ := hSDE
  let : MeasurableSpace Ω := mΩ
  let X : Process Ω (Fin n → ℝ) := fun t ω => scaledRow (Y ω t).1
  let S : Process Ω ℝ := fun t ω => ∑ i, X t ω i
  have hXa := stronglyAdapted_scaledRow Y hYa
  have hXc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => X t ω) :=
    Eventually.of_forall (continuous_scaledRow_path Y)
  have hSa : StronglyAdapted F S := fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hSc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => S t ω) :=
    hXc.mono fun _ hc => continuous_finsetSum _ fun i _ => (continuous_apply i).comp hc
  let K (i : Fin n) : Process Ω ℝ := fun t ω => X t ω i
  have hKa (i : Fin n) : StronglyAdapted F (K i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hKc (i : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => K i t ω) :=
    hXc.mono fun _ hc => (continuous_apply i).comp hc
  have hRep := discounted_trace_residual (θ / 2) hB S hSa hSc K hKa hKc
    (scaledGL_trace_residual θ Y hB hYa hint hSDE)
  let M : Process (Path (WPlus n)) ℝ := fun t p =>
    glDiscountedTrace θ p t - glDiscountedTrace θ p 0
  have hMa : StronglyAdapted pathFiltration M := fun t =>
    ((measurable_glDiscountedTrace θ n t).sub
      ((measurable_glDiscountedTrace θ n 0).mono (pathFiltration.mono bot_le) le_rfl)).stronglyMeasurable
  have hFil : ∀ t, (@pathFiltration (WPlus n) _ _ _ t).comap Y ≤ F t :=
    pathFiltration_comap_le F Y (fun t => by
      rw [BorelSpace.measurable_eq (α := WPlus n)]
      exact hYa t)
  let τ (k : ℕ) (p : Path (WPlus n)) := amplitudeExit (glDiscountedTrace θ p) k
  rw [← hYlaw]
  refine isLocalMartingale_map_of_finite_ito hY hFil hB id
    (fun j => expScale (-(θ / 2)) (K j))
    (fun j => expScale_adapted F _ _ (hKa j))
    (fun j => expScale_continuous _ _ (hKc j))
    M hMa (fun p => (glDiscountedTrace θ p).continuous.sub continuous_const) (fun p => sub_self _)
    ?_ τ (fun k => isStoppingTime_amplitudeExit _ (measurable_glDiscountedTrace θ n) k)
    (fun p => amplitudeExit_mono (glDiscountedTrace θ p))
    (fun p k => amplitudeExit_eventually_ge (glDiscountedTrace θ p) k) ?_
  · intro t
    filter_upwards [hRep] with ω hω
    simpa only [M, glDiscountedTrace_zero, glDiscountedTrace, ContinuousMap.coe_mk,
      expScale, S, X, id_eq, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul] using hω t
  · intro k
    refine ⟨k, ae_of_all _ fun ω hpos j t ht => ?_⟩
    have htr := amplitudeExit_through (glDiscountedTrace θ (Y ω)) k hpos ht
    have hi : scaledRow (Y ω t).1 j ≤ ∑ i, scaledRow (Y ω t).1 i :=
      Finset.single_le_sum (fun i _ => scaledRow_nonneg (Y ω t) i) (Finset.mem_univ j)
    change ‖Real.exp (-(θ / 2) * (t : ℝ)) * scaledRow (Y ω t).1 j‖ ≤ (k : ℝ)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (scaledRow_nonneg _ _))]
    exact (mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _)).trans
      ((Real.le_norm_self _).trans htr)

/-- The maximal inequality for the nonnegative discounted trace has the
same bound at every rank. The right side is the initial enhanced mass. -/
theorem finiteGL_discountedTrace_maximal (θ : ℝ) {n : ℕ} (μ : PathLaw (WPlus n))
    (x : WPlus n) (hstart : startsAt μ x)
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i))
    (T : Time) {a : ℝ} (ha : 0 < a) :
    a * (μ : Measure (Path (WPlus n))).real {p | a ≤ prefixNorm T (glDiscountedTrace θ p)} ≤
      ∑ i, scaledRow x.1 i := by
  let P : Measure (Path (WPlus n)) := μ
  let c := ∑ i, scaledRow x.1 i
  let Z : Path (WPlus n) → Path ℝ := glDiscountedTrace θ
  let X : Process (Path (WPlus n)) ℝ := fun t p => Z p t - Z p 0
  let A : Set (Path (WPlus n)) := {p | a ≤ prefixNorm T (Z p)}
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => scaledRow_nonneg x i
  change a * P.real A ≤ c
  by_cases hca : c ≤ a
  · have ha0 : ∀ᵐ p ∂P, Z p 0 = c := by
      filter_upwards [hstart] with p hp
      change glDiscountedTrace θ p 0 = c
      rw [glDiscountedTrace_zero, hp]
    let τ (p : Path (WPlus n)) := boundedLevelExit a T (Z p)
    let σ (p : Path (WPlus n)) : WithTop Time := τ p
    have hσ : IsStoppingTime pathFiltration σ :=
      isStoppingTime_boundedLevelExit Z (measurable_glDiscountedTrace θ n) a T
    have hXa : StronglyAdapted pathFiltration X := fun t =>
      ((measurable_glDiscountedTrace θ n t).sub
        ((measurable_glDiscountedTrace θ n 0).mono (pathFiltration.mono bot_le) le_rfl)).stronglyMeasurable
    have hXc (p : Path (WPlus n)) : Continuous (fun t => X t p) :=
      (Z p).continuous.sub continuous_const
    have hX := finiteGL_discountedTrace_localMartingale θ μ hSDE
    have hb : ∀ᵐ p ∂P, ∀ r : Time, (r : WithTop Time) ≤ σ p → ‖X r p‖ ≤ a + c := by
      filter_upwards [ha0] with p hp
      intro r hr
      have h0 : ‖Z p 0‖ ≤ a := by rwa [hp, Real.norm_of_nonneg hc]
      exact (norm_sub_le _ _).trans (add_le_add (boundedLevelExit_through h0 (WithTop.coe_le_coe.mp hr))
        (by rw [hp, Real.norm_of_nonneg hc]))
    have hM := martingale_stoppedLocal_of_ae_uniformBound hXa hXc hX hσ (a + c) hb
    let Y (p : Path (WPlus n)) := Z p (τ p)
    have hstopped (p : Path (WPlus n)) : stoppedProcess X σ T p = Y p - Z p 0 := by
      have hle : σ p ≤ (T : WithTop Time) := WithTop.coe_le_coe.mpr (boundedLevelExit_le a T (Z p))
      rw [stoppedProcess_eq_of_ge hle]
      change X ((τ p : WithTop Time).untopA) p = _
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have h0 (p : Path (WPlus n)) : stoppedProcess X σ 0 p = 0 := by
      have hle : ((0 : Time) : WithTop Time) ≤ σ p := WithTop.coe_le_coe.mpr bot_le
      rw [stoppedProcess_eq_of_le hle]
      exact sub_self _
    have hmeanM := hM.setIntegral_eq (show (0 : Time) ≤ T from bot_le)
      (s := Set.univ) MeasurableSet.univ
    simp only [setIntegral_univ, h0, integral_zero] at hmeanM
    have hYeq : (fun p => stoppedProcess X σ T p + c) =ᵐ[P] Y := by
      filter_upwards [ha0] with p hp
      rw [hstopped, hp]
      ring
    have hY : Integrable Y P := ((hM.integrable T).add (integrable_const c)).congr hYeq
    have hmean : (∫ p, Y p ∂P) = c := by
      rw [← integral_congr_ae hYeq, integral_add (hM.integrable T) (integrable_const c),
        ← hmeanM, zero_add, integral_const]
      simp
    have hy (p : Path (WPlus n)) : 0 ≤ Y p := glDiscountedTrace_nonneg θ p _
    have hsubset : A ⊆ {p | a ≤ Y p} := by
      intro p hp
      change a ≤ prefixNorm T (Z p) at hp
      change a ≤ Z p (τ p)
      have hyT : τ p ≤ T := boundedLevelExit_le a T (Z p)
      have hbnd : a ≤ ‖Z p (τ p)‖ := by
        by_cases hlt : τ p < T
        · exact boundedLevelExit_touch hlt
        · have he : τ p = T := hyT.antisymm (le_of_not_gt hlt)
          have hr : ∃ r ≤ T, a ≤ ‖Z p r‖ := by
            by_contra! h
            exact (not_lt_of_ge hp) (prefixNorm_lt_iff.mpr h)
          obtain ⟨r, hrT, hr⟩ := hr
          have hTr : T ≤ r := le_of_not_gt (fun hlt =>
            (not_lt_of_ge hr) (boundedLevelExit_before (he.symm ▸ hlt)))
          rw [he, ← hrT.antisymm hTr]
          exact hr
      rwa [Real.norm_of_nonneg (show 0 ≤ Z p (τ p) from hy p)] at hbnd
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) ha.le).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hy) hY a).trans_eq hmean)
  · have hm : P.real A ≤ 1 := by
      have h : P.real A ≤ P.real univ := measureReal_mono (subset_univ A)
      rwa [probReal_univ] at h
    exact (mul_le_mul_of_nonneg_left hm ha.le).trans (by simpa using (le_of_not_ge hca))

end GLNSpde
