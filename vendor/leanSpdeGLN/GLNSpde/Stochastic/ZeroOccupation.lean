module

public import GLNSpde.Finite.ParticleIto
public import GLNSpde.Stochastic.SmallIto
public import GLNSpde.Stochastic.OccupationTest
import MatrixBougerol.ScalarFiniteDriverContinuousIto
import MatrixBougerol.JointInMeasureConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A continuous scalar semimartingale spends zero quadratic-variation
mass at zero. This local version uses the actual finite-driver Itô rule
and accommodates interval-integrable drifts without a moment bound. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.ScalarFiniteDriverContinuousIto

namespace GLNSpde

open Draft

/-- The density of quadratic variation vanishes on the zero set almost
everywhere in time. No assertion is made about the amount of ordinary time
spent at zero when the diffusion itself vanishes there. -/
theorem zero_occupation_of_scalarIto
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Fin n → Ω → Path ℝ} (hB : isBrownianFamily P F B)
    (U a : Process Ω ℝ) (hUa : StronglyAdapted F U)
    (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t : ℝ, IntervalIntegrable (fun r => a r.toNNReal ω) volume s t)
    (K : Fin n → Process Ω ℝ) (hKa : ∀ j, StronglyAdapted F (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hUI : ∀ T, (fun ω => U T ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω =>
      ∑ j, driverIto hB j (K j) (hKa j) (hKc j) T ω)
    (T : Time) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      U r.toNNReal ω = 0 → ∑ j, (K j r.toNNReal ω) ^ 2 = 0 := by
  let b (m : ℕ) : ℝ := (m : ℝ) + 1
  have hb (m : ℕ) : 0 < b m := by dsimp [b]; positivity
  let c (m : ℕ) : ℝ≥0 := ⟨2 / b m, by positivity⟩
  have hb_limit : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hcR : Tendsto (fun m => (c m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hb_limit
  have hc : Tendsto c atTop (𝓝 0) := NNReal.tendsto_coe.mp (by exact hcR)
  have h := fun m => continuous_finite_driver_scalar_ito_C2 (fun j t ω => B j ω t)
    hB.2.2.1 F (isBrownianFamily_stronglyAdapted hB) (isBrownianFamily_increment_indep hB)
    (fun _ _ hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t)
    (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
    U a ha hUa hUc K hKa hKc hUI
    (occupationTest (b m)) (occupationTest' (b m)) (occupationTest'' (b m))
    (contDiff_occupationTest _) (hasDerivAt_occupationTest (hb m).ne')
    (hasDerivAt_occupationTest' (hb m).ne') (c m) 8
    (norm_occupationTest'_le (hb m)) (norm_occupationTest''_le _)
  choose hLa hLc hformula using h
  let L (m : ℕ) (j : Fin n) : Process Ω ℝ :=
    fun t ω => occupationTest' (b m) (U t ω) * K j t ω
  let J (m : ℕ) (j : Fin n) : Ω → ℝ := driverIto hB j (L m j) (hLa m j) (hLc m j) T
  have hJ (j : Fin n) : TendstoInMeasure P (fun m => J m j) atTop (fun _ => 0) := by
    apply canonicalIto_tendstoInMeasure_zero_of_envelope (hB.2.2.1 j) F
      (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
      (fun m => L m j) (fun m => hLa m j) (fun m => hLc m j) (K j) (hKc j) c hc
    intro m
    apply Eventually.of_forall
    intro ω t
    change ‖occupationTest' (b m) (U t ω) * K j t ω‖ ≤ (c m : ℝ) * ‖K j t ω‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_occupationTest'_le (hb m) (U t ω)) (norm_nonneg _)
  have hJm (m : ℕ) (j : Fin n) : AEStronglyMeasurable (J m j) P :=
    (((continuousLocalIto_spec (hB.2.2.1 j) F
      (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
      (L m j) (hLa m j) (hLc m j)).1 T).mono (F.le T)).aestronglyMeasurable
  have hJsum : TendstoInMeasure P (fun m ω => ∑ j, J m j ω) atTop (fun _ => 0) := by
    simpa only [Finset.sum_const_zero] using
      MatrixBougerol.JointInMeasureConvergence.finite_sum_tendstoInMeasure Finset.univ
      (fun j m => J m j) (fun _ _ => (0 : ℝ)) (fun j _ m => hJm m j) (fun j _ => hJ j)
  obtain ⟨φ, hφ, hφJ⟩ := hJsum.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hformula, ha, hUc, ae_all_iff.mpr hKc, hφJ]
    with ω hω haω hUcω hKcω hJω
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let V (r : ℝ) := ∑ j, (K j r.toNNReal ω) ^ 2
  let S := {r : ℝ | U r.toNNReal ω = 0}
  let W := S.indicator (fun r => -2 * V r)
  have hVc : Continuous V := continuous_finsetSum _ (fun j _ =>
    ((hKcω j).comp continuous_real_toNNReal).pow 2)
  have hVi : Integrable V μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hVc.intervalIntegrable 0 T)
  have hVa (r : ℝ) : 0 ≤ V r := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (hUcω.comp continuous_real_toNNReal).measurable measurable_const
  have hWi : Integrable W μ := (hVi.const_mul (-2)).indicator hS
  have hg (x : ℝ) : Tendsto (fun m => occupationTest (b m) x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hi := (tendsto_inv_atTop_zero.comp hb_limit).pow 2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hi)
      (fun _ => norm_nonneg _) (fun m => norm_occupationTest_le (b m) x)
  have hA : Integrable (fun r : ℝ => a r.toNNReal ω) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (haω 0 T)
  have hD : Tendsto
      (fun m => ∫ r, occupationTest' (b m) (U r.toNNReal ω) * a r.toNNReal ω ∂μ)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound := hcR.mul_const (∫ r, ‖a r.toNNReal ω‖ ∂μ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using hbound) (fun _ => norm_nonneg _) fun m => ?_
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hA.norm.const_mul (c m : ℝ))
    exact Eventually.of_forall fun r => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_occupationTest'_le (hb m) _) (norm_nonneg _)
  have hQ : Tendsto
      (fun m => ∫ r, occupationTest'' (b m) (U r.toNNReal ω) * V r ∂μ) atTop
      (𝓝 (∫ r, W r ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun r => 8 * V r)
    · intro m
      have hdc : Continuous (occupationTest'' (b m)) := by
        unfold occupationTest''
        have h : Continuous (fun x : ℝ => (b m * x) ^ 2) :=
          (continuous_const.mul continuous_id).pow 2
        exact ((continuous_const.mul h).sub continuous_const).div
          ((continuous_const.add h).pow 3) (fun x => by positivity)
      exact ((hdc.comp (hUcω.comp continuous_real_toNNReal)).mul hVc).stronglyMeasurable.aestronglyMeasurable
    · exact hVi.const_mul 8
    · intro m
      exact Eventually.of_forall fun r => by
        rw [norm_mul, Real.norm_of_nonneg (hVa r)]
        exact mul_le_mul_of_nonneg_right (norm_occupationTest''_le _ _) (hVa r)
    · exact Eventually.of_forall fun r => by
        have hh := (occupationTest''_tendsto hb_limit (U r.toNNReal ω)).mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => V r) atTop (𝓝 (V r)))
        by_cases hr : r ∈ S
        · have hr' : U r.toNNReal ω = 0 := hr
          simpa only [W, indicator_of_mem hr, hr', ite_eq_left rfl, ↓reduceIte] using hh
        · have hr' : U r.toNNReal ω ≠ 0 := hr
          simpa only [W, indicator_of_notMem hr, ite_eq_right hr', zero_mul] using hh
  have hl := ((hg (U T ω)).sub (hg (U 0 ω))).comp hφ.tendsto_atTop
  have hr := (hJω.add (hD.comp hφ.tendsto_atTop)).add
    ((hQ.comp hφ.tendsto_atTop).const_mul (1 / 2 : ℝ))
  have he (m : ℕ) :
      occupationTest (b (φ m)) (U T ω) - occupationTest (b (φ m)) (U 0 ω) =
        (∑ j, J (φ m) j ω) +
        (∫ r, occupationTest' (b (φ m)) (U r.toNNReal ω) * a r.toNNReal ω ∂μ) +
        (1 / 2 : ℝ) * ∫ r, occupationTest'' (b (φ m)) (U r.toNNReal ω) * V r ∂μ := by
    simpa only [J, L, V, μ, driverIto, pow_two] using hω (φ m) T
  have hlim := tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun m => (he m).symm))
  have hzero : (∫ r, -W r ∂μ) = 0 := by rw [integral_neg]; linarith
  have hnonneg : 0 ≤ᵐ[μ] (fun r => -W r) := by
    apply Eventually.of_forall
    intro r
    by_cases hr : r ∈ S
    · simp only [Pi.zero_apply, W, indicator_of_mem hr]
      linarith [hVa r]
    · simp [W, indicator_of_notMem hr]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hWi.neg).mp hzero
  filter_upwards [hae] with r hr h0
  have hm : r ∈ S := h0
  simp only [W, indicator_of_mem hm] at hr
  change -(-2 * V r) = (0 : ℝ) at hr
  change V r = 0
  linarith only [hr]

end GLNSpde
