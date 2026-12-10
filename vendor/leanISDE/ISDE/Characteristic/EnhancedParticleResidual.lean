import ISDE.Characteristic.EnhancedDrift
import ISDE.Characteristic.InteractionPathContinuity
import ISDE.Characteristic.RelativeGapPaths
import ISDE.Characteristic.StoppingPastTests
import ISDE.Finite.ParticleDriftPrimitive

/-! The limiting residual of §4.2. Its drift retains the enhanced mass
surplus, and on an embedded finite path the only correction is t/(2N). -/

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Interval NNReal Topology

namespace ISDE

theorem measurable_enhancedParticleDrift (η : ℝ) (i : ℕ) :
    Measurable (enhancedParticleDrift η i) := by
  have hx (j : ℕ) : Measurable (fun a : OmegaPlus => (particles a).val j) :=
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_particles)).measurable
  have hγ : Measurable (fun a : OmegaPlus => (gamma a : ℝ)) :=
    (continuous_subtype_val.comp continuous_gamma).measurable
  have hm : Measurable (fun a : OmegaPlus => mass (particles a)) :=
    Measurable.tsum hx
  have hi (j : ℕ) : Measurable (fun a : OmegaPlus => interaction (particles a).val i j) := by
    unfold interaction
    by_cases h : j = i
    · simp only [ite_eq_left h]
      exact measurable_const
    · simp only [ite_eq_right h]
      exact ((hx i).mul (hx j)).div ((hx i).sub (hx j))
  rw [funext (enhancedParticleDrift_eq η i)]
  exact (((hx i).const_mul (-(η/2))).add (hγ.sub hm)).add (Measurable.tsum hi)

/-- The drift is continuous at isolated positive marked particles as a
restriction to their locus. Its interaction uses the canonical product. -/
theorem continuousOn_enhancedParticleDrift (η : ℝ) (i : ℕ) :
    ContinuousOn (enhancedParticleDrift η i)
      {a | 0 < (particles a).val i ∧ ∀ j ≠ i, (particles a).val j ≠ (particles a).val i} := by
  have hx : Continuous (fun a : OmegaPlus => (particles a).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)
  exact (hx.const_mul (-(η/2))).continuousOn.add (continuousOn_enhancedInteraction i)

theorem continuous_enhancedParticleDrift_along_strict (η : ℝ) (i : ℕ) (p : Path OmegaPlus)
    (hStrict : ∀ t, IsStrict (particles (p t))) :
    Continuous (fun r : ℝ => enhancedParticleDrift η i (p r.toNNReal)) :=
  (continuousOn_enhancedParticleDrift η i).comp_continuous
    (p.continuous.comp continuous_real_toNNReal)
    (fun r => ⟨(hStrict r.toNNReal).2 i, fun _ hj he => hj ((hStrict r.toNNReal).1.injective he)⟩)

/-- The candidate continuous local martingale in (122). -/
noncomputable def enhancedParticleResidual (η : ℝ) (i : ℕ) (t : Time) (p : Path OmegaPlus) : ℝ :=
  (particles (p t)).val i - (particles (p 0)).val i -
    ∫ r in (0:ℝ)..(t:ℝ), enhancedParticleDrift η i (p r.toNNReal)

@[simp] theorem enhancedParticleResidual_zero (η : ℝ) (i : ℕ) (p : Path OmegaPlus) :
    enhancedParticleResidual η i 0 p = 0 := by
  simp [enhancedParticleResidual]

theorem measurable_enhancedParticleResidual (η : ℝ) (i : ℕ) (t : Time) :
    Measurable (enhancedParticleResidual η i t) := by
  have hc : Continuous (fun a : OmegaPlus => (particles a).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)
  have h (s : Time) : Measurable (fun p : Path OmegaPlus => (particles (p s)).val i) :=
    hc.measurable.comp (ContinuousMap.measurable_eval s)
  have he : Continuous (fun pr : Path OmegaPlus × ℝ => pr.1 pr.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hI : Measurable (fun p : Path OmegaPlus =>
      ∫ r in Ioc (0:ℝ) (t:ℝ), enhancedParticleDrift η i (p r.toNNReal)) :=
    ((measurable_enhancedParticleDrift η i).comp he.measurable).stronglyMeasurable.integral_prod_right' |>.measurable
  have heq : enhancedParticleResidual η i t = fun p =>
      (particles (p t)).val i - (particles (p 0)).val i -
        ∫ r in Ioc (0:ℝ) (t:ℝ), enhancedParticleDrift η i (p r.toNNReal) := by
    funext p
    rw [enhancedParticleResidual, intervalIntegral.integral_of_le t.coe_nonneg]
  rw [heq]
  exact ((h t).sub (h 0)).sub hI

theorem continuous_enhancedParticleResidual_along_strict (η : ℝ) (i : ℕ) (p : Path OmegaPlus)
    (hStrict : ∀ t, IsStrict (particles (p t))) :
    Continuous (fun t => enhancedParticleResidual η i t p) := by
  have hc : Continuous (fun t => (particles (p t)).val i) :=
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)).comp p.continuous
  have hb := continuous_enhancedParticleDrift_along_strict η i p hStrict
  have hPrimitive : Continuous (fun t : Time =>
      ∫ r in (0:ℝ)..(t:ℝ), enhancedParticleDrift η i (p r.toNNReal)) :=
    (intervalIntegral.continuous_primitive (fun a b => hb.intervalIntegrable a b) 0).comp
      continuous_subtype_val
  exact (hc.sub continuous_const).sub hPrimitive

/-- Use a continuous path representative on one full-measure set for all times. -/
theorem exists_enhancedParticleResidualVersion {μ : Measure (Path OmegaPlus)} (η : ℝ) (i : ℕ)
    (hs : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    ∃ J : Path OmegaPlus → Path ℝ, Measurable J ∧
      ∀ᵐ p ∂μ, ∀ t, J p t = enhancedParticleResidual η i t p := by
  apply ISDE.Finite.exists_continuousPath_version 0 (enhancedParticleResidual η i)
    (measurable_enhancedParticleResidual η i)
  exact hs.mono fun p hp => continuous_enhancedParticleResidual_along_strict η i p hp

theorem finiteDrift_eq_enhancedParticleDrift_embedScaled {N : ℕ} (η : ℝ) (i : Fin N)
    (x : WFin N) : finiteDrift η i x = enhancedParticleDrift η i.val (embedScaled x) + 1/(2*(N:ℝ)) := by
  rw [enhancedParticleDrift_eq]
  have hm := massIsExact_embedScaled x
  unfold MassIsExact at hm
  rw [hm, sub_self, add_zero]
  change -(η/2) * x.val i + 1/(2*(N:ℝ)) + ∑ j, interaction x.val i j =
    -(η/2) * pad x i.val + (∑' j, interaction (pad x) i.val j) + 1/(2*(N:ℝ))
  rw [tsum_interaction_pad_eq_sum x i, show pad x i.val = x.val i from dite_eq_left i.isLt]
  ring

/-- Along an embedded finite path the actual scaled residual and the
enhanced residual differ by exactly the finite source drift t/(2N). -/
theorem finiteParticleResidual_eq_enhancedParticleResidual_embedPath {N : ℕ}
    (η : ℝ) (i : Fin N) (p : Path (WFin N)) (t : Time)
    (hI : IntervalIntegrable (ISDE.Finite.finiteDriftRate η i p) volume 0 (t:ℝ)) :
    ISDE.Finite.finiteParticleResidual η i t p =
      enhancedParticleResidual η i.val t (embedPath p) - (t:ℝ)/(2*(N:ℝ)) := by
  let H (r : ℝ) := enhancedParticleDrift η i.val (embedPath p r.toNNReal)
  let c := 1/(2*(N:ℝ))
  have he : ISDE.Finite.finiteDriftRate η i p = fun r => H r + c := by
    funext r
    exact finiteDrift_eq_enhancedParticleDrift_embedScaled η i (p r.toNNReal)
  have hH : IntervalIntegrable H volume 0 (t:ℝ) := by
    convert hI.sub (intervalIntegrable_const (c := c)) using 1
    funext r
    change H r = ISDE.Finite.finiteDriftRate η i p r - c
    rw [he, add_sub_cancel_right]
  unfold ISDE.Finite.finiteParticleResidual enhancedParticleResidual
  rw [he, intervalIntegral.integral_add hH intervalIntegrable_const]
  change (p t).val i - (p 0).val i - ((∫ r in (0:ℝ)..(t:ℝ), H r) + ∫ _ in (0:ℝ)..(t:ℝ), c) =
    pad (p t) i.val - pad (p 0) i.val - (∫ r in (0:ℝ)..(t:ℝ), H r) - (t:ℝ)/(2*(N:ℝ))
  have hpad (z : WFin N) : pad z i.val = z.val i := dite_eq_left i.isLt
  simp only [hpad, intervalIntegral.integral_const, sub_zero, smul_eq_mul, c, mul_one_div]
  ring

theorem enhancedParticleResidual_stopPathAtTime (η : ℝ) (i : ℕ) (t : Time) (p : Path OmegaPlus) :
    enhancedParticleResidual η i t (stopPathAtTime p t) = enhancedParticleResidual η i t p := by
  unfold enhancedParticleResidual
  simp only [stopPathAtTime_apply, min_self, zero_min]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

theorem stronglyAdapted_enhancedParticleResidual (η : ℝ) (i : ℕ) :
    StronglyAdapted pathFiltration (enhancedParticleResidual η i) := by
  intro t
  have h := ((measurable_enhancedParticleResidual η i t).comp
    (measurable_stopPathAtTime_pathFiltration (E := OmegaPlus) t)).stronglyMeasurable
  have he : enhancedParticleResidual η i t ∘ (fun p => stopPathAtTime p t) =
      enhancedParticleResidual η i t := funext (enhancedParticleResidual_stopPathAtTime η i t)
  rwa [he] at h

/-- Uniformly convergent continuous rates have uniformly convergent
Lebesgue primitives on each bounded time interval. -/
theorem uniform_integralPrimitive_of_eventually_continuousOn
    (T : Time) {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : TendstoUniformlyOn fn f atTop (Icc 0 (T:ℝ)))
    (hfn : ∀ᶠ n in atTop, ContinuousOn (fn n) (Icc 0 (T:ℝ)))
    (hf : ContinuousOn f (Icc 0 (T:ℝ))) :
    TendstoUniformlyOn (fun n (t : Time) => ∫ r in (0:ℝ)..(t:ℝ), fn n r)
      (fun t : Time => ∫ r in (0:ℝ)..(t:ℝ), f r) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / ((T:ℝ)+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ, hfn] with n hn hcn t ht
  have htT : (t:ℝ) ≤ (T:ℝ) := by exact_mod_cast ht.2
  have hsub : uIcc (0:ℝ) (t:ℝ) ⊆ Icc 0 (T:ℝ) := by
    rw [uIcc_of_le t.coe_nonneg]
    exact Icc_subset_Icc_right htT
  have hfi := (hf.mono hsub).intervalIntegrable (μ := volume)
  have hni := (hcn.mono hsub).intervalIntegrable (μ := volume)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hfi hni]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (t:ℝ)) (f := fun r => f r - fn n r) (C := δ) (fun r hr => by
      simpa only [dist_eq_norm] using (hn r (hsub (uIoc_subset_uIcc hr))).le)
  rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hi
  apply hi.trans_lt
  calc
    _ ≤ δ * (T:ℝ) := mul_le_mul_of_nonneg_left htT hδ.le
    _ < δ * ((T:ℝ)+1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- On a compact prefix the enhanced drifts converge uniformly when the
marked finite and limiting particles are positive and isolated. -/
theorem tendstoUniformlyOn_enhancedParticleDrift (η : ℝ) (i : ℕ)
    (p : Path OmegaPlus) (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p))
    {K : Set Time} (hK : IsCompact K) (hs : ∀ t ∈ K, IsStrict (particles (p t)))
    (hN : ∀ᶠ n in atTop, ∀ t ∈ K, 0 < (particles (pN n t)).val i ∧
      ∀ j ≠ i, (particles (pN n t)).val j ≠ (particles (pN n t)).val i) :
    TendstoUniformlyOn (fun n t => enhancedParticleDrift η i (pN n t))
      (fun t => enhancedParticleDrift η i (p t)) atTop K := by
  have hCoord := ((continuous_particleCoordinatePath i).tendsto p).comp hp
  have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hCoord) K hK
  have hLin := (Real.uniformContinuous_const_mul (x := -(η/2))).comp_tendstoUniformlyOn hU
  have hInt := tendstoUniformlyOn_enhancedInteraction i p pN hp hK hs hN
  exact hLin.add hInt

/-- The marked characteristic-polynomial limit gives locally uniform
convergence of the enhanced residuals on each good compact time window. -/
theorem tendstoUniformlyOn_enhancedParticleResidual (η : ℝ) (i : ℕ)
    (p : Path OmegaPlus) (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p))
    (T : Time) (hs : ∀ t ≤ T, IsStrict (particles (p t)))
    (hN : ∀ᶠ n in atTop, ∀ t ≤ T, 0 < (particles (pN n t)).val i ∧
      ∀ j ≠ i, (particles (pN n t)).val j ≠ (particles (pN n t)).val i) :
    TendstoUniformlyOn (fun n t => enhancedParticleResidual η i t (pN n))
      (fun t => enhancedParticleResidual η i t p) atTop (Icc 0 T) := by
  let K := Icc (0:Time) T
  have hK : IsCompact K := isCompact_Icc
  have hD := tendstoUniformlyOn_enhancedParticleDrift η i p pN hp hK
    (fun t ht => hs t ht.2) (hN.mono fun _ hn t ht => hn t ht.2)
  have hSub : Icc (0:ℝ) (T:ℝ) ⊆ Real.toNNReal ⁻¹' K := by
    intro r hr
    exact ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hdN : ∀ᶠ n in atTop, ContinuousOn (fun r : ℝ => enhancedParticleDrift η i (pN n r.toNNReal))
      (Icc 0 (T:ℝ)) := by
    filter_upwards [hN] with n hn
    exact (continuousOn_enhancedParticleDrift η i).comp
      ((pN n).continuous.comp continuous_real_toNNReal).continuousOn
      (fun r hr => hn r.toNNReal (hSub hr).2)
  have hDp : ContinuousOn (fun r : ℝ => enhancedParticleDrift η i (p r.toNNReal)) (Icc 0 (T:ℝ)) :=
    (continuousOn_enhancedParticleDrift η i).comp
      (p.continuous.comp continuous_real_toNNReal).continuousOn
      (fun r hr => by
        have h := hs r.toNNReal (hSub hr).2
        exact ⟨h.2 i, fun j hj he => hj (h.1.injective he)⟩)
  have hPrim := uniform_integralPrimitive_of_eventually_continuousOn T
    ((hD.comp Real.toNNReal).mono hSub) hdN hDp
  have hCoord := ((continuous_particleCoordinatePath i).tendsto p).comp hp
  have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hCoord) K hK
  have h₀ := ((continuous_eval_const (0 : Time)).tendsto
    (particleCoordinatePath i p)).comp hCoord
  exact (hU.sub (h₀.tendstoUniformlyOn_const K)).sub hPrim

end ISDE
