module

public import GLNSpde.Finite.LogDoobCanonicalDriver
public import GLNSpde.Finite.LogDoobSpectralLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The cutoff test converges to the actual canonical driver on every finite
window. The finite-horizon spectral identities therefore hold without an
assumed change-of-drift theorem. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology

namespace GLNSpde

open Draft

variable {n : ℕ}

private theorem adaptedTimePrimitive_congr_prefix
    {Ω Ω' : Type*} {K : Time → Ω → ℝ} {K' : Time → Ω' → ℝ}
    (ω : Ω) (ω' : Ω') (t : Time)
    (h : ∀ r ≤ t, K r ω = K' r ω') :
    adaptedTimePrimitive K t ω = adaptedTimePrimitive K' t ω' := by
  unfold adaptedTimePrimitive
  congr 1
  funext m
  unfold uniformTimeWeightSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [h _ (uniformItoTime_le t m j (Finset.mem_range.mp hj).le)]

set_option backward.isDefEq.respectTransparency false in
private theorem glLogPhase_eq_canonical (θ : ℝ) (x : StrictY n) (ξ : Fin n → ℝ)
    {T t : Time} (htT : t ≤ T) (k : ℕ) (ω : ConstructedLogBrownianSpace n)
    (horizon : glLogStrictCutoff θ x.val T k ω = T)
    (hstrict : ∀ r ≤ T, StrictMono (constructedIndependentLogBrownian θ x.val r ω)) :
    glLogPhase θ x.val ξ (glLogCutoffCorrection k) t ω =
      ∑ j, ξ j * canonicalLogDriver θ t (constructedIndependentLogBrownianPath θ x.val ω) j := by
  by_cases hT : T = 0
  · have ht : t = 0 := le_antisymm (hT ▸ htT) bot_le
    subst t
    simp [canonicalLogDriver, adaptedTimePrimitive_zero]
  have hp : 0 < glLogStrictCutoff θ x.val T k ω := by
    rw [horizon]
    exact pos_iff_ne_zero.mpr hT
  let X := fun r => constructedIndependentLogBrownian θ x.val r ω
  let Z : Time → StrictY n :=
    fun r => ⟨X (min r T), hstrict (min r T) (min_le_right _ _)⟩
  have hZ : Continuous Z :=
    ((constructedIndependentLogBrownian_continuous θ x.val ω).comp
      (continuous_id.min continuous_const)).subtype_mk _
  let b (j : Fin n) (r : Time) (_ : Unit) := glLogParticleDrift θ (Z r).val j
  let a := glLogPhaseDrift θ x.val ξ (glLogCutoffCorrection k)
  let μ := glLogDrift θ n
  let k₀ (j : Fin n) := adaptedTimePrimitive (b j) t ()
  have hbc (j : Fin n) : Continuous (fun r => b j r ()) :=
    (continuous_glLogParticleDrift_strict θ j).comp hZ
  have hW (j : Fin n) :
      canonicalLogDriver θ t (constructedIndependentLogBrownianPath θ x.val ω) j =
        μ * (t : ℝ) + constructedLogBrownianDriver n j t ω - k₀ j := by
    have he : adaptedTimePrimitive
        (fun r (p : LogRowPath n) => glLogParticleDrift θ (p r) j) t
          (constructedIndependentLogBrownianPath θ x.val ω) = k₀ j := by
      apply adaptedTimePrimitive_congr_prefix
      intro r hr
      change glLogParticleDrift θ (X r) j = glLogParticleDrift θ (X (min r T)) j
      rw [min_eq_left (hr.trans htT)]
    unfold canonicalLogDriver
    rw [he]
    change X t j - X 0 j - k₀ j = _
    have h0 : X 0 = x.val := constructedIndependentLogBrownian_zero θ x.val ω
    rw [h0]
    change x.val j + μ * (t : ℝ) + constructedLogBrownianDriver n j t ω - x.val j - k₀ j = _
    ring
  have he : adaptedTimePrimitive a t ω =
      -(∑ j, ξ j * (k₀ j - μ * (t : ℝ))) := by
    rw [adaptedTimePrimitive_eq_integral a ω
      (glLogPhaseDrift_continuous θ x.val ξ (continuous_glLogCutoffCorrection k) ω)]
    have hLoc (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (t : ℝ)) :
        a r.toNNReal ω = -(∑ j, ξ j * (b j r.toNNReal () - μ)) := by
      have hr₀ : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hrT := hr₀.trans htT
      have hrs : r.toNNReal ≤ glLogStrictCutoff θ x.val T k ω := horizon.symm ▸ hrT
      have hf := (glLogStrictCutoff_bounds θ x.val T k ω hp hrs).2
      unfold a glLogPhaseDrift
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      change glLogCutoffCorrection k (X r.toNNReal) j =
        glLogParticleDrift θ (X (min r.toNNReal T)) j - μ
      rw [min_eq_left hrT]
      exact glLogCutoffCorrection_eq θ k _ j hf (hstrict _ hrT).injective
    rw [setIntegral_congr_fun measurableSet_Ioc hLoc, integral_neg]
    congr 1
    let f (j : Fin n) (r : ℝ) := ξ j * (b j r.toNNReal () - μ)
    have hInt (j : Fin n) : IntegrableOn (f j) (Ioc 0 (t : ℝ)) := by
      have hv : Continuous (f j) :=
        (((hbc j).comp continuous_real_toNNReal).sub continuous_const).const_mul _
      exact hv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc
      _ = ∑ j, ∫ r in Ioc (0 : ℝ) (t : ℝ), f j r :=
        integral_finsetSum _ (fun j _ => hInt j)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        have hb : IntegrableOn (fun r : ℝ => b j r.toNNReal ()) (Ioc 0 (t : ℝ)) :=
          ((hbc j).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hμ : IntegrableOn (fun _ : ℝ => μ) (Ioc 0 (t : ℝ)) :=
          continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        unfold f k₀
        rw [integral_const_mul, integral_sub hb hμ,
          integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le t.coe_nonneg,
          sub_zero, smul_eq_mul, adaptedTimePrimitive_eq_integral (b j) () (hbc j)]
        ring
  rw [glLogPhase, he]
  simp_rw [hW, mul_sub, mul_add]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private theorem cutoffTest_eventually_canonical (θ : ℝ) (x : StrictY n) (ξ : Fin n → ℝ)
    (g : ℝ → ℝ) {T t : Time} (ht : t ≤ T) :
    ∀ᵐ ω ∂constructedLogDoobMeasure θ x T, ∀ᶠ k in atTop,
      glLogCutoffSpectralTest θ x.val ξ k g
        (min t (glLogStrictCutoff θ x.val T k ω)) ω =
      canonicalLogSpectralTest θ ξ g t (constructedIndependentLogBrownianPath θ x.val ω) := by
  filter_upwards [glLogStrictCutoff_eventually_horizon θ x T,
    constructedLogDoobMeasure_ae_strictMono θ x T] with ω he hs
  filter_upwards [he] with k hk
  rw [hk, min_eq_left ht]
  unfold glLogCutoffSpectralTest canonicalLogSpectralTest glLogProjectionVariance
  rw [glLogPhase_eq_canonical θ x ξ ht k ω hk hs]

private theorem cutoffSpectral_setIntegral_eq (θ : ℝ) (x : StrictY n) (ξ : Fin n → ℝ)
    (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ q, HasDerivAt g (dg q) q) (hdg : ∀ q, HasDerivAt dg (-g q) q)
    (hgb : ∀ q, ‖g q‖ ≤ 1) (hdgb : ∀ q, ‖dg q‖ ≤ 1)
    {s T : Time} (hsT : s ≤ T) {A : Set (ConstructedLogBrownianSpace n)}
    (hA : MeasurableSet[constructedLogBrownianFiltration n s] A) :
    (∫ ω in A, canonicalLogSpectralTest θ ξ g s (constructedIndependentLogBrownianPath θ x.val ω)
      ∂constructedLogDoobMeasure θ x T) =
    ∫ ω in A, canonicalLogSpectralTest θ ξ g T (constructedIndependentLogBrownianPath θ x.val ω)
      ∂constructedLogDoobMeasure θ x T := by
  let Q := constructedLogDoobMeasure θ x T
  let M (k : ℕ) := stoppedProcess (glLogCutoffSpectralTest θ x.val ξ k g)
    (fun ω => (glLogStrictCutoff θ x.val T k ω : WithTop Time))
  let C := Real.exp (glLogProjectionVariance ξ * (T : ℝ) / 2)
  have hM (k : ℕ) : Martingale (M k) (constructedLogBrownianFiltration n) Q :=
    glLogCutoffSpectral_stopped_martingale θ x ξ T k g dg hgc hg hdg hgb hdgb
  have hval (k : ℕ) (t : Time) (ω : ConstructedLogBrownianSpace n) :
      M k t ω = glLogCutoffSpectralTest θ x.val ξ k g (min t (glLogStrictCutoff θ x.val T k ω)) ω := by
    simp only [M, stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe]
  have hbound (k : ℕ) (t : Time) (ω : ConstructedLogBrownianSpace n) : ‖M k t ω‖ ≤ C := by
    rw [hval, glLogCutoffSpectralTest, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (hgb _) (Real.exp_nonneg _)).trans
    rw [mul_one, Real.exp_le_exp]
    have hV : 0 ≤ glLogProjectionVariance ξ := by unfold glLogProjectionVariance; positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (min_le_right t _).trans (glLogStrictCutoff_le θ x.val T k ω)) hV)
      (by norm_num)
  have limit (t : Time) (ht : t ≤ T) :
      Tendsto (fun k => ∫ ω in A, M k t ω ∂Q) atTop
        (𝓝 (∫ ω in A, canonicalLogSpectralTest θ ξ g t
          (constructedIndependentLogBrownianPath θ x.val ω) ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun k => (hM k |>.integrable t).integrableOn.aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => ae_of_all _ fun ω => hbound k t ω
    · apply ae_restrict_of_ae
      filter_upwards [cutoffTest_eventually_canonical θ x ξ g ht] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with k hk
      exact (hval k t ω).trans hk |>.symm
  have heq : (fun k => ∫ ω in A, M k s ω ∂Q) = fun k => ∫ ω in A, M k T ω ∂Q :=
    funext fun k => (hM k).setIntegral_eq hsT hA
  have hs := limit s hsT
  rw [heq] at hs
  exact tendsto_nhds_unique hs (limit T le_rfl)

/-- The actual global path law has the required finite-horizon cosine and
sine conditions for its canonical log drift residual. -/
theorem canonicalLogSpectralFiniteIdentity_proved (θ : ℝ) (x : StrictY n) :
    canonicalLogSpectralFiniteIdentity θ x := by
  intro ξ g hg s T hsT A hA
  rcases hg with rfl | rfl
  · exact cutoffSpectral_setIntegral_eq θ x ξ Real.cos (fun z => -Real.sin z)
      Real.contDiff_cos Real.hasDerivAt_cos
      (fun z => (Real.hasDerivAt_sin z).neg)
      (fun z => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
      (fun z => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one z) hsT hA
  · exact cutoffSpectral_setIntegral_eq θ x ξ Real.sin Real.cos
      Real.contDiff_sin Real.hasDerivAt_sin Real.hasDerivAt_cos
      (fun z => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one z)
      (fun z => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z) hsT hA

end GLNSpde
