module

public import HuaPickrell.SDE
public import HuaPickrell.AdditiveEuler
public import LaguerreEvolution.Internal.BoundedBrownianItoFormula
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Tactic




@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace HuaPickrell
namespace ScalarGaugeEulerLimit

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def referencePath (B : Time → Ω → ℝ) (x : ℝ) (t : Time) (ω : Ω) : ℝ :=
  x + Real.sqrt 2 * B t ω

/-- The literal Gaussian Euler log-likelihood, with `m+1` left-endpoint steps. -/
noncomputable def logLikelihood (β : ℝ → ℝ) (B : Time → Ω → ℝ)
    (x : ℝ) (T : Time) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (m + 1),
    ((β (referencePath B x (uniformItoTime T m i) ω) / 2) *
      (referencePath B x (uniformItoTime T m (i + 1)) ω -
        referencePath B x (uniformItoTime T m i) ω) -
      ((T : ℝ) / (m + 1)) * β (referencePath B x (uniformItoTime T m i) ω) ^ 2 / 4)

noncomputable def gaugeLog (β F : ℝ → ℝ) (B : Time → Ω → ℝ)
    (x : ℝ) (T : Time) (ω : Ω) : ℝ :=
  F (referencePath B x T ω) - F x -
    ∫ r in Ioc (0 : ℝ) (T : ℝ),
      (β (referencePath B x r.toNNReal ω) ^ 2 / 4 + deriv β (referencePath B x r.toNNReal ω) / 2)

/-- This is exactly the fixed-step grid used by `AdditiveEuler.iterate`, before
that module's separate rational-horizon rounding. -/
theorem uniformItoTime_eq_euler_grid (T : Time) (m i : ℕ) :
    uniformItoTime T m i = (i : Time) * (T / (m + 1)) := by
  unfold uniformItoTime
  ring

private theorem scaled_iteratedDeriv (F : ℝ → ℝ) (hf : ContDiff ℝ 2 F) (x : ℝ) :
    iteratedDeriv 2 (fun z => F (x + Real.sqrt 2 * z)) =
      fun z => 2 * iteratedDeriv 2 F (x + Real.sqrt 2 * z) := by
  have hshift : ContDiff ℝ 2 (fun z => F (x + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_comp_const_mul hshift, iteratedDeriv_comp_const_add,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem scaled_deriv (F : ℝ → ℝ) (hf : ContDiff ℝ 2 F) (x z : ℝ) :
    deriv (fun u => F (x + Real.sqrt 2 * u)) z =
      Real.sqrt 2 * deriv F (x + Real.sqrt 2 * z) := by
  have hd := ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp z
    ((hasDerivAt_const z x).add ((hasDerivAt_id z).const_mul (Real.sqrt 2)))
  simpa only [Function.comp_def, Pi.add_apply, id_eq, zero_add, mul_one, one_mul, mul_comm] using hd.deriv

private theorem continuous_comp_inMeasure {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ m, AEStronglyMeasurable (f m) μ) (h : TendstoInMeasure μ f atTop g)
    (C : ℝ → ℝ) (hC : Continuous C) :
    TendstoInMeasure μ (fun m ω => C (f m ω)) atTop (fun ω => C (g ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun m => hC.comp_aestronglyMeasurable (hf m))).mpr
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms, hms, hae.mono fun ω hω => hC.continuousAt.tendsto.comp hω⟩

private theorem subtract_ae_limit_inMeasure {S W : ℕ → Ω → ℝ} {I D : Ω → ℝ}
    (hm : ∀ m, AEStronglyMeasurable (fun ω => S m ω - W m ω) μ)
    (hS : TendstoInMeasure μ S atTop I)
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun m => W m ω) atTop (𝓝 (D ω))) :
    TendstoInMeasure μ (fun m ω => S m ω - W m ω) atTop (fun ω => I ω - D ω) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (hS.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hae, hW] with ω hSω hWω
  exact hSω.sub (hWω.comp (hns.comp hms).tendsto_atTop)

/-- Derivatives of a C² half primitive give both continuity statements needed
by the actual Brownian Itô and deterministic time-sum limits. -/
theorem halfPrimitive_regular (β F : ℝ → ℝ) (hf : ContDiff ℝ 2 F)
    (hF : ∀ z, deriv F z = β z / 2) :
    Continuous β ∧ Continuous (deriv β) ∧ ∀ z, iteratedDeriv 2 F z = deriv β z / 2 := by
  have hder : deriv F = fun z => β z / 2 := funext hF
  have hsecond (z : ℝ) : iteratedDeriv 2 F z = deriv β z / 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hder, deriv_div_const]
  have heq : β = fun z => 2 * deriv F z := by
    funext z
    linarith only [hF z]
  have heq' : deriv β = fun z => 2 * iteratedDeriv 2 F z := by
    funext z
    linarith only [hsecond z]
  refine ⟨?_, ?_, hsecond⟩
  · rw [heq]
    apply continuous_const.mul
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  · rw [heq']
    exact continuous_const.mul (hf.continuous_iteratedDeriv' 2)

omit [IsProbabilityMeasure μ] in
theorem logLikelihood_aestronglyMeasurable (β : ℝ → ℝ) (hβ : Continuous β)
    (B : Time → Ω → ℝ) (hm : ∀ t, AEStronglyMeasurable (B t) μ)
    (x : ℝ) (T : Time) (m : ℕ) : AEStronglyMeasurable (logLikelihood β B x T m) μ := by
  have hY (t) : AEStronglyMeasurable (referencePath B x t) μ :=
    aestronglyMeasurable_const.add ((hm t).const_mul _)
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  simp only [div_eq_mul_inv]
  exact (((hβ.comp_aestronglyMeasurable (hY _)).mul_const (2 : ℝ)⁻¹).mul
    ((hY _).sub (hY _))).sub
    ((((hβ.comp_aestronglyMeasurable (hY _)).pow 2).const_mul _).mul_const (4 : ℝ)⁻¹)

/-- Genuine uniform-mesh Gaussian Euler log-likelihood convergence. The exact
Itô sum and time sum theorems are imported, with no variation assumption. -/
theorem logLikelihood_tendstoInMeasure {B : Time → Ω → ℝ}
    (hB : IsBrownianReal B μ) (ℱ : Filtration Time ‹MeasurableSpace Ω›)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) μ)
    (β F : ℝ → ℝ) (hf : ContDiff ℝ 2 F) (hF : ∀ z, deriv F z = β z / 2)
    (C₁ C₂ : ℝ≥0) (h₁ : ∀ z, ‖β z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖deriv β z‖ ≤ (C₂ : ℝ)) (x : ℝ) (T : Time) :
    TendstoInMeasure μ (logLikelihood β B x T) atTop (gaugeLog β F B x T) := by
  obtain ⟨hβc, hβ'c, hFsecond⟩ := halfPrimitive_regular β F hf hF
  let g : ℝ → ℝ := fun z => F (x + Real.sqrt 2 * z)
  have hgc : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hgd (z : ℝ) : deriv g z = (Real.sqrt 2 / 2) * β (x + Real.sqrt 2 * z) := by
    rw [scaled_deriv F hf x z, hF]
    ring
  have hgd₂ (z : ℝ) : iteratedDeriv 2 g z = deriv β (x + Real.sqrt 2 * z) := by
    rw [scaled_iteratedDeriv F hf x]
    change 2 * iteratedDeriv 2 F (x + Real.sqrt 2 * z) = _
    rw [hFsecond]
    ring
  let C : ℝ≥0 := ⟨Real.sqrt 2 / 2, by positivity⟩ * C₁
  have hg₁ (z) : ‖deriv g z‖ ≤ (C : ℝ) := by
    rw [hgd, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 / 2)]
    exact mul_le_mul_of_nonneg_left (h₁ _) (by positivity)
  have hg₂ (z) : ‖iteratedDeriv 2 g z‖ ≤ (C₂ : ℝ) := by rw [hgd₂]; exact h₂ _
  let K : Time → Ω → ℝ := fun t ω => deriv g (B t ω)
  have hdc : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hgc.continuous_iteratedDeriv 1 (by norm_num)
  have hKa : StronglyAdapted ℱ K := fun t => hdc.comp_stronglyMeasurable (hBa t)
  have hKc : ∀ᵐ ω ∂μ, Continuous (fun t => K t ω) := hB.cont.mono fun _ h => hdc.comp h
  have hKb : ∀ᵐ ω ∂μ, ∀ t, ‖K t ω‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun ω t => hg₁ (B t ω)
  let H := continuousAdaptedInput ℱ K hKa hKc C T hKb
  let I := itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
  let S := fun m => simpleItoSum B (uniformItoTime T m)
    (fun i => K (uniformItoTime T m i)) (m + 1)
  let R : Time → Ω → ℝ := fun t ω => β (referencePath B x t ω) ^ 2 / 4
  let W := fun m => uniformTimeWeightSum R T m
  let D := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), R r.toNNReal ω
  have hS : TendstoInMeasure μ S atTop (fun ω => I ω) := by
    apply TendstoInMeasure.congr
      (fun m => uniformItoSumLp_coeFn hB.toIsPreBrownianReal ℱ hind K hKa
        (boundedAdapted_memLp_two ℱ K hKa C hKb) T m) ae_eq_rfl
    exact tendstoInMeasure_of_tendsto_Lp
      (continuousAdapted_uniformItoSum_tendsto hB.toIsPreBrownianReal ℱ hBa hind K hKa hKc C T hKb)
  have hRc : ∀ᵐ ω ∂μ, Continuous (fun t => R t ω) :=
    hB.cont.mono fun _ hc => ((hβc.comp (continuous_const.add (continuous_const.mul hc))).pow 2).div_const _
  have hW : ∀ᵐ ω ∂μ, Tendsto (fun m => W m ω) atTop (𝓝 (D ω)) :=
    uniformTimeWeightSum_tendsto_ae R T hRc
  have heq (m : ℕ) : logLikelihood β B x T m = fun ω => S m ω - W m ω := by
    funext ω
    dsimp only [logLikelihood, S, W, simpleItoSum, uniformTimeWeightSum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [uniformItoTime_next]
    dsimp only [K, R, referencePath]
    rw [hgd]
    ring
  have hm (m) : AEStronglyMeasurable (logLikelihood β B x T m) μ :=
    logLikelihood_aestronglyMeasurable β hβc B
      (fun t => ((hBa t).mono (ℱ.le t)).aestronglyMeasurable) x T m
  have hlimit : TendstoInMeasure μ (logLikelihood β B x T) atTop (fun ω => I ω - D ω) := by
    have hh := subtract_ae_limit_inMeasure (fun m => by rw [← heq m]; exact hm m) hS hW
    exact TendstoInMeasure.congr (fun m => Eventually.of_forall fun ω => (congrFun (heq m) ω).symm)
      ae_eq_rfl hh
  obtain ⟨G, hG, hIto⟩ := brownian_ito_C2_bounded_fixedTime hB ℱ hBa hind g hgc C C₂ hg₁ hg₂ T
  have hGH : G = H := Subtype.ext (Lp.ext (hG.trans
    (continuousAdaptedInput_coeFn ℱ K hKa hKc C T hKb).symm))
  rw [hGH] at hIto
  apply TendstoInMeasure.congr (fun _ => ae_eq_rfl) _ hlimit
  filter_upwards [hIto, hB.eval_zero_ae_eq_zero, hB.cont] with ω hi h0 hc
  have hRint : IntegrableOn (fun r : ℝ => R r.toNNReal ω) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((((hβc.comp (continuous_const.add (continuous_const.mul
        (hc.comp continuous_real_toNNReal)))).pow 2).div_const 4).intervalIntegrable (μ := volume) 0 T)
  have hQint : IntegrableOn (fun r : ℝ => deriv β (referencePath B x r.toNNReal ω) / 2)
      (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hβ'c.comp (continuous_const.add (continuous_const.mul
        (hc.comp continuous_real_toNNReal)))).div_const 2 |>.intervalIntegrable (μ := volume) 0 T)
  change g (B T ω) - g (B 0 ω) = I ω + _ at hi
  simp only [hgd₂] at hi
  simp only [g, h0, mul_zero, add_zero] at hi
  symm
  unfold gaugeLog
  have hQ : (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv β (referencePath B x r.toNNReal ω) / 2) =
      (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), deriv β (referencePath B x r.toNNReal ω) := by
    rw [integral_div]
    ring
  rw [integral_add hRint hQint, hQ]
  dsimp only [D, R, referencePath] at *
  linarith only [hi]

/-- Continuity of the exponential gives the genuine likelihood-weight limit. -/
theorem likelihood_tendstoInMeasure {B : Time → Ω → ℝ}
    (hB : IsBrownianReal B μ) (ℱ : Filtration Time ‹MeasurableSpace Ω›)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) μ)
    (β F : ℝ → ℝ) (hf : ContDiff ℝ 2 F) (hF : ∀ z, deriv F z = β z / 2)
    (C₁ C₂ : ℝ≥0) (h₁ : ∀ z, ‖β z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖deriv β z‖ ≤ (C₂ : ℝ)) (x : ℝ) (T : Time) :
    TendstoInMeasure μ (fun m ω => Real.exp (logLikelihood β B x T m ω)) atTop
      (fun ω => Real.exp (gaugeLog β F B x T ω)) :=
  continuous_comp_inMeasure
    (fun m => logLikelihood_aestronglyMeasurable β (halfPrimitive_regular β F hf hF).1 B
      (fun t => ((hBa t).mono (ℱ.le t)).aestronglyMeasurable) x T m)
    (logLikelihood_tendstoInMeasure hB ℱ hBa hind β F hf hF C₁ C₂ h₁ h₂ x T)
    Real.exp Real.continuous_exp

omit [IsProbabilityMeasure μ] in
/-- Restricted Hölder produces uniform L¹ integrability from a uniform L² cap. -/
theorem unifIntegrable_of_l2_bound (f : ℕ → Ω → ℝ)
    (hm : ∀ m, AEStronglyMeasurable (f m) μ) (C : ℝ≥0)
    (hC : ∀ m, eLpNorm (f m) 2 μ ≤ (C : ℝ≥0∞)) : UnifIntegrable f 1 μ := by
  unfold UnifIntegrable
  have hlim : Tendsto (fun r : ℝ≥0∞ => (C : ℝ≥0∞) * r ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h := (ENNReal.continuous_const_mul (by simp : (C : ℝ≥0∞) ≠ ∞)).comp
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)))
    simpa [Function.comp_def] using h.continuousAt.tendsto (x := 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun r => ?_)
  apply iSup_le
  intro m
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (f := f m) (μ := μ.restrict s) (p := 1) (q := 2) (by norm_num) (hm m).restrict
  norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Measure.restrict_apply_univ] at hh
  exact hh.trans (mul_le_mul' ((eLpNorm_mono_measure (f m)
    (show μ.restrict s ≤ μ from Measure.restrict_le_self)).trans (hC m))
    (ENNReal.rpow_le_rpow hs (by norm_num : (0 : ℝ) ≤ 1 / 2)))

/-- A limit in probability of a uniformly L²-bounded sequence is L², and the
sequence converges to it in L¹. -/
theorem l1_limit_of_l2_bound (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hm : ∀ m, AEStronglyMeasurable (f m) μ) (C : ℝ≥0)
    (hC : ∀ m, eLpNorm (f m) 2 μ ≤ (C : ℝ≥0∞))
    (hconv : TendstoInMeasure μ f atTop g) :
    MemLp g 2 μ ∧ Tendsto (fun m => eLpNorm (f m - g) 1 μ) atTop (𝓝 0) := by
  obtain ⟨ns, _, hae⟩ := hconv.exists_seq_tendsto_ae
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => hm (ns m)) hae
  have hgn : eLpNorm g 2 μ ≤ (C : ℝ≥0∞) :=
    eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hC) hconv hm
  have hg : MemLp g 2 μ := hgn.trans_lt (by simp)
  exact ⟨hg, tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by simp) hm
    (hg.mono_exponent (by norm_num)) (unifIntegrable_of_l2_bound f hm C hC) hconv⟩

omit [IsProbabilityMeasure μ] in
/-- Adapter for the exact nonnegative square-integral bound furnished by the
finite Euler likelihood law. The resulting L² cap is uniform in the mesh. -/
theorem l2_bound_of_lintegral_sq (f : ℕ → Ω → ℝ)
    (hm : ∀ m, AEStronglyMeasurable (f m) μ) (C : ℝ)
    (hC : ∀ m, (∫⁻ ω, ENNReal.ofReal (f m ω ^ 2) ∂μ) ≤ ENNReal.ofReal C) :
    ∃ K : ℝ≥0, ∀ m, MemLp (f m) 2 μ ∧ eLpNorm (f m) 2 μ ≤ (K : ℝ≥0∞) := by
  let A : ℝ≥0∞ := ENNReal.ofReal C ^ (1 / 2 : ℝ)
  have hA : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  let K : ℝ≥0 := A.toNNReal
  have he (m) : eLpNorm (f m) 2 μ =
      (∫⁻ ω, ENNReal.ofReal (f m ω ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hm m)]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    congr 1
    apply lintegral_congr
    intro ω
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have hb (m) : eLpNorm (f m) 2 μ ≤ (K : ℝ≥0∞) := by
    rw [show (K : ℝ≥0∞) = A from ENNReal.coe_toNNReal hA, he]
    exact ENNReal.rpow_le_rpow (hC m) (by norm_num)
  exact ⟨K, fun m => ⟨(hb m).trans_lt (by simp), hb m⟩⟩

/-- Uniform L² control and convergence in probability imply convergence of
signed expectations against every fixed bounded measurable multiplier. -/
theorem integral_bounded_mul_tendsto_of_l2_bound (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hm : ∀ m, AEStronglyMeasurable (f m) μ) (C : ℝ≥0)
    (hC : ∀ m, eLpNorm (f m) 2 μ ≤ (C : ℝ≥0∞))
    (hconv : TendstoInMeasure μ f atTop g)
    (ψ : Ω → ℝ) (hψ : AEStronglyMeasurable ψ μ) (M : ℝ≥0)
    (hψb : ∀ᵐ ω ∂μ, ‖ψ ω‖ ≤ (M : ℝ)) :
    Integrable (fun ω => ψ ω * g ω) μ ∧
      Tendsto (fun m => ∫ ω, ψ ω * f m ω ∂μ) atTop (𝓝 (∫ ω, ψ ω * g ω ∂μ)) := by
  obtain ⟨hg, hL1⟩ := l1_limit_of_l2_bound f g hm C hC hconv
  have hf (m) : MemLp (f m) 2 μ := (hC m).trans_lt (by simp)
  have hi (u : Ω → ℝ) (hu : Integrable u μ) : Integrable (fun ω => ψ ω * u ω) μ := by
    apply (hu.norm.const_mul (M : ℝ)).mono' (hψ.mul hu.aestronglyMeasurable)
    filter_upwards [hψb] with ω hb
    change ‖ψ ω * u ω‖ ≤ (M : ℝ) * ‖u ω‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hgi := hi g (hg.integrable (by norm_num))
  have hfi (m) := hi (f m) ((hf m).integrable (by norm_num))
  have hbound (m) : eLpNorm ((fun ω => ψ ω * f m ω) - (fun ω => ψ ω * g ω)) 1 μ ≤
      (M : ℝ≥0∞) * eLpNorm (f m - g) 1 μ := by
    calc
      _ ≤ eLpNorm ((M : ℝ) • (f m - g)) 1 μ := by
        apply eLpNorm_mono_ae ((hψ.mul (hm m)).sub (hψ.mul hg.aestronglyMeasurable))
        filter_upwards [hψb] with ω hb
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul,
          Real.norm_of_nonneg M.coe_nonneg]
        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = _ := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal M.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hlim : Tendsto (fun m => (M : ℝ≥0∞) * eLpNorm (f m - g) 1 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) hL1
      (Or.inr (by simp : (M : ℝ≥0∞) ≠ ∞))
  refine ⟨hgi, tendsto_integral_of_L1' _ (Eventually.of_forall hfi) ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hbound

/-- The signed bounded-payoff expectation limit, with the uniform Euler-weight
L² estimate kept as a separate explicit finite-mesh input. -/
theorem likelihood_integral_bounded_payoff_tendsto {B : Time → Ω → ℝ}
    (hB : IsBrownianReal B μ) (ℱ : Filtration Time ‹MeasurableSpace Ω›)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) μ)
    (β F : ℝ → ℝ) (hf : ContDiff ℝ 2 F) (hF : ∀ z, deriv F z = β z / 2)
    (C₁ C₂ : ℝ≥0) (h₁ : ∀ z, ‖β z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ z, ‖deriv β z‖ ≤ (C₂ : ℝ)) (x : ℝ) (T : Time)
    (C : ℝ) (hL2 : ∀ m,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (logLikelihood β B x T m ω) ^ 2) ∂μ) ≤ ENNReal.ofReal C)
    (ψ : Ω → ℝ) (hψ : AEStronglyMeasurable ψ μ) (M : ℝ≥0)
    (hψb : ∀ᵐ ω ∂μ, ‖ψ ω‖ ≤ (M : ℝ)) :
    Integrable (fun ω => ψ ω * Real.exp (gaugeLog β F B x T ω)) μ ∧
      Tendsto (fun m => ∫ ω, ψ ω * Real.exp (logLikelihood β B x T m ω) ∂μ) atTop
        (𝓝 (∫ ω, ψ ω * Real.exp (gaugeLog β F B x T ω) ∂μ)) := by
  have hm (m) : AEStronglyMeasurable (fun ω => Real.exp (logLikelihood β B x T m ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (logLikelihood_aestronglyMeasurable β (halfPrimitive_regular β F hf hF).1 B
        (fun t => ((hBa t).mono (ℱ.le t)).aestronglyMeasurable) x T m)
  obtain ⟨K, hK⟩ := l2_bound_of_lintegral_sq _ hm C hL2
  exact integral_bounded_mul_tendsto_of_l2_bound _ _ hm K (fun m => (hK m).2)
    (likelihood_tendstoInMeasure hB ℱ hBa hind β F hf hF C₁ C₂ h₁ h₂ x T) ψ hψ M hψb

end ScalarGaugeEulerLimit
end HuaPickrell
