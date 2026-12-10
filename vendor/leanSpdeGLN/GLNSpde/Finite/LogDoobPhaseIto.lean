module

public import GLNSpde.Finite.LogBrownianIto
import MatrixBougerol.MultiplicativeAdjointDynamics
import MatrixBougerol.ScalarFiniteDriverBoundedIto
import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! Itô on real trigonometric tests of the corrected Brownian projections,
prior to the Doob change of law. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ScalarFiniteDriverBoundedIto
open MatrixBougerol.MultiplicativeAdjointDynamics
open scoped NNReal ENNReal BigOperators

namespace GLNSpde

open Draft

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
private theorem driverIto_const_of_one (j : Fin n) (c : ℝ) (t : Time) :
    driverIto (logBrownianFamily n) j (fun _ _ => c) (fun _ => stronglyMeasurable_const)
        (ae_of_all _ fun _ => continuous_const) t =ᵐ[constructedLogBrownianMeasure n]
      fun ω => c * (constructedLogBrownianDriver n j t ω) := by
  let F := constructedLogBrownianFiltration n
  let hB := logBrownianFamily n
  have hm := continuousLocalIto_const_mul (hB.2.2.1 j) F
    (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
    c (fun _ _ => 1) (fun _ => stronglyMeasurable_const) (ae_of_all _ fun _ => continuous_const)
  have hOne := continuousLocalIto_one (hB.2.2.1 j) F
    (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j) t
  filter_upwards [hm, hOne] with ω hmω hω
  have he : (fun (_ : Time) (_ : ConstructedLogBrownianSpace n) => c * (1 : ℝ)) = fun _ _ => c :=
    funext fun _ => funext fun _ => mul_one c
  have hconst := MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
    (isBrownianFamily_increment_indep hB j) _ _
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const)
    (ae_of_all _ fun _ => continuous_const) (ae_of_all _ fun _ => continuous_const) he
  have h := (congrFun (congrFun hconst t) ω).symm.trans (hmω t)
  rw [← hω] at h
  change _ = c * (constructedLogBrownianDriver n j t ω - constructedLogBrownianDriver n j 0 ω) at h
  rw [constructedLogBrownianDriver_zero, sub_zero] at h
  exact h

def glLogProjectionVariance (ξ : Fin n → ℝ) : ℝ := ∑ i, ξ i ^ 2

/-- Drift of the projected raw Brownian driver after subtracting the
chosen continuous correction. -/
def glLogPhaseDrift (θ : ℝ) (x ξ : Fin n → ℝ) (corr : (Fin n → ℝ) → Fin n → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  - ∑ i, ξ i * corr (constructedIndependentLogBrownian θ x t ω) i

def glLogPhase (θ : ℝ) (x ξ : Fin n → ℝ) (corr : (Fin n → ℝ) → Fin n → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  (∑ i, ξ i * constructedLogBrownianDriver n i t ω) +
    adaptedTimePrimitive (glLogPhaseDrift θ x ξ corr) t ω

theorem glLogPhaseDrift_continuous (θ : ℝ) (x ξ : Fin n → ℝ)
    {corr : (Fin n → ℝ) → Fin n → ℝ} (hc : Continuous corr)
    (ω : ConstructedLogBrownianSpace n) :
    Continuous (fun t => glLogPhaseDrift θ x ξ corr t ω) :=
  (continuous_finsetSum _ fun i _ => (((continuous_apply i).comp hc).comp
    (constructedIndependentLogBrownian_continuous θ x ω)).const_mul _).neg

theorem glLogPhaseDrift_adapted (θ : ℝ) (x ξ : Fin n → ℝ)
    {corr : (Fin n → ℝ) → Fin n → ℝ} (hc : Continuous corr) :
    StronglyAdapted (constructedLogBrownianFiltration n) (glLogPhaseDrift θ x ξ corr) :=
  fun t => (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (((continuous_apply i).comp hc).comp_stronglyMeasurable
      (constructedIndependentLogBrownian_adapted θ x t)).const_mul _).neg

theorem glLogPhase_continuous (θ : ℝ) (x ξ : Fin n → ℝ)
    {corr : (Fin n → ℝ) → Fin n → ℝ} (hc : Continuous corr)
    (ω : ConstructedLogBrownianSpace n) :
    Continuous (fun t => glLogPhase θ x ξ corr t ω) := by
  apply (continuous_finsetSum _ fun i _ =>
    (constructedLogBrownianDriver_continuous n i ω).const_mul _).add
  have he := funext (adaptedTimePrimitive_eq_integral (glLogPhaseDrift θ x ξ corr) ω
    (glLogPhaseDrift_continuous θ x ξ hc ω))
  rw [he]
  exact timeIntegralPrimitive_continuous _ fun s t =>
    ((glLogPhaseDrift_continuous θ x ξ hc ω).comp continuous_real_toNNReal).intervalIntegrable s t

theorem glLogPhase_adapted (θ : ℝ) (x ξ : Fin n → ℝ)
    {corr : (Fin n → ℝ) → Fin n → ℝ} (hc : Continuous corr) :
    StronglyAdapted (constructedLogBrownianFiltration n) (glLogPhase θ x ξ corr) :=
  fun t => (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (constructedLogBrownianDriver_adapted n i t).const_mul _).add
    (adaptedTimePrimitive_stronglyAdapted _ _ (glLogPhaseDrift_adapted θ x ξ hc) t)

@[simp] theorem glLogPhase_zero (θ : ℝ) (x ξ : Fin n → ℝ)
    (corr : (Fin n → ℝ) → Fin n → ℝ) (ω : ConstructedLogBrownianSpace n) :
    glLogPhase θ x ξ corr 0 ω = 0 := by
  simp [glLogPhase, adaptedTimePrimitive_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The checked real scalar Itô formula for sine or cosine of an actual
corrected Brownian projection. -/
theorem glLogPhase_trig_ito (θ : ℝ) (x ξ : Fin n → ℝ)
    {corr : (Fin n → ℝ) → Fin n → ℝ} (hc : Continuous corr)
    (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ q, HasDerivAt g (dg q) q) (hdg : ∀ q, HasDerivAt dg (-g q) q)
    (hgb : ∀ q, ‖g q‖ ≤ 1) (hdgb : ∀ q, ‖dg q‖ ≤ 1) :
    let U := glLogPhase θ x ξ corr
    let a := glLogPhaseDrift θ x ξ corr
    let P := constructedLogBrownianMeasure n
    let F := constructedLogBrownianFiltration n
    ∃ hKa : ∀ i, StronglyAdapted F (fun t ω => dg (U t ω) * ξ i),
    ∃ hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => dg (U t ω) * ξ i),
    ∀ᵐ ω ∂P, ∀ t,
      g (U t ω) - g (U 0 ω) =
        (∑ i, driverIto (logBrownianFamily n) i
          (fun t ω => dg (U t ω) * ξ i) (hKa i) (hKc i) t ω) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ),
          dg (U r.toNNReal ω) * a r.toNNReal ω -
            (glLogProjectionVariance ξ / 2) * g (U r.toNNReal ω) := by
  dsimp only
  let U := glLogPhase θ x ξ corr
  let a := glLogPhaseDrift θ x ξ corr
  let P := constructedLogBrownianMeasure n
  let F := constructedLogBrownianFiltration n
  let B := LogBrownianDrivers n
  let hB := logBrownianFamily n
  let K (i : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ := fun _ _ => ξ i
  let hKa (i : Fin n) : StronglyAdapted F (K i) := fun _ => stronglyMeasurable_const
  let hKc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => K i t ω) :=
    ae_of_all _ fun _ => continuous_const
  have hUa := glLogPhase_adapted θ x ξ hc
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := ae_of_all _
    (glLogPhase_continuous θ x ξ hc)
  have ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t :=
    ae_of_all _ fun ω s t =>
      ((glLogPhaseDrift_continuous θ x ξ hc ω).comp continuous_real_toNNReal).intervalIntegrable s t
  have hUI (t : Time) : (fun ω => U t ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω =>
      ∑ i, driverIto hB i (K i) (hKa i) (hKc i) t ω := by
    filter_upwards [ae_all_iff.mpr fun i => driverIto_const_of_one i (ξ i) t] with ω hω
    rw [Finset.sum_congr rfl (fun i _ => hω i)]
    change (∑ i, ξ i * constructedLogBrownianDriver n i t ω) +
      adaptedTimePrimitive a t ω - glLogPhase θ x ξ corr 0 ω -
       (∫ r in Ioc (0 : ℝ) (t : ℝ), a r.toNNReal ω) = _
    rw [glLogPhase_zero, adaptedTimePrimitive_eq_integral a ω
      (glLogPhaseDrift_continuous θ x ξ hc ω), sub_zero, add_sub_cancel_right]
  obtain ⟨hLa, hLc, hIto⟩ := bounded_finite_driver_scalar_ito_C2
    (fun j t ω => B j ω t) hB.2.2.1 F
    (isBrownianFamily_stronglyAdapted hB) (isBrownianFamily_increment_indep hB)
    (fun i j hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t)
    (fun i j _ s t hst => isBrownianFamily_joint_increment_indep hB i j s t hst)
    U a ha hUa hUc K hKa hKc (fun i => ‖ξ i‖₊)
    (fun _ => ae_of_all _ fun _ _ => le_rfl)
    hUI g dg (fun q => -g q) hgc hg hdg 1 1
    (by simpa using hdgb) (by simpa using hgb)
  refine ⟨hLa, hLc, ?_⟩
  filter_upwards [hIto] with ω hω
  intro t
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      IntegrableOn f (Ioc 0 (t : ℝ)) := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdgc : Continuous dg := continuous_iff_continuousAt.mpr fun q => (hdg q).continuousAt
  have hU : Continuous (fun r : ℝ => U r.toNNReal ω) :=
    (glLogPhase_continuous θ x ξ hc ω).comp continuous_real_toNNReal
  have hA : Continuous (fun r : ℝ => a r.toNNReal ω) :=
    (glLogPhaseDrift_continuous θ x ξ hc ω).comp continuous_real_toNNReal
  have hs : (∫ r in Ioc (0 : ℝ) (t : ℝ),
      dg (U r.toNNReal ω) * a r.toNNReal ω - (glLogProjectionVariance ξ / 2) * g (U r.toNNReal ω)) =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), dg (U r.toNNReal ω) * a r.toNNReal ω) -
        (glLogProjectionVariance ξ / 2) * ∫ r in Ioc (0 : ℝ) (t : ℝ), g (U r.toNNReal ω) := by
    let L (r : ℝ) := dg (U r.toNNReal ω) * a r.toNNReal ω
    let G (r : ℝ) := (glLogProjectionVariance ξ / 2) * g (U r.toNNReal ω)
    have hiL : IntegrableOn L (Ioc 0 (t : ℝ)) := hi _ ((hdgc.comp hU).mul hA)
    have hiG : IntegrableOn G (Ioc 0 (t : ℝ)) := hi _ ((hgc.continuous.comp hU).const_mul _)
    change (∫ r in Ioc (0 : ℝ) (t : ℝ), L r - G r) = _
    rw [integral_sub hiL hiG]
    unfold G
    rw [integral_const_mul]
  rw [hs]
  have hp : (∫ r in Ioc (0 : ℝ) (t : ℝ),
      (-g (U r.toNNReal ω)) * ∑ j, K j r.toNNReal ω * K j r.toNNReal ω) =
      -(glLogProjectionVariance ξ * ∫ r in Ioc (0 : ℝ) (t : ℝ), g (U r.toNNReal ω)) := by
    simp only [K, ← pow_two, glLogProjectionVariance, neg_mul, integral_neg,
      integral_mul_const, mul_comm]
  have ht := hω t
  rw [hp] at ht
  dsimp [K, driverIto] at ht ⊢
  linarith only [ht]

end GLNSpde
