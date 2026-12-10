module

public import GLNSpde.Finite.LogDoobSpectralIto
public import GLNSpde.Stochastic.BoundedStoppingDensity
import MatrixBougerol.MatrixProcessItoProduct

/-! The spectral Itô step for any smooth log-generator eigenfunction.
This generalizes the weight in the pinned GL spectral identity using the same
Gaussian reference paths, phase, product formula and canonical drivers. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal MatrixBougerol.DeterministicExponentialIto
open MatrixBougerol.LocalFiniteDriverItoSums
open GLNSpde GLNSpde.Draft
open scoped NNReal ENNReal BigOperators

namespace LaguerrePolyaEvolutions

variable {n : ℕ}

def glLogSpectralWeight (θ : ℝ) (x ξ : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ)
    (corr : (Fin n → ℝ) → Fin n → ℝ) (g : ℝ → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  Real.exp (-glLogSpectralRate θ ξ * (t : ℝ)) *
    (v (constructedIndependentLogBrownian θ x t ω) *
      g (glLogPhase θ x ξ corr t ω))

def glLogSpectralWeightError (θ : ℝ) (x ξ : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ)
    (corr : (Fin n → ℝ) → Fin n → ℝ) (dg : ℝ → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  let z := constructedIndependentLogBrownian θ x t ω
  Real.exp (-glLogSpectralRate θ ξ * (t : ℝ)) * dg (glLogPhase θ x ξ corr t ω) *
    ∑ j, ξ j * (vectorPartial v j z - v z * corr z j)

def glLogSpectralWeightNoise (θ : ℝ) (x ξ : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ)
    (corr : (Fin n → ℝ) → Fin n → ℝ) (g dg : ℝ → ℝ)
    (j : Fin n) (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  let z := constructedIndependentLogBrownian θ x t ω
  let u := glLogPhase θ x ξ corr t ω
  Real.exp (-glLogSpectralRate θ ξ * (t : ℝ)) *
    (v z * (dg u * ξ j) + g u * vectorPartial v j z)

set_option backward.isDefEq.respectTransparency false in
/-- Exact weighted Itô residual for sine and cosine, keeping one
canonical integral against each original independent reference driver. -/
theorem glLogSpectralWeight_ito (θ : ℝ) (x ξ : Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) (hv : ContDiff ℝ 2 v)
    (hve : ∀ z, glLogBaseGenerator θ v z = glVandermondeRate θ n * v z)
    {corr : (Fin n → ℝ) → Fin n → ℝ} (hc : Continuous corr)
    (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ q, HasDerivAt g (dg q) q) (hdg : ∀ q, HasDerivAt dg (-g q) q)
    (hgb : ∀ q, ‖g q‖ ≤ 1) (hdgb : ∀ q, ‖dg q‖ ≤ 1) :
    let P := constructedLogBrownianMeasure n
    let F := constructedLogBrownianFiltration n
    let K := glLogSpectralWeightNoise θ x ξ v corr g dg
    ∃ hKa : ∀ j, StronglyAdapted F (K j),
    ∃ hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω),
    ∀ᵐ ω ∂P, ∀ t,
      glLogSpectralWeight θ x ξ v corr g t ω -
        v x * g 0 =
        (∑ j, driverIto (logBrownianFamily n) j (K j) (hKa j) (hKc j) t ω) +
          ∫ r in Ioc (0 : ℝ) (t : ℝ), glLogSpectralWeightError θ x ξ v corr dg r.toNNReal ω := by
  dsimp only
  let P := constructedLogBrownianMeasure n
  let F := constructedLogBrownianFiltration n
  let B := LogBrownianDrivers n
  let hB := logBrownianFamily n
  let X := constructedIndependentLogBrownian θ x
  let U := glLogPhase θ x ξ corr
  let A := glLogPhaseDrift θ x ξ corr
  let rate := glVandermondeRate θ n
  let κ := glLogProjectionVariance ξ / 2
  let c := glLogSpectralRate θ ξ
  let S : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => v (X t ω)
  let V : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => g (U t ω)
  let bS : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => rate * S t ω
  let bV : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => dg (U t ω) * A t ω - κ * V t ω
  let K (j : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ :=
    fun t ω => vectorPartial v j (X t ω)
  let L (j : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ :=
    fun t ω => dg (U t ω) * ξ j
  have hdc : Continuous dg := continuous_iff_continuousAt.mpr fun q => (hdg q).continuousAt
  have hXa := constructedIndependentLogBrownian_adapted θ x
  have hUa := glLogPhase_adapted θ x ξ hc
  have hSce (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => S t ω) :=
    hv.continuous.comp (constructedIndependentLogBrownian_continuous θ x ω)
  have hVce (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => V t ω) :=
    hgc.continuous.comp (glLogPhase_continuous θ x ξ hc ω)
  have hSa : StronglyAdapted F S := fun t => hv.continuous.comp_stronglyMeasurable (hXa t)
  have hVa : StronglyAdapted F V := fun t => hgc.continuous.comp_stronglyMeasurable (hUa t)
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω) := ae_of_all _ hSce
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := ae_of_all _ hVce
  have hKce (j : Fin n) (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => K j t ω) :=
    (vectorPartial_continuous _ hv j).comp
      (constructedIndependentLogBrownian_continuous θ x ω)
  have hLce (j : Fin n) (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => L j t ω) :=
    (hdc.comp (glLogPhase_continuous θ x ξ hc ω)).mul_const _
  have hKa (j : Fin n) : StronglyAdapted F (K j) := fun t =>
    (vectorPartial_continuous _ hv j).comp_stronglyMeasurable (hXa t)
  have hKc (j : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => K j t ω) := ae_of_all _ (hKce j)
  have hSdr (t : Time) : (fun ω => S t ω - S 0 ω -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), bS r.toNNReal ω) =ᵐ[P] fun ω =>
      ∑ j, driverIto hB j (K j) (hKa j) (hKc j) t ω := by
    have h := constructedLogBrownian_ito θ x v hv t
    simpa only [hve] using h
  obtain ⟨hLa, hLc, hVito⟩ := glLogPhase_trig_ito θ x ξ hc g dg hgc hg hdg hgb hdgb
  have hVdr (t : Time) : (fun ω => V t ω - V 0 ω -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), bV r.toNNReal ω) =ᵐ[P] fun ω =>
      ∑ j, driverIto hB j (L j) (hLa j) (hLc j) t ω := by
    filter_upwards [hVito] with ω hω
    rw [hω t, add_sub_cancel_right]
  have hbSc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => bS t ω) :=
    (hSce ω).const_mul _
  have hbVc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => bV t ω) :=
    ((hdc.comp (glLogPhase_continuous θ x ξ hc ω)).mul
      (glLogPhaseDrift_continuous θ x ξ hc ω)).sub ((hVce ω).const_mul _)
  have hintS : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => bS r.toNNReal ω) volume s t :=
    ae_of_all _ fun ω _ _ => ((hbSc ω).comp continuous_real_toNNReal).intervalIntegrable _ _
  have hintV : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => bV r.toNNReal ω) volume s t :=
    ae_of_all _ fun ω _ _ => ((hbVc ω).comp continuous_real_toNNReal).intervalIntegrable _ _
  let Ba := isBrownianFamily_stronglyAdapted hB
  let hind := isBrownianFamily_increment_indep hB
  have hprod := MatrixBougerol.ContinuousFiniteDriverItoProduct.continuous_finite_driver_product_ito
    (fun j t ω => B j ω t) hB.2.2.1 F Ba hind
    (fun i j hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t)
    (fun i j _ s t hst => isBrownianFamily_joint_increment_indep hB i j s t hst)
    S V bS bV hSa hVa hSc hVc hintS hintV K L hKa hLa hKc hLc hSdr hVdr
  let KV (j : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => S t ω * L j t ω
  let KS (j : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => V t ω * K j t ω
  let J (j : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => KV j t ω + KS j t ω
  have hKVa (j : Fin n) : StronglyAdapted F (KV j) := fun t => (hSa t).mul (hLa j t)
  have hKSa (j : Fin n) : StronglyAdapted F (KS j) := fun t => (hVa t).mul (hKa j t)
  have hKVc (j : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => KV j t ω) :=
    ae_of_all _ fun ω => (hSce ω).mul (hLce j ω)
  have hKSc (j : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => KS j t ω) :=
    ae_of_all _ fun ω => (hVce ω).mul (hKce j ω)
  have hJa (j : Fin n) : StronglyAdapted F (J j) := fun t => (hKVa j t).add (hKSa j t)
  have hJc (j : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => J j t ω) :=
    ae_of_all _ fun ω => ((hSce ω).mul (hLce j ω)).add ((hVce ω).mul (hKce j ω))
  have hlin (j : Fin n) := MatrixBougerol.MatrixProcessItoProduct.continuousLocalIto_add
    (hB.2.2.1 j) F (Ba j) (hind j) (KV j) (KS j) (hKVa j) (hKSa j) (hKVc j) (hKSc j)
  let Y : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => S t ω * V t ω
  let b : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω =>
    S t ω * bV t ω + V t ω * bS t ω + ∑ j, K j t ω * L j t ω
  have hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t :=
    ae_of_all _ fun ω _ _ => by
      have hbc : Continuous (fun t => b t ω) :=
        (((hSce ω).mul (hbVc ω)).add ((hVce ω).mul (hbSc ω))).add
          (continuous_finsetSum _ fun j _ => (hKce j ω).mul (hLce j ω))
      exact (hbc.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hYa : StronglyAdapted F Y := fun t => (hSa t).mul (hVa t)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) :=
    ae_of_all _ fun ω => (hSce ω).mul (hVce ω)
  have hYI (t : Time) : (fun ω => Y t ω - Y 0 ω -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω =>
      ∑ j, driverIto hB j (J j) (hJa j) (hJc j) t ω := by
    filter_upwards [hprod, ae_all_iff.mpr hlin] with ω hω hℓ
    have hξ (j : Fin n) : driverIto hB j (J j) (hJa j) (hJc j) t ω =
        weightedLocalIto (hB.2.2.1 j) F (Ba j) (hind j) S (L j) hSa (hLa j) hSc (hLc j) t ω +
        weightedLocalIto (hB.2.2.1 j) F (Ba j) (hind j) V (K j) hVa (hKa j) hVc (hKc j) t ω :=
      hℓ j t
    rw [Finset.sum_congr rfl (fun j _ => hξ j), Finset.sum_add_distrib]
    have h := hω t
    change Y t ω - Y 0 ω =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b r.toNNReal ω) + _ + _ at h
    linarith only [h]
  obtain hD := discounted_scalar_residual c hB Y b hYa hYc hb J hJa hJc hYI
  have hKexp (j : Fin n) : glLogSpectralWeightNoise θ x ξ v corr g dg j = expScale (-c) (J j) := rfl
  have hKexpa (j : Fin n) : StronglyAdapted F (glLogSpectralWeightNoise θ x ξ v corr g dg j) :=
    hKexp j ▸ expScale_adapted F (-c) (J j) (hJa j)
  have hKexpc (j : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => glLogSpectralWeightNoise θ x ξ v corr g dg j t ω) :=
    hKexp j ▸ expScale_continuous (-c) (J j) (hJc j)
  refine ⟨hKexpa, hKexpc, ?_⟩
  filter_upwards [hD] with ω hω
  intro t
  have h00 : Y 0 ω = v x * g 0 := by
    simp [Y, S, V, U, X]
  have herr (r : ℝ) : Real.exp (-c * (r.toNNReal : ℝ)) *
      (b r.toNNReal ω - c * Y r.toNNReal ω) =
      glLogSpectralWeightError θ x ξ v corr dg r.toNNReal ω := by
    let u := r.toNNReal
    let p (i : Fin n) := K i u ω
    let a (i : Fin n) := corr (X u ω) i
    let d := dg (U u ω)
    let s := S u ω
    let v := V u ω
    have h₁ : (∑ i, ξ i * (p i - s * a i)) = (∑ i, ξ i * p i) - s * ∑ i, ξ i * a i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h₂ : (∑ i, p i * (d * ξ i)) = d * ∑ i, ξ i * p i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    change Real.exp (-c * (u : ℝ)) *
      (s * (d * (-(∑ i, ξ i * a i)) - κ * v) + v * (rate * s) +
        (∑ i, p i * (d * ξ i)) - c * (s * v)) =
      Real.exp (-c * (u : ℝ)) * d * ∑ i, ξ i * (p i - s * a i)
    rw [h₁, h₂, show c = rate - κ by rfl]
    ring
  have h := hω t
  rw [h00] at h
  simp_rw [herr] at h
  convert h using 2 <;> rfl

private theorem exp_discount_norm_le (c : ℝ) {t T : Time} (ht : t ≤ T) :
    ‖Real.exp (-c * (t : ℝ))‖ ≤ Real.exp (|c| * (T : ℝ)) := by
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (neg_le_abs c) t.coe_nonneg).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (abs_nonneg _))

private theorem stoppedProcess_time_apply {Ω : Type*} (M : Time → Ω → ℝ) (τ : Ω → Time)
    (t : Time) (ω : Ω) :
    stoppedProcess M (fun ω => (τ ω : WithTop Time)) t ω = M (min t (τ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe]

set_option backward.isDefEq.respectTransparency false in
/-- Conditional on compact containment and the exact logarithmic gradient on
positive stopped prefixes, the weighted spectral test is a true reference
martingale at the stop. This uses the same driver integrals as the raw identity. -/
theorem glLogSpectralWeight_stopped_reference_martingale (θ : ℝ) (x ξ : Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) (hv : ContDiff ℝ 2 v)
    (hve : ∀ z, glLogBaseGenerator θ v z = glVandermondeRate θ n * v z)
    {corr : (Fin n → ℝ) → Fin n → ℝ} (hc : Continuous corr)
    (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ q, HasDerivAt g (dg q) q) (hdg : ∀ q, HasDerivAt dg (-g q) q)
    (hgb : ∀ q, ‖g q‖ ≤ 1) (hdgb : ∀ q, ‖dg q‖ ≤ 1)
    (T : Time) (τ : ConstructedLogBrownianSpace n → Time)
    (hτ : IsStoppingTime (constructedLogBrownianFiltration n) (fun ω => (τ ω : WithTop Time)))
    (hτT : ∀ ω, τ ω ≤ T)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hprefix : ∀ ω, 0 < τ ω → ∀ t ≤ τ ω, constructedIndependentLogBrownian θ x t ω ∈ K)
    (hcancel : ∀ ω, 0 < τ ω → ∀ t ≤ τ ω, ∀ j,
      let z := constructedIndependentLogBrownian θ x t ω
      vectorPartial v j z = v z * corr z j) :
    Martingale (stoppedProcess (glLogSpectralWeight θ x ξ v corr g)
      (fun ω => (τ ω : WithTop Time))) (constructedLogBrownianFiltration n)
      (constructedLogBrownianMeasure n) := by
  let P := constructedLogBrownianMeasure n
  let F := constructedLogBrownianFiltration n
  let X := constructedIndependentLogBrownian θ x
  let U := glLogPhase θ x ξ corr
  let V := glLogSpectralWeight θ x ξ v corr g
  let R := glLogSpectralWeightError θ x ξ v corr dg
  let J := glLogSpectralWeightNoise θ x ξ v corr g dg
  let c := glLogSpectralRate θ ξ
  let σ := fun ω => (τ ω : WithTop Time)
  let a := v x
  let H : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω =>
    V t ω - a * g 0 - adaptedTimePrimitive R t ω
  have hdc : Continuous dg := continuous_iff_continuousAt.mpr fun q => (hdg q).continuousAt
  have hXa := constructedIndependentLogBrownian_adapted θ x
  have hUa := glLogPhase_adapted θ x ξ hc
  have hUc := glLogPhase_continuous θ x ξ hc
  have hXc := constructedIndependentLogBrownian_continuous θ x
  have hRc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => R t ω) := by
    apply ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (hdc.comp (hUc ω))).mul
    apply continuous_finsetSum
    intro j _
    apply Continuous.const_mul
    exact ((vectorPartial_continuous _ hv j).comp (hXc ω)).sub
      ((hv.continuous.comp (hXc ω)).mul
        (((continuous_apply j).comp hc).comp (hXc ω)))
  have hRa : StronglyAdapted F R := fun t =>
    ((hdc.comp_stronglyMeasurable (hUa t)).const_mul _).mul
      (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        (((vectorPartial_continuous _ hv j).comp_stronglyMeasurable
          (hXa t)).sub
          ((hv.continuous.comp_stronglyMeasurable (hXa t)).mul
            (((continuous_apply j).comp hc).comp_stronglyMeasurable (hXa t)))).const_mul _)
  have hVa : StronglyAdapted F V := fun t =>
    ((hv.continuous.comp_stronglyMeasurable (hXa t)).mul
      (hgc.continuous.comp_stronglyMeasurable (hUa t))).const_mul _
  have hVc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => V t ω) :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      ((hv.continuous.comp (hXc ω)).mul (hgc.continuous.comp (hUc ω)))
  have hH0 (ω : ConstructedLogBrownianSpace n) : H 0 ω = 0 := by
    simp [H, V, a, glLogSpectralWeight, adaptedTimePrimitive_zero]
  have hHa : StronglyAdapted F H :=
    fun t => ((hVa t).sub stronglyMeasurable_const).sub
      (adaptedTimePrimitive_stronglyAdapted F R hRa t)
  have hHc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => H t ω) := by
    apply ((hVc ω).sub continuous_const).sub
    rw [funext (adaptedTimePrimitive_eq_integral R ω (hRc ω))]
    exact timeIntegralPrimitive_continuous _ fun s t =>
      ((hRc ω).comp continuous_real_toNNReal).intervalIntegrable s t
  obtain ⟨hJa, hJc, hIto⟩ := glLogSpectralWeight_ito θ x ξ v hv hve hc g dg hgc hg hdg hgb hdgb
  have hI (t : Time) : H t =ᵐ[P] fun ω =>
      ∑ j, driverIto (logBrownianFamily n) j (J j) (hJa j) (hJc j) t ω := by
    filter_upwards [hIto] with ω hω
    change V t ω - a * g 0 - adaptedTimePrimitive R t ω = _
    rw [adaptedTimePrimitive_eq_integral R ω (hRc ω), hω t, add_sub_cancel_right]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hv.continuous.continuousOn
  choose E hE using fun j : Fin n => hK.exists_bound_of_continuousOn
    (vectorPartial_continuous _ hv j).continuousOn
  let cap := Real.exp (|c| * (T : ℝ)) * (|C| * (∑ j, ‖ξ j‖) + ∑ j, |E j|)
  obtain ⟨N, hN⟩ := exists_nat_ge cap
  have hJb : ∀ᵐ ω ∂P, 0 < τ ω → ∀ j t, t ≤ τ ω → ‖J j t ω‖ ≤ (N : ℝ) := by
    refine ae_of_all _ fun ω hp j t ht => ?_
    have hXt : X t ω ∈ K := hprefix ω hp t ht
    have htime : t ≤ T := ht.trans (hτT ω)
    have hξ : ‖ξ j‖ ≤ ∑ i, ‖ξ i‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (ξ i)) (Finset.mem_univ j)
    have hEj : ‖vectorPartial v j (X t ω)‖ ≤ ∑ i, |E i| :=
      (hE j _ hXt).trans ((le_abs_self (E j)).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (E i)) (Finset.mem_univ j)))
    change ‖Real.exp (-c * (t : ℝ)) *
      (v (X t ω) * (dg (U t ω) * ξ j) +
        g (U t ω) * vectorPartial v j (X t ω))‖ ≤ _
    apply le_trans _ hN
    rw [norm_mul]
    apply mul_le_mul (exp_discount_norm_le c htime) _ (norm_nonneg _) (Real.exp_nonneg _)
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul, norm_mul]
      apply mul_le_mul ((hC _ hXt).trans (le_abs_self C)) _ (by positivity) (abs_nonneg _)
      simpa only [one_mul] using
        (mul_le_mul (hdgb (U t ω)) hξ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)))
    · rw [norm_mul]
      simpa only [one_mul] using
        (mul_le_mul (hgb (U t ω)) hEj (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)))
  have hM := martingale_stopped_of_finite_ito (logBrownianFamily n) H hHa hHc hH0 J hJa hJc
    hI τ hτ N hJb

  have hR0 (ω : ConstructedLogBrownianSpace n) {t : Time} (ht : t ≤ τ ω) :
      adaptedTimePrimitive R t ω = 0 := by
    by_cases hp : 0 < τ ω
    · rw [adaptedTimePrimitive_eq_integral R ω (hRc ω)]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr
      have hrτ : r.toNNReal ≤ τ ω :=
        (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      simp only [R, glLogSpectralWeightError, hcancel ω hp _ hrτ, sub_self, mul_zero,
        Finset.sum_const_zero]
    · have hz : t = 0 := le_antisymm (ht.trans (le_of_not_gt hp)) bot_le
      simp [hz, adaptedTimePrimitive_zero]
  have hplus := hM.add (martingale_const F P (a * g 0))
  apply hplus.congr (hVa.stoppedProcess hVc hτ)
  intro t
  refine ae_of_all _ fun ω => ?_
  change stoppedProcess H σ t ω + a * g 0 = stoppedProcess V σ t ω
  rw [stoppedProcess_time_apply H τ, stoppedProcess_time_apply V τ]
  change V (min t (τ ω)) ω - a * g 0 - adaptedTimePrimitive R (min t (τ ω)) ω + a * g 0 = _
  rw [hR0 ω (min_le_right _ _), sub_zero, sub_add_cancel]

/-- The real spectral test of the corrected phase, with the Gaussian factor
on the reference clock. -/
def glLogPhaseSpectralTest (θ : ℝ) (x ξ : Fin n → ℝ)
    (corr : (Fin n → ℝ) → Fin n → ℝ) (g : ℝ → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  Real.exp (glLogProjectionVariance ξ * (t : ℝ) / 2) *
    g (glLogPhase θ x ξ corr t ω)

/-- A common bound for the stopped phase tests on a finite reference horizon. -/
theorem glLogPhaseSpectralTest_stopped_bound (θ : ℝ) (x ξ : Fin n → ℝ)
    (corr : (Fin n → ℝ) → Fin n → ℝ) (g : ℝ → ℝ) (hgb : ∀ q, ‖g q‖ ≤ 1)
    (T : Time) (τ : ConstructedLogBrownianSpace n → Time) (hτT : ∀ ω, τ ω ≤ T)
    (t : Time) (ω : ConstructedLogBrownianSpace n) :
    ‖stoppedProcess (glLogPhaseSpectralTest θ x ξ corr g)
      (fun p => (τ p : WithTop Time)) t ω‖ ≤
      Real.exp (glLogProjectionVariance ξ * (T : ℝ) / 2) := by
  have hvar : 0 ≤ glLogProjectionVariance ξ := by unfold glLogProjectionVariance; positivity
  rw [stoppedProcess_time_apply, glLogPhaseSpectralTest, norm_mul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (hgb _) (Real.exp_nonneg _)).trans
  rw [mul_one, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (min_le_right t (τ ω)).trans (hτT ω)) hvar) (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- The exact stopped phase martingale under a finite-horizon density law.
Agreement of the density with the eigenfunction is needed only on the stopped
prefix. The martingale is tested on the reference filtration. -/
theorem glLogPhaseSpectralTest_stopped_martingale_of_density (θ : ℝ) (x ξ : Fin n → ℝ)
    (v : (Fin n → ℝ) → ℝ) (hv : ContDiff ℝ 2 v)
    (hve : ∀ z, glLogBaseGenerator θ v z = glVandermondeRate θ n * v z)
    {corr : (Fin n → ℝ) → Fin n → ℝ} (hc : Continuous corr)
    (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ q, HasDerivAt g (dg q) q) (hdg : ∀ q, HasDerivAt dg (-g q) q)
    (hgb : ∀ q, ‖g q‖ ≤ 1) (hdgb : ∀ q, ‖dg q‖ ≤ 1)
    (T : Time) (τ : ConstructedLogBrownianSpace n → Time)
    (hτ : IsStoppingTime (constructedLogBrownianFiltration n) (fun ω => (τ ω : WithTop Time)))
    (hτT : ∀ ω, τ ω ≤ T)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hprefix : ∀ ω, 0 < τ ω → ∀ t ≤ τ ω, constructedIndependentLogBrownian θ x t ω ∈ K)
    (hcancel : ∀ ω, 0 < τ ω → ∀ t ≤ τ ω, ∀ j,
      let z := constructedIndependentLogBrownian θ x t ω
      vectorPartial v j z = v z * corr z j)
    {D : Process (ConstructedLogBrownianSpace n) ℝ}
    (hD : Martingale D (constructedLogBrownianFiltration n) (constructedLogBrownianMeasure n))
    (hDc : ∀ ω, Continuous (fun t => D t ω))
    (ν : Measure (ConstructedLogBrownianSpace n)) [IsProbabilityMeasure ν]
    (hν : ν = (constructedLogBrownianMeasure n).withDensity (fun ω => ENNReal.ofReal (D T ω)))
    (hDnonneg : ∀ᵐ ω ∂constructedLogBrownianMeasure n, 0 ≤ D T ω)
    (hDmatch : ∀ᵐ ω ∂constructedLogBrownianMeasure n, ∀ t ≤ τ ω,
      D t ω = Real.exp (-glVandermondeRate θ n * (t : ℝ)) *
        v (constructedIndependentLogBrownian θ x t ω) / v x) :
    Martingale (stoppedProcess (glLogPhaseSpectralTest θ x ξ corr g)
      (fun ω => (τ ω : WithTop Time))) (constructedLogBrownianFiltration n) ν := by
  let F := constructedLogBrownianFiltration n
  let P := constructedLogBrownianMeasure n
  let V := glLogSpectralWeight θ x ξ v corr g
  let Y := glLogPhaseSpectralTest θ x ξ corr g
  let σ := fun ω => (τ ω : WithTop Time)
  have hM : Martingale (stoppedProcess V σ) F P :=
    glLogSpectralWeight_stopped_reference_martingale θ x ξ v hv hve hc
      g dg hgc hg hdg hgb hdgb T τ hτ hτT hK hprefix hcancel
  have hUa := glLogPhase_adapted θ x ξ hc
  have hUc := glLogPhase_continuous θ x ξ hc
  have hYa : StronglyAdapted F Y := fun t =>
    (hgc.continuous.comp_stronglyMeasurable (hUa t)).const_mul _
  have hYc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => Y t ω) :=
    (Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).div_const 2)).mul
      (hgc.continuous.comp (hUc ω))
  have hProd : Martingale (stoppedProcess (fun t ω => D t ω * Y t ω) σ) F P := by
    have hscale := hM.smul (v x)⁻¹
    have hPa : StronglyAdapted F (fun t ω => D t ω * Y t ω) :=
      fun t => (hD.stronglyAdapted t).mul (hYa t)
    have hPc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => D t ω * Y t ω) :=
      (hDc ω).mul (hYc ω)
    apply hscale.congr (hPa.stoppedProcess hPc hτ)
    intro t
    filter_upwards [hDmatch] with ω hω
    change (v x)⁻¹ * stoppedProcess V σ t ω = stoppedProcess (fun t ω => D t ω * Y t ω) σ t ω
    rw [stoppedProcess_time_apply V τ, stoppedProcess_time_apply (fun t ω => D t ω * Y t ω) τ]
    let s := min t (τ ω)
    change (v x)⁻¹ * V s ω = D s ω * Y s ω
    rw [hω s (min_le_right _ _)]
    have he : Real.exp (-glLogSpectralRate θ ξ * (s : ℝ)) =
        Real.exp (-glVandermondeRate θ n * (s : ℝ)) *
          Real.exp (glLogProjectionVariance ξ * (s : ℝ) / 2) := by
      rw [← Real.exp_add]
      congr 1
      unfold glLogSpectralRate
      ring
    dsimp only [V, Y, glLogSpectralWeight, glLogPhaseSpectralTest]
    rw [he]
    ring
  let C := Real.exp (glLogProjectionVariance ξ * (T : ℝ) / 2)
  have hbound : ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess Y σ t ω‖ ≤ C :=
    ae_of_all _ fun ω t => glLogPhaseSpectralTest_stopped_bound θ x ξ corr g hgb T τ hτT t ω
  exact martingale_stopped_of_density_of_le_horizon hD hDc T ν hν hDnonneg Y hYa hYc σ hτ
    (fun ω => WithTop.coe_le_coe.mpr (hτT ω)) hProd C (Real.exp_nonneg _) hbound

end LaguerrePolyaEvolutions
