module

public import GLNSpde.Finite.LogDoobPhaseIto
public import GLNSpde.Finite.ZeroTailDiscount
import MatrixBougerol.MatrixProcessItoProduct

/-! Shared-driver product Itô on the Vandermonde and a corrected real
Brownian projection. The remaining drift vanishes precisely where the
correction equals the logarithmic gradient of the Vandermonde. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal MatrixBougerol.DeterministicExponentialIto
open MatrixBougerol.LocalFiniteDriverItoSums
open scoped NNReal ENNReal BigOperators

namespace GLNSpde

open Draft

variable {n : ℕ}

def glLogSpectralRate (θ : ℝ) (ξ : Fin n → ℝ) : ℝ :=
  glVandermondeRate θ n - glLogProjectionVariance ξ / 2

def glLogSpectralVandermonde (θ : ℝ) (x ξ : Fin n → ℝ)
    (corr : (Fin n → ℝ) → Fin n → ℝ) (g : ℝ → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  Real.exp (-glLogSpectralRate θ ξ * (t : ℝ)) *
    (glLogVandermonde (constructedIndependentLogBrownian θ x t ω) *
      g (glLogPhase θ x ξ corr t ω))

def glLogSpectralError (θ : ℝ) (x ξ : Fin n → ℝ)
    (corr : (Fin n → ℝ) → Fin n → ℝ) (dg : ℝ → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  let z := constructedIndependentLogBrownian θ x t ω
  Real.exp (-glLogSpectralRate θ ξ * (t : ℝ)) * dg (glLogPhase θ x ξ corr t ω) *
    ∑ j, ξ j * (vectorPartial glLogVandermonde j z - glLogVandermonde z * corr z j)

def glLogSpectralNoise (θ : ℝ) (x ξ : Fin n → ℝ)
    (corr : (Fin n → ℝ) → Fin n → ℝ) (g dg : ℝ → ℝ)
    (j : Fin n) (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  let z := constructedIndependentLogBrownian θ x t ω
  let u := glLogPhase θ x ξ corr t ω
  Real.exp (-glLogSpectralRate θ ξ * (t : ℝ)) *
    (glLogVandermonde z * (dg u * ξ j) + g u * vectorPartial glLogVandermonde j z)

set_option backward.isDefEq.respectTransparency false in
/-- Exact weighted Itô residual for sine and cosine, keeping one
canonical integral against each original independent reference driver. -/
theorem glLogSpectralVandermonde_ito (θ : ℝ) (x ξ : Fin n → ℝ)
    {corr : (Fin n → ℝ) → Fin n → ℝ} (hc : Continuous corr)
    (g dg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ q, HasDerivAt g (dg q) q) (hdg : ∀ q, HasDerivAt dg (-g q) q)
    (hgb : ∀ q, ‖g q‖ ≤ 1) (hdgb : ∀ q, ‖dg q‖ ≤ 1) :
    let P := constructedLogBrownianMeasure n
    let F := constructedLogBrownianFiltration n
    let K := glLogSpectralNoise θ x ξ corr g dg
    ∃ hKa : ∀ j, StronglyAdapted F (K j),
    ∃ hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω),
    ∀ᵐ ω ∂P, ∀ t,
      glLogSpectralVandermonde θ x ξ corr g t ω -
        glLogVandermonde x * g 0 =
        (∑ j, driverIto (logBrownianFamily n) j (K j) (hKa j) (hKc j) t ω) +
          ∫ r in Ioc (0 : ℝ) (t : ℝ), glLogSpectralError θ x ξ corr dg r.toNNReal ω := by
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
  let S : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => glLogVandermonde (X t ω)
  let V : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => g (U t ω)
  let bS : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => rate * S t ω
  let bV : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => dg (U t ω) * A t ω - κ * V t ω
  let K (j : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ :=
    fun t ω => vectorPartial glLogVandermonde j (X t ω)
  let L (j : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ :=
    fun t ω => dg (U t ω) * ξ j
  have hdc : Continuous dg := continuous_iff_continuousAt.mpr fun q => (hdg q).continuousAt
  have hXa := constructedIndependentLogBrownian_adapted θ x
  have hUa := glLogPhase_adapted θ x ξ hc
  have hSce (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => S t ω) :=
    continuous_glLogVandermonde.comp (constructedIndependentLogBrownian_continuous θ x ω)
  have hVce (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => V t ω) :=
    hgc.continuous.comp (glLogPhase_continuous θ x ξ hc ω)
  have hSa : StronglyAdapted F S := fun t => continuous_glLogVandermonde.comp_stronglyMeasurable (hXa t)
  have hVa : StronglyAdapted F V := fun t => hgc.continuous.comp_stronglyMeasurable (hUa t)
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω) := ae_of_all _ hSce
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := ae_of_all _ hVce
  have hKce (j : Fin n) (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => K j t ω) :=
    (vectorPartial_continuous _ contDiff_glLogVandermonde j).comp
      (constructedIndependentLogBrownian_continuous θ x ω)
  have hLce (j : Fin n) (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => L j t ω) :=
    (hdc.comp (glLogPhase_continuous θ x ξ hc ω)).mul_const _
  have hKa (j : Fin n) : StronglyAdapted F (K j) := fun t =>
    (vectorPartial_continuous _ contDiff_glLogVandermonde j).comp_stronglyMeasurable (hXa t)
  have hKc (j : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => K j t ω) := ae_of_all _ (hKce j)
  have hSdr (t : Time) : (fun ω => S t ω - S 0 ω -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), bS r.toNNReal ω) =ᵐ[P] fun ω =>
      ∑ j, driverIto hB j (K j) (hKa j) (hKc j) t ω := by
    have h := constructedLogBrownian_ito θ x glLogVandermonde contDiff_glLogVandermonde t
    simpa only [glLogBaseGenerator_vandermonde] using h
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
  have hKexp (j : Fin n) : glLogSpectralNoise θ x ξ corr g dg j = expScale (-c) (J j) := rfl
  have hKexpa (j : Fin n) : StronglyAdapted F (glLogSpectralNoise θ x ξ corr g dg j) :=
    hKexp j ▸ expScale_adapted F (-c) (J j) (hJa j)
  have hKexpc (j : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => glLogSpectralNoise θ x ξ corr g dg j t ω) :=
    hKexp j ▸ expScale_continuous (-c) (J j) (hJc j)
  refine ⟨hKexpa, hKexpc, ?_⟩
  filter_upwards [hD] with ω hω
  intro t
  have h00 : Y 0 ω = glLogVandermonde x * g 0 := by
    simp [Y, S, V, U, X]
  have herr (r : ℝ) : Real.exp (-c * (r.toNNReal : ℝ)) *
      (b r.toNNReal ω - c * Y r.toNNReal ω) =
      glLogSpectralError θ x ξ corr dg r.toNNReal ω := by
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

end GLNSpde
