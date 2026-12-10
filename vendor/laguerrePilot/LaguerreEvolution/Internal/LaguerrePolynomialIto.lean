module

public import LaguerreEvolution.Internal.LocallyC2FiniteEnergyVectorIto
public import LaguerreEvolution.Internal.CompactVectorBounds
public import LaguerreEvolution.Internal.CompactPolynomialMoments
public import LaguerreEvolution.Internal.LaguerrePolynomialTimeDrift
public import LaguerreEvolution.Internal.FiniteDriverItoSum
import Mathlib.Tactic

/-! Actual polynomial martingale identities for a given unbounded Laguerre SDE
representation. No process law, noncollision, or entrance law is constructed. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_polynomial_ito_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hpos : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreItoDrift n d θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (henergy : ∀ i T, Integrable (fun z => horizonIntegrand
      (fun t ω => MvPolynomial.eval (X t ω) (MvPolynomial.pderiv i p) *
        laguerreItoDiffusion (X t ω i)) T z ^ 2) (volume.prod P)) :
    ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) ∧ (∀ t, MemLp (I i t) 2 P) ∧
          ∀ T, ∃ H : predictableL2Closure ℱ P,
            (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (fun t ω => MvPolynomial.eval (X t ω) (MvPolynomial.pderiv i p) *
                laguerreItoDiffusion (X t ω i)) T ∧
            I i T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      Martingale (finiteItoDriverSum I Finset.univ) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => finiteItoDriverSum I Finset.univ t ω)) ∧
      (∀ t, MemLp (finiteItoDriverSum I Finset.univ t) 2 P) ∧
      ∀ᵐ ω ∂P, ∀ T, MvPolynomial.eval (X T ω) p - MvPolynomial.eval (X 0 ω) p =
        finiteItoDriverSum I Finset.univ T ω +
          ∫ r in Ioc (0 : ℝ) (T : ℝ), MvPolynomial.eval (X r.toNNReal ω) (laguerrePolynomialRepresentative n d θ p hp) := by
  let f := fun y => MvPolynomial.eval y p
  have hf : ContDiff ℝ 2 f := polynomial_eval_contDiff n p 2
  let A : ℝ≥0 → Ω → Fin n → ℝ := fun t ω i => laguerreItoDrift n d θ (X t ω) i
  let K : ℝ≥0 → Ω → Fin n → ℝ := fun t ω i => laguerreItoDiffusion (X t ω i)
  have hKa (i) : StronglyAdapted ℱ (fun t ω => K t ω i) := fun t =>
    laguerreItoDiffusion_continuous.comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hXa t))
  have hKc (i) : ∀ᵐ ω ∂P, Continuous (fun t => K t ω i) :=
    hXc.mono fun _ hc => laguerreItoDiffusion_continuous.comp ((continuous_apply i).comp hc)
  have hE : ∀ i T, Integrable (fun z => horizonIntegrand
      (fun t ω => vectorPartial f i (X t ω)*K t ω i) T z^2) (volume.prod P) := by
    simpa only [f,K,vectorPartial_polynomial_eval] using henergy
  obtain ⟨I,hI,hF⟩ := vector_ito_C2_locally_finiteEnergy B hB ℱ hBa hind hcross hjoint
    X A K hXa hXc ha hKa hKc hXI f hf hE
  refine ⟨I, ?_, finiteItoDriverSum_martingale ℱ I (fun i => (hI i).2.1) _,
    finiteItoDriverSum_continuous I (fun i => (hI i).2.2.1) _,
    finiteItoDriverSum_memLp_two I (fun i => (hI i).2.2.2.1) _, ?_⟩
  · simpa only [f, K, vectorPartial_polynomial_eval] using hI
  · filter_upwards [hF, hXc, hpos, hsep, ae_all_iff.mpr ha] with ω hFω hc hx hs haω
    intro T
    have ht := laguerre_polynomial_time_drift n d θ (fun t => X t ω) hc hx hs haω p hp T
    have hv := hFω T
    change MvPolynomial.eval (X T ω) p - MvPolynomial.eval (X 0 ω) p =
      (∑ i, I i T ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial (fun y => MvPolynomial.eval y p) i (X r.toNNReal ω) * laguerreItoDrift n d θ (X r.toNNReal ω) i) +
        (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial (fun y => MvPolynomial.eval y p) i i (X r.toNNReal ω) * laguerreItoDiffusion (X r.toNNReal ω i) ^ 2) at hv
    simp only [finiteItoDriverSum, Finset.sum_apply]
    linarith only [hv, ht]

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_polynomial_dynkin_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hpos : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreItoDrift n d θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (henergy : ∀ i T, Integrable (fun z => horizonIntegrand
      (fun t ω => MvPolynomial.eval (X t ω) (MvPolynomial.pderiv i p) *
        laguerreItoDiffusion (X t ω i)) T z ^ 2) (volume.prod P))
    (hpInt : ∀ T, Integrable (fun ω => MvPolynomial.eval (X T ω) p) P) :
    (∀ T : ℝ≥0, Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      MvPolynomial.eval (X r.toNNReal ω) (laguerrePolynomialRepresentative n d θ p hp)) P) ∧
    ∀ T : ℝ≥0, (∫ ω, MvPolynomial.eval (X T ω) p ∂P) =
      (∫ ω, MvPolynomial.eval (X 0 ω) p ∂P) +
      ∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        MvPolynomial.eval (X r.toNNReal ω) (laguerrePolynomialRepresentative n d θ p hp)) ∂P := by
  obtain ⟨I, _, hJm, _, _, hF⟩ := laguerre_polynomial_ito_martingale n d θ B hB ℱ hBa hind hcross hjoint
    X hXa hXc hpos ha hXI hsep p hp henergy
  let J := finiteItoDriverSum I Finset.univ
  let D := fun (T : ℝ≥0) ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
    MvPolynomial.eval (X r.toNNReal ω) (laguerrePolynomialRepresentative n d θ p hp)
  have hJ0 : J 0 =ᵐ[P] (fun _ => (0 : ℝ)) := by
    filter_upwards [hF] with ω hω
    have h := hω 0
    simpa only [sub_self, NNReal.coe_zero, Ioc_self, Measure.restrict_empty,
      integral_zero_measure, add_zero] using h.symm
  have hJmean (T : ℝ≥0) : (∫ ω, J T ω ∂P) = 0 := by
    have h := hJm.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at h
    exact h.symm.trans ((integral_congr_ae hJ0).trans (integral_zero Ω ℝ))
  have hDae (T : ℝ≥0) : D T =ᵐ[P] (fun ω => MvPolynomial.eval (X T ω) p - MvPolynomial.eval (X 0 ω) p - J T ω) := by
    filter_upwards [hF] with ω hω
    have h := hω T
    change D T ω = _
    change _ = J T ω + D T ω at h
    linarith only [h]
  have hDInt (T : ℝ≥0) : Integrable (D T) P :=
    (((hpInt T).sub (hpInt 0)).sub (hJm.integrable T)).congr (hDae T).symm
  refine ⟨hDInt, ?_⟩
  intro T
  have heq : (fun ω => MvPolynomial.eval (X T ω) p - MvPolynomial.eval (X 0 ω) p) =ᵐ[P]
      (fun ω => J T ω + D T ω) := hF.mono fun _ h => h T
  have h := integral_congr_ae heq
  rw [integral_sub (hpInt T) (hpInt 0), integral_add (hJm.integrable T) (hDInt T), hJmean T, zero_add] at h
  linarith only [h]

end LaguerreGeneral.Internal
