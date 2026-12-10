module

public import LaguerreEvolution.Internal.LaguerreMomentEquations
public import LaguerreEvolution.Internal.ForwardPolynomialFlow
public import LaguerreEvolution.Internal.LaguerrePolynomialEnergy
import Mathlib.Tactic

/-! Actual finite-degree polynomial moment transport for GIVEN Laguerre SDE laws.
The moment integral equation is produced from the original SDE inputs. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def integrablePolynomialMean {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) (X : Ω → Fin n → ℝ)
    (hInt : ∀ q : MvPolynomial (Fin n) ℝ, Integrable (fun ω => MvPolynomial.eval (X ω) q) P) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun q := ∫ ω, MvPolynomial.eval (X ω) q ∂P
  map_add' p q := by
    simp only [map_add]
    exact integral_add (hInt p) (hInt q)
  map_smul' c p := by
    simp only [MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
      RingHom.id_apply,smul_eq_mul]
    exact integral_const_mul c _

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_degree_moments_eq_flow {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (henergy : ∀ (q : MvPolynomial (Fin n) ℝ) i T, Integrable (fun z => horizonIntegrand
      (fun t ω => MvPolynomial.eval (X t ω) (MvPolynomial.pderiv i q) *
        laguerreItoDiffusion (X t ω i)) T z ^ 2) (volume.prod P))
    (hpInt : ∀ (q : MvPolynomial (Fin n) ℝ) T, Integrable (fun ω => MvPolynomial.eval (X T ω) q) P)
    (hprod : ∀ (q : MvPolynomial (Fin n) ℝ) (T : ℝ≥0), Integrable
      (fun z : ℝ × Ω => MvPolynomial.eval (X z.1.toNNReal z.2) q)
        ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P))
    (k : ℕ) (p : symmetricDegreeSubmodule n k) (T : ℝ≥0) :
    (∫ ω, MvPolynomial.eval (X T ω) p.val ∂P) =
      ∫ ω, MvPolynomial.eval (X 0 ω)
        (degreeLinearFlow n k (laguerreDegreeLinearMap n k d θ) p (T : ℝ)).val ∂P := by
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P := ((hXa t).mono (ℱ.le t)).measurable.aemeasurable
  let A := laguerreDegreeLinearMap n k d θ
  let m : ℝ → Module.Dual ℝ (symmetricDegreeSubmodule n k) := fun t =>
    (integrablePolynomialMean n P (X t.toNNReal) (fun q => hpInt q _)).comp
      (symmetricDegreeSubmodule n k).subtype
  have hm (t : ℝ) (q : symmetricDegreeSubmodule n k) : m t q =
      ∫ ω, MvPolynomial.eval (X t.toNNReal ω) q.val ∂P := rfl
  have hc (q : symmetricDegreeSubmodule n k) : ContinuousOn (fun t => m t q) (Ici (0 : ℝ)) :=
    (laguerre_polynomial_moment_integral n d θ B hB ℱ hBa hind hcross hjoint
      X hXa hXc hpos ha hXI hsep q.val ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1
      (henergy q.val) (hpInt q.val) (hprod _)).1
  have hA (q : symmetricDegreeSubmodule n k) : (A q).val =
      laguerrePolynomialRepresentative n d θ q.val ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1 := rfl
  have heq (t : ℝ) (ht : t ∈ Ici 0) (q : symmetricDegreeSubmodule n k) :
      m t q = m 0 q + ∫ s in (0 : ℝ)..t, m s (A q) := by
    have h := (laguerre_polynomial_moment_integral n d θ B hB ℱ hBa hind hcross hjoint
      X hXa hXc hpos ha hXI hsep q.val ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1
      (henergy q.val) (hpInt q.val) (hprod _)).2 t ht
    simpa only [hm, hA, Real.toNNReal_zero] using h
  have h := degreeMoments_eq_flow_of_scalar_integral_eq_Ici n k A (m 0) m hc heq
    (T : ℝ) T.coe_nonneg p
  simpa only [hm, Real.toNNReal_coe, Real.toNNReal_zero, A] using h

def HasUniformExponentialTraceMoments {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∃ ε M : ℝ, 0 < ε ∧
    (∀ t ≤ T, Integrable (fun ω => Real.exp (ε * ∑ i, X t ω i)) P) ∧
    ∀ t ≤ T, (∫ ω, Real.exp (ε * ∑ i, X t ω i) ∂P) ≤ M

lemma uniform_exponential_trace_moments_of_geometric_bound
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (S C : ℝ) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hExp : ∀ (t : ℝ≥0) (ε : ℝ), 0 ≤ ε → ε*(S+C*(t : ℝ)) < 1 →
      Integrable (fun ω => Real.exp (ε*∑ i,X t ω i)) P ∧
      (∫ ω,Real.exp (ε*∑ i,X t ω i) ∂P) ≤ 1/(1-ε*(S+C*(t : ℝ)))) :
    HasUniformExponentialTraceMoments n P X := by
  intro T
  let A : ℝ := S+C*(T : ℝ)+1
  have hA : 0 < A := by dsimp only [A]; positivity
  let ε : ℝ := 1/(2*A)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hhalf : ε*A=1/2 := by dsimp only [ε]; field_simp
  have hbound (t : ℝ≥0) (ht : t ≤ T) : ε*(S+C*(t : ℝ)) ≤ 1/2 := by
    rw [← hhalf]
    apply mul_le_mul_of_nonneg_left _ hε.le
    dsimp only [A]
    have hh : (t : ℝ) ≤ (T : ℝ) := ht
    nlinarith only [mul_le_mul_of_nonneg_left hh hC]
  refine ⟨ε,2,hε,?_,?_⟩
  · intro t ht
    exact (hExp t ε hε.le ((hbound t ht).trans_lt (by norm_num))).1
  · intro t ht
    apply (hExp t ε hε.le ((hbound t ht).trans_lt (by norm_num))).2.trans
    have hp : 0 < 1-ε*(S+C*(t : ℝ)) := by linarith only [hbound t ht]
    apply (div_le_iff₀ hp).mpr
    linarith only [hbound t ht]

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_degree_moments_eq_flow_of_exponential_trace {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (hExpo : HasUniformExponentialTraceMoments n P X)
    (k : ℕ) (p : symmetricDegreeSubmodule n k) (T : ℝ≥0) :
    (∫ ω, MvPolynomial.eval (X T ω) p.val ∂P) =
      ∫ ω, MvPolynomial.eval (X 0 ω)
        (degreeLinearFlow n k (laguerreDegreeLinearMap n k d θ) p (T : ℝ)).val ∂P := by
  have hXm (t : ℝ≥0) : AEStronglyMeasurable (X t) P :=
    ((hXa t).mono (ℱ.le t)).aestronglyMeasurable
  have henergy (q : MvPolynomial (Fin n) ℝ) (i : Fin n) (S : ℝ≥0) :
      Integrable (fun z => horizonIntegrand (fun t ω =>
        MvPolynomial.eval (X t ω) (MvPolynomial.pderiv i q)*laguerreItoDiffusion (X t ω i)) S z^2)
          (volume.prod P) := by
    obtain ⟨ε,M,hε,he,hm⟩ := hExpo S
    exact laguerre_polynomial_noise_horizon_energy P n X hXm hXc hpos S ε M hε he hm q i
  have hpInt (q : MvPolynomial (Fin n) ℝ) (S : ℝ≥0) :
      Integrable (fun ω => MvPolynomial.eval (X S ω) q) P := by
    obtain ⟨ε,M,hε,he,hm⟩ := hExpo S
    exact integrable_polynomial_comp_of_exp_trace P n (X S) (hXm S).aemeasurable
      (hpos.mono fun ω hx => hx S) ε hε (he S le_rfl) q
  have hprod (q : MvPolynomial (Fin n) ℝ) (S : ℝ≥0) :
      Integrable (fun z : ℝ × Ω => MvPolynomial.eval (X z.1.toNNReal z.2) q)
        ((volume.restrict (Ioc (0 : ℝ) (S : ℝ))).prod P) := by
    obtain ⟨ε,M,hε,he,hm⟩ := hExpo S
    exact integrable_polynomial_finite_horizon P n X hXm hXc hpos S ε M hε he hm q
  exact laguerre_degree_moments_eq_flow n d θ B hB ℱ hBa hind hcross hjoint X hXa hXc hpos
    ha hXI hsep henergy hpInt hprod k p T

end LaguerreGeneral.Internal
