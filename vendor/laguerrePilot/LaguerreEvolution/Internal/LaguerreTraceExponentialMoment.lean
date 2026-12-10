module

public import LaguerreEvolution.Internal.LaguerreTraceMomentLimit
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Source Step 2 exponential integrability from the actual factorial trace
moment bounds. The proof sums the exponential series and applies Fatou;
no exponential moment or expectation estimate is supplied as an input. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

lemma exponential_integrable_of_factorial_moments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (S : Ω → ℝ) (hS : ∀ᵐ ω ∂P,0 ≤ S ω)
    (A : ℝ) (hA : 0 ≤ A)
    (hpow : ∀ k,Integrable (fun ω => S ω^k) P ∧
      (∫ ω,S ω^k ∂P) ≤ (k.factorial : ℝ)*A^k)
    (ε : ℝ) (hε : 0 ≤ ε) (hεA : ε*A < 1) :
    Integrable (fun ω => Real.exp (ε*S ω)) P ∧
      (∫ ω,Real.exp (ε*S ω) ∂P) ≤ 1/(1-ε*A) := by
  let q := ε*A
  have hq : 0 ≤ q := mul_nonneg hε hA
  have hqnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg hq]; exact hεA
  have hgeo := hasSum_geometric_of_norm_lt_one hqnorm
  let G := fun (N : ℕ) ω => ∑ k ∈ Finset.range N,(ε*S ω)^k/(k.factorial : ℝ)
  have hterm (k : ℕ) : (fun ω => (ε*S ω)^k/(k.factorial : ℝ))=
      (fun ω => (ε^k/(k.factorial : ℝ))*S ω^k) := by
    funext ω
    rw [mul_pow]
    ring
  have hGi (N : ℕ) : Integrable (G N) P :=
    integrable_finsetSum _ fun k _ => by rw [hterm]; exact (hpow k).1.const_mul _
  have hGn (N : ℕ) : ∀ᵐ ω ∂P,0 ≤ G N ω := hS.mono fun ω hs =>
    Finset.sum_nonneg fun k _ => div_nonneg (pow_nonneg (mul_nonneg hε hs) _) (Nat.cast_nonneg _)
  have hlim : ∀ᵐ ω ∂P,Tendsto (fun N => G N ω) atTop (𝓝 (Real.exp (ε*S ω))) :=
    Filter.Eventually.of_forall fun ω => by
      have hh := (NormedSpace.expSeries_div_hasSum_exp (ε*S ω)).tendsto_sum_nat
      simpa only [G,Real.exp_eq_exp_ℝ] using hh
  have hT (k : ℕ) : (∫ ω,(ε*S ω)^k/(k.factorial : ℝ) ∂P) ≤ q^k := by
    rw [hterm,integral_const_mul]
    calc
      _ ≤ (ε^k/(k.factorial : ℝ))*((k.factorial : ℝ)*A^k) :=
        mul_le_mul_of_nonneg_left (hpow k).2 (by positivity)
      _ = q^k := by
        dsimp only [q]
        rw [mul_pow]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hbound (N : ℕ) : (∫ ω,G N ω ∂P) ≤ 1/(1-ε*A) := by
    rw [show G N=(fun ω => ∑ k ∈ Finset.range N,(ε*S ω)^k/(k.factorial : ℝ)) from rfl,
      integral_finsetSum _ (fun k _ => by rw [hterm]; exact (hpow k).1.const_mul _)]
    calc
      _ ≤ ∑ k ∈ Finset.range N,q^k := Finset.sum_le_sum fun k _ => hT k
      _ ≤ ∑' k : ℕ,q^k := hgeo.summable.sum_le_tsum _ (fun k _ => pow_nonneg hq k)
      _ = _ := by simpa only [one_div,q] using hgeo.tsum_eq
  exact nonnegative_ae_limit_integral_bound G _ hGi hGn
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) hlim
    (1/(1-ε*A)) (by positivity) hbound

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_trace_exponential_moment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P,∀ t i,0 ≤ X t ω i)
    (hXI : ∀ i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip R (X t ω i))) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)

    (S₀ : ℝ) (hinit : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω)=S₀)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 ≤ ε)
    (hεT : ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ)) < 1) :
    Integrable (fun ω => Real.exp (ε*laguerreTrace n (X T ω))) P ∧
      (∫ ω,Real.exp (ε*laguerreTrace n (X T ω)) ∂P) ≤
        1/(1-ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ))) := by
  have hS₀ : 0 ≤ S₀ := by
    obtain ⟨ω,hx,hi⟩ := (hX.and hinit).exists
    rw [← hi]
    exact laguerreTrace_nonneg n _ (hx 0)
  apply exponential_integrable_of_factorial_moments (fun ω => laguerreTrace n (X T ω))
    (hX.mono fun _ hx => laguerreTrace_nonneg n _ (hx T))
    (S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ)) (by
      have hC := laguerreTraceDimension_nonneg n d θ hd hθ
      positivity) _ ε hε hεT
  intro k
  exact laguerre_cutoff_trace_moment_bound n d θ R δ hR hδ hd hθ k
    B hB ℱ hBa hind hcross hjoint X hXa hXc hX hXI S₀ hinit T

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_family_limit_trace_exponential_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (R δ : ℕ → ℝ) (hR : ∀ j,0 ≤ R j) (hδ : ∀ j,0 < δ j)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i,StronglyAdapted ℱ (B i))
    (hind : ∀ i s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (hXa : ∀ j,StronglyAdapted ℱ (X j))
    (hXc : ∀ j,∀ᵐ ω ∂P,Continuous (fun t => X j t ω))
    (hX : ∀ j,∀ᵐ ω ∂P,∀ t i,0 ≤ X j t ω i)
    (hXI : ∀ j i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (laguerreClip (R j) (X j t ω i))) S ∧
      (fun ω => X j S ω i-X j 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ (R j) (δ j) (X j r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (S₀ : ℝ) (hinit : ∀ j,∀ᵐ ω ∂P,laguerreTrace n (X j 0 ω)=S₀)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0)
    (hlim : ∀ᵐ ω ∂P,Tendsto (fun j => X j T ω) atTop (𝓝 (Y T ω)))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hεT : ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ)) < 1) :
    Integrable (fun ω => Real.exp (ε*laguerreTrace n (Y T ω))) P ∧
      (∫ ω,Real.exp (ε*laguerreTrace n (Y T ω)) ∂P) ≤
        1/(1-ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ))) := by
  have he (j : ℕ) := laguerre_cutoff_trace_exponential_moment n d θ (R j) (δ j) (hR j) (hδ j) hd hθ
    B hB ℱ hBa hind hcross hjoint (X j) (hXa j) (hXc j) (hX j) (hXI j) S₀ (hinit j) T ε hε hεT
  have hcont : Continuous (fun z : Fin n → ℝ => Real.exp (ε*laguerreTrace n z)) :=
    Real.continuous_exp.comp (continuous_const.mul (laguerreTrace_continuous n))
  apply nonnegative_ae_limit_integral_bound
    (fun j ω => Real.exp (ε*laguerreTrace n (X j T ω))) _ (fun j => (he j).1)
    (fun _ => Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (hlim.mono fun ω hl => (hcont.tendsto (Y T ω)).comp hl)
    (1/(1-ε*(S₀+(laguerreTraceDimension n d θ+2)*(T : ℝ)))) (by positivity)
  exact fun j => (he j).2

end LaguerreGeneral.Internal
