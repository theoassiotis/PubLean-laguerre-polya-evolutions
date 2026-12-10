module

public import LaguerreEvolution.Internal.LaguerreTraceMomentRecursion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A factorial envelope derived from the actual squared-Bessel-type trace
moment recursion. The constants are uniform in every stopping threshold. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

lemma trace_moment_factorial_envelope (S₀ C : ℝ) (hS₀ : 0 ≤ S₀) (hC : 0 ≤ C)
    (T : ℝ≥0) (e : ℕ → ℝ≥0 → ℝ) (hc : ∀ k,Continuous (e k))
    (hzero : ∀ t ≤ T,e 0 t ≤ 1)
    (hrec : ∀ k t,t ≤ T → e (k+1) t ≤ S₀^(k+1)+
      ((k+1 : ℝ)*(C+2*k))*∫ r in Ioc (0 : ℝ) (t : ℝ),e k r.toNNReal) :
    ∀ k t,t ≤ T → e k t ≤ (k.factorial : ℝ)*(S₀+(C+2)*(t : ℝ))^k := by
  let B := C+2
  have hB : 0 ≤ B := by dsimp only [B]; linarith only [hC]
  intro k
  induction k with
  | zero =>
    intro t ht
    simpa only [Nat.factorial_zero,Nat.cast_one,pow_zero,mul_one] using hzero t ht
  | succ k ih =>
    intro t ht
    let α := (k+1 : ℝ)*(C+2*k)
    let A := fun r : ℝ => S₀+B*r
    let F := fun r : ℝ => ((k+1).factorial : ℝ)*(A r)^(k+1)
    let D := fun r : ℝ => ((k+1).factorial : ℝ)*(k+1 : ℝ)*B*(A r)^k
    have hα : 0 ≤ α := by dsimp only [α]; positivity
    have he : IntegrableOn (fun r : ℝ => e k r.toNNReal) (Ioc (0 : ℝ) (t : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
        (((hc k).comp continuous_real_toNNReal).intervalIntegrable 0 t)
    have hpoly : Continuous (fun r : ℝ => (k.factorial : ℝ)*(A r)^k) := by dsimp only [A]; fun_prop
    have hp := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) t.coe_nonneg).mp (hpoly.intervalIntegrable 0 t)
    have hie : (∫ r in Ioc (0 : ℝ) (t : ℝ),e k r.toNNReal) ≤
        ∫ r in Ioc (0 : ℝ) (t : ℝ),(k.factorial : ℝ)*(A r)^k := by
      apply integral_mono_ae he hp
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hh := ih r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)
      simpa only [Real.coe_toNNReal _ hr.1.le,B,A] using hh
    have hFD (r : ℝ) : HasDerivAt F (D r) r := by
      have hh := (((hasDerivAt_const r S₀).add ((hasDerivAt_id r).const_mul B)).pow (k+1)).const_mul ((k+1).factorial : ℝ)
      convert hh using 1
      · rfl
      · simp only [D,A,Pi.add_apply,id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,zero_add,mul_one]
        ring
    have hDc : Continuous D := by dsimp only [D,A]; fun_prop
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hFD r) (hDc.intervalIntegrable 0 (t : ℝ))
    rw [intervalIntegral.integral_of_le t.coe_nonneg] at hFTC
    have hcoef : α*(k.factorial : ℝ) ≤ ((k+1).factorial : ℝ)*(k+1 : ℝ)*B := by
      have hh : C+2*k ≤ (k+1 : ℝ)*B := by
        dsimp only [B]
        nlinarith only [hC,Nat.cast_nonneg (α := ℝ) k]
      have hm := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ ((k+1).factorial : ℝ) by positivity)
      simpa only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,α,mul_assoc,mul_comm,mul_left_comm] using hm
    have hid : α*(∫ r in Ioc (0 : ℝ) (t : ℝ),(k.factorial : ℝ)*(A r)^k) ≤ F t-F 0 := by
      rw [← integral_const_mul,← hFTC]
      apply integral_mono_ae (hp.const_mul α)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp (hDc.intervalIntegrable 0 t))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hAr : 0 ≤ A r := add_nonneg hS₀ (mul_nonneg hB hr.1.le)
      calc
        _ = (α*(k.factorial : ℝ))*(A r)^k := by ring
        _ ≤ (((k+1).factorial : ℝ)*(k+1 : ℝ)*B)*(A r)^k :=
          mul_le_mul_of_nonneg_right hcoef (pow_nonneg hAr k)
        _ = D r := rfl
    have hfact : (1 : ℝ) ≤ ((k+1).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (k+1))
    have hstart : S₀^(k+1) ≤ F 0 := by
      have hh := mul_le_mul_of_nonneg_right hfact (pow_nonneg hS₀ (k+1))
      simpa only [F,A,mul_zero,add_zero,one_mul] using hh
    have hr := hrec k t ht
    have hi := mul_le_mul_of_nonneg_left hie hα
    change e (k+1) t ≤ ((k+1).factorial : ℝ)*(S₀+(C+2)*(t : ℝ))^(k+1)
    have hFt : F t=((k+1).factorial : ℝ)*(S₀+(C+2)*(t : ℝ))^(k+1) := rfl
    linarith only [hr,hi,hid,hstart,hFt]

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_cutoff_stopped_moment_factorial_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ R δ W : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hW : 0 ≤ W) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (k : ℕ)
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

    (S₀ : ℝ) (hinit : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω)=S₀) (h₀W : S₀ ≤ W)
    (T t : ℝ≥0) (ht : t ≤ T) :
    let ρ := boundedClosedExitTime (fun s ω => W-laguerreTrace n (X s ω)) T
    (∫ ω,(laguerreTrace n (X (min t (ρ ω)) ω))^k ∂P) ≤
      (k.factorial : ℝ)*(S₀+(laguerreTraceDimension n d θ+2)*(t : ℝ))^k := by
  dsimp only
  let ρ := boundedClosedExitTime (fun s ω => W-laguerreTrace n (X s ω)) T
  let e := fun j s => ∫ ω,(laguerreTrace n (X (min s (ρ ω)) ω))^j ∂P
  have hS₀ : 0 ≤ S₀ := by
    obtain ⟨ω,hx,hi⟩ := (hX.and hinit).exists
    rw [← hi]
    exact laguerreTrace_nonneg n _ (hx 0)
  have h0 : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω) ≤ W := hinit.mono fun _ hi => hi ▸ h₀W
  have hec (j : ℕ) : Continuous (e j) :=
    (laguerre_trace_stopped_moment_expectation n W hW ℱ X hXa hXc hX h0 T j).2.1
  have he0 (s : ℝ≥0) (_hs : s ≤ T) : e 0 s ≤ 1 := by simp only [e,pow_zero,integral_const,probReal_univ,one_smul,le_refl]
  have her (j : ℕ) (s : ℝ≥0) (hs : s ≤ T) : e (j+1) s ≤ S₀^(j+1)+
      ((j+1 : ℝ)*(laguerreTraceDimension n d θ+2*j))*∫ r in Ioc (0 : ℝ) (s : ℝ),e j r.toNNReal :=
    laguerre_cutoff_stopped_moment_recursion n d θ R δ W hR hδ hW hd hθ j
      B hB ℱ hBa hind hcross hjoint X hXa hXc hX hXI S₀ hinit h₀W T s hs
  exact trace_moment_factorial_envelope S₀ (laguerreTraceDimension n d θ) hS₀
    (laguerreTraceDimension_nonneg n d θ hd hθ) T e hec he0 her k t ht

end LaguerreGeneral.Internal
