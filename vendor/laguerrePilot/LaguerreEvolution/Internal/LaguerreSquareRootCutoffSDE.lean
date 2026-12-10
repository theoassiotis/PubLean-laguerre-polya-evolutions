module

public import LaguerreEvolution.Internal.LaguerreSquareRootLimitPassage
public import LaguerreEvolution.Internal.FastRegularizedLaguerreFamily
public import LaguerreEvolution.Internal.LaguerreGeometricIncrements
public import LaguerreEvolution.Internal.VectorPicardGlobalLimit
import Mathlib.Tactic

/-! Actual Laguerre square-root SDEs at a fixed positive drift cutoff, constructed
from original initial data. The singular drift has not yet been recovered. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_laguerre_square_root_cutoff_sde
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (d θ R δ : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hR : 0 ≤ R) (hδ : 0 < δ)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ2 : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (hξnonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ ξ ω i) :
    ∃ Y J : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ i t, MemLp (fun ω => Y t ω i) 2 P) ∧ (Y 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i) ∧
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => laguerreItoDiffusion (laguerreClip R (Y t ω i))) S ∧
          (fun ω => J S ω i)=ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => J 0 ω i)=ᵐ[P] fun _ => 0) ∧
        (∀ S, (∫ ω,J S ω i ∂P)=0) ∧
        ∀ S, (∫ ω,J S ω i^2 ∂P) ≤ (2 * Real.sqrt R)^2 * S) ∧
      (∀ᵐ ω ∂P, ∀ S i, Y S ω i=ξ ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)+J S ω i) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreItoDiffusion (laguerreClip R (Y t ω i))) S ∧
        (fun ω => Y S ω i-Y 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ᵐ ω ∂P, ∀ i (S : ℝ≥0), IntegrableOn
        (fun r : ℝ => laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)
        (Ioc (0 : ℝ) (S : ℝ))) ∧
      ∀ i S, (∫ ω,(Y S ω i-ξ ω i)^2 ∂P) ≤
        2*(2 * |θ| * (|d| / 2 + 2 * n * R ^ 2 / δ ^ 2))^2*(S : ℝ)^2+2*(2 * Real.sqrt R)^2*S := by
  obtain ⟨ε,X,hspec,hεlim,hdata,hL1,htime,hnoise⟩ := exists_fast_regularized_laguerre_family
    n B hB ℱ hBa hind d θ R δ hd hθ hR hδ ξ hξa hξ2 hξnonneg
  choose N _hNa hNm hNc hN2 _hNH _hN0 _hNmean hEq hNe using hnoise
  let L : ℝ := 2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hinc := laguerre_fast_family_uniform_increments ℱ n
    (laguerreDriftRegularization n d θ R δ) L hL
    (laguerreDriftRegularization_lipschitz n d θ R δ hR hδ)
    X (fun k => (hdata k).2.1) hL1 htime N hNm hNc hN2 hEq hNe
  let Y := vectorPicardGlobalLimit X
  have hYa : StronglyAdapted ℱ Y := vectorPicardGlobalLimit_stronglyAdapted ℱ n X (fun k => (hdata k).1)
  have hcommon := vectorPicardGlobalLimit_common_paths n X (fun k => (hdata k).2.1) hinc
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hcommon.mono fun _ h => h.1
  have hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)) :=
    hcommon.mono fun _ h => h.2
  have hY0 : Y 0 =ᵐ[P] ξ := vectorPicardGlobalLimit_initial n X ξ
    (fun k => (hdata k).2.2.1) hlim
  have hYnonneg : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i := by
    filter_upwards [hlim,ae_all_iff.mpr (fun k => (hdata k).2.2.2.1)] with ω hl hn t i
    exact isClosed_Ici.mem_of_tendsto (((continuous_apply i).tendsto _).comp (hl t))
      (Eventually.of_forall fun k => hn k t i)
  let Cσ : ℝ≥0 := ⟨2 * Real.sqrt R, by positivity⟩
  have hCσ : (Cσ : ℝ) = 2 * Real.sqrt R := rfl
  have hbc (i : Fin n) : Continuous (fun z => laguerreDriftRegularization n d θ R δ z i) :=
    (continuous_apply i).comp (laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).continuous
  let K := fun (i : Fin n) t ω => laguerreItoDiffusion (laguerreClip R (Y t ω i))
  have hKa (i) : StronglyAdapted ℱ (K i) := fun t =>
    (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp_stronglyMeasurable
      ((continuous_apply i).comp_stronglyMeasurable (hYa t))
  have hKc (i) : ∀ᵐ ω ∂P, Continuous (fun t => K i t ω) :=
    hYc.mono fun _ h => (laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp ((continuous_apply i).comp h)
  have hKb (i) : ∀ᵐ ω ∂P, ∀ t, ‖K i t ω‖ ≤ (Cσ : ℝ) :=
    Eventually.of_forall fun ω t => laguerreItoDiffusion_clipped_bound R hR (Y t ω i)
  have hex (i) := exists_global_bounded_ito_terminal (hB i) ℱ (hBa i) (hind i)
    (K i) (hKa i) (hKc i) Cσ (hKb i)
  choose I hIa hIm hIc hI2 hIH using hex
  let J := fun t ω i => I i t ω
  have hJa : StronglyAdapted ℱ J := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    exact Measurable.of_eval (fun i => (hIa i t).measurable)
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) := by
    filter_upwards [ae_all_iff.mpr hIc] with ω hc
    exact continuous_pi fun i => hc i
  have hRI (i : Fin n) (S : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand (K i) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)
        =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    obtain ⟨H,hH,_hI⟩ := hIH i S
    exact ⟨H,hH,laguerre_square_root_limit_fixed_time_residual (hB i).toIsPreBrownianReal
      ℱ (hBa i) (hind i) n d θ R δ hR hδ i ε (fun k => (hspec k).1.le) hεlim X Y
      (fun k => (hdata k).2.1) hlim S (fun k => (hdata k).2.2.2.2 i S) H hH⟩
  have hrec (i : Fin n) : ∀ᵐ ω ∂P, ∀ S, Y S ω i=ξ ω i+
      (∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)+I i S ω := by
    apply continuous_coupled_global_sde_of_fixed_time n
      (fun z => laguerreDriftRegularization n d θ R δ z i)
      (hbc i) i
      (fun ω => ξ ω i) Y (I i) hYc (hIc i)
    intro S
    obtain ⟨G,hG,hI⟩ := hIH i S
    have hR := laguerre_square_root_limit_fixed_time_residual (hB i).toIsPreBrownianReal
      ℱ (hBa i) (hind i) n d θ R δ hR hδ i ε (fun k => (hspec k).1.le) hεlim X Y
      (fun k => (hdata k).2.1) hlim S (fun k => (hdata k).2.2.2.2 i S) G hG
    filter_upwards [hR,hI,hY0] with ω hr hi hy
    have hyi := congrFun hy i
    linarith only [hr,hi,hyi]
  have hI0 (i) : I i 0=ᵐ[P] fun _ => 0 := by
    obtain ⟨H,hH,hI⟩ := hIH i 0
    exact hI.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (K i) H hH)
  have hmean (i) (S : ℝ≥0) : (∫ ω,I i S ω ∂P)=0 := by
    have hm := (hIm i).setIntegral_eq (show (0 : ℝ≥0) ≤ S from bot_le) (s:=univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae (hI0 i)).trans (integral_zero Ω ℝ))
  have henergy (i) (S : ℝ≥0) : (∫ ω,I i S ω^2 ∂P) ≤ (2 * Real.sqrt R)^2 * S := by
    obtain ⟨H,hH,hI⟩ := hIH i S
    rw [integral_congr_ae (hI.mono fun _ h => congrArg (fun z : ℝ => z^2) h)]
    simpa only [hCσ] using
      bounded_cutoff_terminal_energy_le (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
        (K i) Cσ S (hKb i) H hH
  have hcoord (i) : Martingale (fun t ω => J t ω i) ℱ P ∧
      (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
      (∀ S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand (K i) S ∧
        (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ((fun ω => J 0 ω i)=ᵐ[P] fun _ => 0) ∧
      (∀ S, (∫ ω,J S ω i ∂P)=0) ∧ ∀ S, (∫ ω,J S ω i^2 ∂P) ≤ (2 * Real.sqrt R)^2 * S :=
    ⟨hIm i,hI2 i,hIH i,hI0 i,hmean i,henergy i⟩
  have hdrift : ∀ᵐ ω ∂P, ∀ i (S : ℝ≥0), IntegrableOn
      (fun r : ℝ => laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)
      (Ioc (0 : ℝ) (S : ℝ)) := by
    filter_upwards [hYc] with ω hc i S
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp
      ((((hbc i).comp hc).comp
        continuous_real_toNNReal).intervalIntegrable 0 S)
  have hcommonEq : ∀ᵐ ω ∂P, ∀ S i, Y S ω i=ξ ω i+
      (∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)+J S ω i := by
    filter_upwards [ae_all_iff.mpr hrec] with ω hr S i
    exact hr i S
  have hY2 (i : Fin n) (S : ℝ≥0) : MemLp (fun ω => Y S ω i) 2 P := by
    let A := fun ω => ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i
    let C := 2 * |θ| * (|d| / 2 + 2 * n * R ^ 2 / δ ^ 2)
    have hAm : AEStronglyMeasurable A P := by
      have hm := ((((continuous_apply i).comp_stronglyMeasurable (hYa S)).mono (ℱ.le S)).aestronglyMeasurable.sub
        ((hξ2 i).aestronglyMeasurable)).sub ((hI2 i S).aestronglyMeasurable)
      apply hm.congr
      filter_upwards [hcommonEq] with ω he
      have h := he S i
      change Y S ω i = ξ ω i + A ω + I i S ω at h
      change Y S ω i - ξ ω i - I i S ω = A ω
      linarith only [h]
    have hAb : ∀ᵐ ω ∂P, ‖A ω‖ ≤ C*S := by
      filter_upwards [hdrift] with ω hd
      calc
        _ ≤ ∫ r in Ioc (0 : ℝ) (S : ℝ), ‖laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _r in Ioc (0 : ℝ) (S : ℝ), C := integral_mono (hd i S).norm (integrable_const _)
          (fun r => laguerreDriftRegularization_bound n d θ R δ hR hδ _ i)
        _ = C*S := by rw [setIntegral_const,Real.volume_real_Ioc_of_le S.coe_nonneg,sub_zero,smul_eq_mul,mul_comm]
    have hA2 : MemLp A 2 P := MemLp.of_bound hAm (C*S) hAb
    have heq : (fun ω => Y S ω i) =ᵐ[P] (fun ω => ξ ω i + A ω + I i S ω) := by
      filter_upwards [hcommonEq] with ω he
      exact he S i
    exact (memLp_congr_ae heq).mpr ((hξ2 i).add hA2 |>.add (hI2 i S))
  refine ⟨Y,J,hYa,hYc,hY2,hY0,hYnonneg,hJa,hJc,hcoord,hcommonEq,hRI,hdrift,?_⟩
  intro i S
  let C := 2 * |θ| * (|d| / 2 + 2 * n * R ^ 2 / δ ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hprim : ∀ᵐ ω ∂P,
      ‖∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i‖ ≤ C*S := by
    filter_upwards [hdrift] with ω hd
    calc
      _ ≤ ∫ r in Ioc (0 : ℝ) (S : ℝ),‖laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _r in Ioc (0 : ℝ) (S : ℝ),C := integral_mono (hd i S).norm (integrable_const _)
        (fun r => laguerreDriftRegularization_bound n d θ R δ hR hδ _ i)
      _ = C*S := by
        rw [setIntegral_const,Real.volume_real_Ioc_of_le S.coe_nonneg,sub_zero,smul_eq_mul,mul_comm]
  have hpoint : ∀ᵐ ω ∂P, (Y S ω i-ξ ω i)^2 ≤ 2*C^2*(S : ℝ)^2+2*(I i S ω)^2 := by
    filter_upwards [hcommonEq,hprim] with ω he hp
    have h := he S i
    change Y S ω i=ξ ω i+
      (∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)+I i S ω at h
    have hs := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC S.coe_nonneg) |>.mpr hp
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at hs
    change (Y S ω i-ξ ω i)^2 ≤ _
    rw [h]
    nlinarith only [hs,sq_nonneg
      ((∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)-I i S ω)]
  have hboundi : Integrable (fun ω => 2*C^2*(S : ℝ)^2+2*(I i S ω)^2) P :=
    (integrable_const _).add (((memLp_two_iff_integrable_sq (hI2 i S).aestronglyMeasurable).mp
      (hI2 i S)).const_mul 2)
  calc
    _ ≤ ∫ ω,2*C^2*(S : ℝ)^2+2*(I i S ω)^2 ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hboundi hpoint
    _ = 2*C^2*(S : ℝ)^2+2*(∫ ω,(I i S ω)^2 ∂P) := by
      rw [integral_add (integrable_const _) (((memLp_two_iff_integrable_sq
        (hI2 i S).aestronglyMeasurable).mp (hI2 i S)).const_mul 2),integral_const,integral_const_mul]
      simp only [probReal_univ,one_smul]
    _ ≤ _ := by dsimp only [C]; linarith only [henergy i S]

end LaguerreGeneral.Internal
