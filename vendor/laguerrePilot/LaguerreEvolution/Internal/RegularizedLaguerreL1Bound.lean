module

public import LaguerreEvolution.Internal.RegularizedLaguerreSmoothDifferenceIto
public import LaguerreEvolution.Internal.LaguerreDriftRegularity
public import LaguerreEvolution.Internal.VectorL1Expectation
public import LaguerreEvolution.Internal.IntegralGronwallBound
import Mathlib.Tactic

/-! Actual finite-horizon L¹ comparison of regularized Laguerre SDEs with a fixed
drift cutoff and different noise scales, on the same original Brownian basis. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma regularized_laguerre_vector_l1_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (d θ R δ ε η : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreNoiseRegularization R ε (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreNoiseRegularization R η (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hU : ∀ t, Integrable (fun ω => ∑ i, |X t ω i - Y t ω i|) P)
    (hDU : Continuous (fun t => ∫ ω, ∑ i, |X t ω i - Y t ω i| ∂P) ∧
      ∀ T : ℝ≥0,
        Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) P ∧
        (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) ∂P) =
          ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i| ∂P)) :
    let L : ℝ := 2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4)
    ∀ (m : ℕ) (T t : ℝ≥0), t ≤ T →
      (∫ ω,∑ i,|X t ω i-Y t ω i| ∂P) ≤
        ((∫ ω,∑ i,|X 0 ω i-Y 0 ω i| ∂P)+n/(m+1 : ℝ)+
          n*(12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m)*T)*Real.exp (n*L*t) := by
  dsimp only
  let L : ℝ := 2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let K : ℝ≥0 := Real.toNNReal L
  have hK : (K : ℝ)=L := Real.coe_toNNReal _ hL
  have hrow (i : Fin n) : LipschitzWith K (fun z => laguerreDriftRegularization n d θ R δ z i) :=
by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (dist_le_pi_dist _ _ i).trans
      ((laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).dist_le_mul x y)
  let U := fun t ω => ∑ i,|X t ω i-Y t ω i|
  let D := fun t => ∫ ω,U t ω ∂P
  have hUc := vector_l1_distance_continuous_paths P n X Y hXc hYc
  have hDn (s : ℝ≥0) : 0 ≤ D s := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdx (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i) volume s t := by
    filter_upwards [hXc] with ω hx s t
    exact (((hrow i).continuous.comp hx).comp continuous_real_toNNReal).intervalIntegrable s t
  have hdy (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i) volume s t := by
    filter_upwards [hYc] with ω hy s t
    exact (((hrow i).continuous.comp hy).comp continuous_real_toNNReal).intervalIntegrable s t
  intro m T t ht
  let E := 12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (dyadicAbsoluteCurvatureCap_nonneg m))
  choose I _hIa hIm _hIc _hI2 _hIH hmean hpath using fun i =>
    regularized_laguerre_absolute_difference_bound (hB i) ℱ (hBa i) (hind i) R hR ε η hε hη
      (fun s ω => X s ω i) (fun s ω => Y s ω i)
      (fun s ω => laguerreDriftRegularization n d θ R δ (X s ω) i)
      (fun s ω => laguerreDriftRegularization n d θ R δ (Y s ω) i)
      (fun s => (continuous_apply i).comp_stronglyMeasurable (hXa s))
      (fun s => (continuous_apply i).comp_stronglyMeasurable (hYa s))
      (hXc.mono fun _ h => (continuous_apply i).comp h)
      (hYc.mono fun _ h => (continuous_apply i).comp h) (hdx i) (hdy i) (hXI i) (hYI i) m
  have hvol (s : ℝ≥0) : D s ≤ D 0+n/(m+1 : ℝ)+n*E*s+
      (n*L)*(∫ r in Ioc (0 : ℝ) (s : ℝ),D r.toNNReal) := by
    have hJ : Integrable (fun ω => ∑ i,I i s ω) P :=
      integrable_finsetSum _ fun i _ => (hIm i).integrable s
    have hJmean : (∫ ω,∑ i,I i s ω ∂P)=0 := by
      rw [integral_finsetSum _ (fun i _ => (hIm i).integrable s)]
      simp only [hmean,Finset.sum_const_zero]
    let V := fun ω => ∫ r in Ioc (0 : ℝ) (s : ℝ),U r.toNNReal ω
    have hV : Integrable V P := (hDU.2 s).1
    have hp : ∀ᵐ ω ∂P, U s ω ≤ U 0 ω+(∑ i,I i s ω)+(n*L)*V ω+(n*E*s+n/(m+1 : ℝ)) := by
      filter_upwards [ae_all_iff.mpr hpath,hXc,hYc,hUc] with ω hi hx hy hu
      have hiU : IntegrableOn (fun r : ℝ => U r.toNNReal ω) (Ioc (0 : ℝ) (s : ℝ)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ:=volume) s.coe_nonneg).mp
          ((hu.comp continuous_real_toNNReal).intervalIntegrable 0 s)
      have hiDrift (i : Fin n) :
          (∫ r in Ioc (0 : ℝ) (s : ℝ),|laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i-
            laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i|) ≤ L*V ω := by
        have hc := ((((hrow i).continuous.comp hx).sub ((hrow i).continuous.comp hy)).abs).comp continuous_real_toNNReal
        have hd := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ:=volume) s.coe_nonneg).mp (hc.intervalIntegrable 0 s)
        rw [← integral_const_mul]
        apply integral_mono hd (hiU.const_mul L)
        intro r
        have hb := (hrow i).dist_le_mul (X r.toNNReal ω) (Y r.toNNReal ω)
        rw [Real.dist_eq,hK] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (finite_pi_dist_le_l1 n _ _) hL)
      have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i s)
      have hd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hiDrift i)
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs hd
      let W := ∑ i, ∫ r in Ioc (0 : ℝ) (s : ℝ),
        |laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i-
          laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i|
      change U s ω ≤ U 0 ω+(∑ i,I i s ω)+W+n*(E*s)+n*(1/(m+1 : ℝ)) at hs
      change W ≤ n*(L*V ω) at hd
      calc
        _ ≤ U 0 ω+(∑ i,I i s ω)+W+n*(E*s)+n*(1/(m+1 : ℝ)) := hs
        _ ≤ U 0 ω+(∑ i,I i s ω)+n*(L*V ω)+n*(E*s)+n*(1/(m+1 : ℝ)) := by linarith only [hd]
        _ = _ := by ring
    have h01 : Integrable (fun ω => U 0 ω+∑ i,I i s ω) P := (hU 0).add hJ
    have h012 : Integrable (fun ω => U 0 ω+(∑ i,I i s ω)+(n*L)*V ω) P :=
      h01.add (hV.const_mul (n*L))
    have he := integral_mono_ae (hU s) (h012.add (integrable_const (n*E*s+n/(m+1 : ℝ)))) hp
    simp only [Pi.add_apply] at he
    rw [integral_add h012 (integrable_const _),integral_add h01 (hV.const_mul _),
      integral_add (hU 0) hJ,integral_const_mul,hJmean,(hDU.2 s).2,integral_const] at he
    simp only [add_zero,probReal_univ,one_smul] at he
    change D s ≤ _ at he
    linarith only [he]
  let A := D 0+n/(m+1 : ℝ)+n*E*T
  have hA : 0 ≤ A := by exact add_nonneg (add_nonneg (hDn 0) (by positivity)) (by positivity)
  have hgr := continuous_volterra_le_exp (fun r : ℝ => D r.toNNReal)
    (hDU.1.comp continuous_real_toNNReal) A (n*L) T hA (by positivity)
    (fun r _ => hDn r.toNNReal)
    (by
      intro r hr
      have h := hvol r.toNNReal
      have he : (r.toNNReal : ℝ)=r := Real.coe_toNNReal _ hr.1
      rw [he] at h
      rw [intervalIntegral.integral_of_le hr.1]
      change D r.toNNReal ≤ _
      have hET := mul_le_mul_of_nonneg_left hr.2 (mul_nonneg (Nat.cast_nonneg n) hE)
      dsimp only [A]
      linarith only [h,hET])
  have h := hgr t ⟨t.coe_nonneg,ht⟩
  simpa only [Real.toNNReal_coe,D,U,A,E,L,mul_assoc] using h

end LaguerreGeneral.Internal
