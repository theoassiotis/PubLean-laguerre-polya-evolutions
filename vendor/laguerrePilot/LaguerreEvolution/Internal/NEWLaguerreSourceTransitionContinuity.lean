module

public import LaguerreEvolution.Internal.LaguerreSourceTransitionFamily
public import LaguerreEvolution.Internal.FULLWeakStartLaguerreSourceSDE
public import LaguerreEvolution.Internal.LaguerreSourceL1PathControl
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-! Actual unbounded Laguerre source laws form a jointly continuous probability
family. Spatial continuity uses synchronous L1 contraction; temporal continuity
uses the actual continuous paths and bounded-test dominated convergence. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology BoundedContinuousFunction
namespace LaguerreGeneral.Internal
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma nonempty_laguerreSourceSolution (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedNonnegativeChamber n) : Nonempty (LaguerreSourceSolution D d θ x) := by
  obtain ⟨Y,J,h0,ha,hc,ho,_hs,_hJa,_hJc,_hJI,hdr,_he,hI,hsep,hExp⟩ :=
    exists_weak_start_laguerre_source_sde n D.B D.brownian D.filtration D.adapted
      D.independent D.cross D.joint d θ hd hθ x.val x.property.1 x.property.2
  exact ⟨⟨Y,h0,ha,hc,ho,hdr,hI,hsep,hExp⟩⟩

noncomputable def selectedLaguerreSourceSolution (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedNonnegativeChamber n) : LaguerreSourceSolution D d θ x :=
  Classical.choice (nonempty_laguerreSourceSolution D d θ hd hθ x)

namespace LaguerreSourceSolution
variable {D : SourceBrownianBasis n Ω P} {d θ : ℝ}
    {x y : orderedNonnegativeChamber n}

lemma synchronous_l1_contraction (S : LaguerreSourceSolution D d θ x)
    (R : LaguerreSourceSolution D d θ y) (hθ : 0 ≤ θ) (T : ℝ≥0) :
    Integrable (fun ω => ∑ i,|S.Y T ω i-R.Y T ω i|) P ∧
      (∫ ω,∑ i,|S.Y T ω i-R.Y T ω i| ∂P) ≤ ∑ i,|x.val i-y.val i| := by
  have he : (fun ω => ∑ i,|S.Y 0 ω i-R.Y 0 ω i|) =ᵐ[P]
      (fun _ => ∑ i,|x.val i-y.val i|) := by
    filter_upwards [S.initial,R.initial] with ω hs hr
    rw [hs,hr]
  have h0 : Integrable (fun ω => ∑ i,|S.Y 0 ω i-R.Y 0 ω i|) P :=
    (integrable_const _).congr he.symm
  have h := laguerre_synchronous_l1_contraction n d θ hθ D.B D.brownian D.filtration
    D.adapted D.independent S.Y R.Y S.adapted R.adapted S.continuous R.continuous
    (S.ordered.mono fun _ h t => (h t).2) (R.ordered.mono fun _ h t => (h t).2)
    (S.ordered.mono fun _ h t => (h t).1) (R.ordered.mono fun _ h t => (h t).1)
    S.separated_ae R.separated_ae S.drift_integrable R.drift_integrable
    S.residual_integral R.residual_integral h0 T
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [integral_congr_ae he]
  simp

lemma law_integral_boundedContinuousFunction (S : LaguerreSourceSolution D d θ x)
    (T : ℝ≥0) (f : orderedNonnegativeChamber n →ᵇ ℝ) :
    (∫ z,f z ∂(S.law T : Measure (orderedNonnegativeChamber n))) =
      ∫ ω,f (S.orderedMarginalRV T ω) ∂P := by
  rw [S.law_eq_map_orderedMarginalRV]
  exact integral_map (S.measurable_orderedMarginalRV T).aemeasurable
    f.continuous.aestronglyMeasurable

lemma law_integral_lipschitz_sub_le (S : LaguerreSourceSolution D d θ x)
    (R : LaguerreSourceSolution D d θ y) (hθ : 0 ≤ θ) (T : ℝ≥0)
    (f : orderedNonnegativeChamber n →ᵇ ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    ‖(∫ z,f z ∂(S.law T : Measure (orderedNonnegativeChamber n)))-
      (∫ z,f z ∂(R.law T : Measure (orderedNonnegativeChamber n)))‖ ≤
      (L : ℝ)*(∑ i,|x.val i-y.val i|) := by
  rw [S.law_integral_boundedContinuousFunction,R.law_integral_boundedContinuousFunction]
  have hSi : Integrable (fun ω => f (S.orderedMarginalRV T ω)) P :=
    (f.integrable _).comp_measurable (S.measurable_orderedMarginalRV T)
  have hRi : Integrable (fun ω => f (R.orderedMarginalRV T ω)) P :=
    (f.integrable _).comp_measurable (R.measurable_orderedMarginalRV T)
  rw [← integral_sub hSi hRi]
  have hcon := S.synchronous_l1_contraction R hθ T
  have hb : ∀ᵐ ω ∂P, ‖f (S.orderedMarginalRV T ω)-f (R.orderedMarginalRV T ω)‖ ≤
      (L : ℝ)*(∑ i,|S.Y T ω i-R.Y T ω i|) := by
    filter_upwards [S.orderedMarginalRV_ae_eq T,R.orderedMarginalRV_ae_eq T] with ω hs hr
    have hn : dist (S.orderedMarginalRV T ω) (R.orderedMarginalRV T ω) ≤
        ∑ i,|S.Y T ω i-R.Y T ω i| := by
      rw [Subtype.dist_eq,dist_eq_norm,hs,hr]
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
      intro i
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using
        Finset.single_le_sum (f := fun i => |S.Y T ω i-R.Y T ω i|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hn L.coe_nonneg)
  calc
    _ ≤ ∫ ω,(L : ℝ)*(∑ i,|S.Y T ω i-R.Y T ω i|) ∂P :=
      norm_integral_le_of_norm_le (hcon.1.const_mul _) hb
    _ = (L : ℝ)*(∫ ω,∑ i,|S.Y T ω i-R.Y T ω i| ∂P) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcon.2 L.coe_nonneg

lemma tendsto_law_integral_boundedContinuousFunction (S : LaguerreSourceSolution D d θ x)
    (ts : ℕ → ℝ≥0) (T : ℝ≥0) (hts : Tendsto ts atTop (𝓝 T))
    (f : orderedNonnegativeChamber n →ᵇ ℝ) :
    Tendsto (fun k => ∫ z,f z ∂(S.law (ts k) : Measure (orderedNonnegativeChamber n)))
      atTop (𝓝 (∫ z,f z ∂(S.law T : Measure (orderedNonnegativeChamber n)))) := by
  simp_rw [S.law_integral_boundedContinuousFunction]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro k
    exact f.continuous.aestronglyMeasurable.comp_measurable (S.measurable_orderedMarginalRV (ts k))
  · exact integrable_const _
  · intro k
    exact Eventually.of_forall fun ω => f.norm_coe_le_norm _
  · filter_upwards [S.continuous,ae_all_iff.mpr (fun k => S.orderedMarginalRV_ae_eq (ts k)),
      S.orderedMarginalRV_ae_eq T] with ω hc hs hr
    apply f.continuous.tendsto _ |>.comp
    apply tendsto_subtype_rng.mpr
    have hh := hc.tendsto T |>.comp hts
    have hh' := hh.congr' (Eventually.of_forall fun k => (hs k).symm)
    rw [← hr] at hh'
    exact hh'

end LaguerreSourceSolution
/-- The family consists of actual source SDE marginals for every initial state. -/
noncomputable def laguerreSourceTransitionFamily (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedNonnegativeChamber n) : ProbabilityMeasure (orderedNonnegativeChamber n) :=
  (selectedLaguerreSourceSolution D d θ hd hθ x).law T

lemma laguerreSourceTransitionFamily_moment (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedNonnegativeChamber n) (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y, MvPolynomial.eval y.val p.val
      ∂(laguerreSourceTransitionFamily D d θ hd hθ T x : Measure (orderedNonnegativeChamber n))) =
      MvPolynomial.eval x.val
        (degreeLinearFlow n k (laguerreDegreeLinearMap n k d θ) p (T : ℝ)).val :=
  (selectedLaguerreSourceSolution D d θ hd hθ x).law_moment T k p

lemma laguerreSourceTransitionFamily_eq_law (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedNonnegativeChamber n)
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {E : SourceBrownianBasis n Ξ Q} (S : LaguerreSourceSolution E d θ x) :
    laguerreSourceTransitionFamily D d θ hd hθ T x = S.law T :=
  (selectedLaguerreSourceSolution D d θ hd hθ x).law_eq S T

lemma laguerreSourceTransitionFamily_basis_independent
    (D : SourceBrownianBasis n Ω P)
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    (E : SourceBrownianBasis n Ξ Q)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedNonnegativeChamber n) :
    laguerreSourceTransitionFamily D d θ hd hθ T x =
      laguerreSourceTransitionFamily E d θ hd hθ T x :=
  laguerreSourceTransitionFamily_eq_law D d θ hd hθ T x
    (selectedLaguerreSourceSolution E d θ hd hθ x)

lemma laguerreSourceTransitionFamily_zero (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedNonnegativeChamber n) :
    (laguerreSourceTransitionFamily D d θ hd hθ 0 x : Measure (orderedNonnegativeChamber n)) =
      Measure.dirac x :=
  (selectedLaguerreSourceSolution D d θ hd hθ x).law_zero


lemma continuous_laguerreSourceTransitionFamily (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) :
    Continuous (fun z : ℝ≥0 × orderedNonnegativeChamber n =>
      laguerreSourceTransitionFamily D d θ hd hθ z.1 z.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro zs z hz
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hfb hfl
  obtain ⟨L,hL⟩ := hfl
  let f' : orderedNonnegativeChamber n →ᵇ ℝ :=
    { toFun := f, continuous_toFun := hL.continuous, map_bounded' := hfb }
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) hθ
  let S := fun x => selectedLaguerreSourceSolution D d θ hd hθ x
  have htime := (S z.2).tendsto_law_integral_boundedContinuousFunction
    (fun k => (zs k).1) z.1 ((continuous_fst.tendsto z).comp hz) f'
  have hx : Tendsto (fun k => ((zs k).2).val) atTop (𝓝 z.2.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp ((continuous_snd.tendsto z).comp hz)
  have hsum : Tendsto (fun k => ∑ i,|((zs k).2).val i-z.2.val i|) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum Finset.univ fun i _ =>
      ((((continuous_apply i).tendsto z.2.val).comp hx).sub (tendsto_const_nhds (x := z.2.val i))).abs
    simpa only [sub_self,abs_zero,Finset.sum_const_zero,Function.comp_def] using hh
  have hboundlim : Tendsto (fun k => (L : ℝ)*(∑ i,|((zs k).2).val i-z.2.val i|))
      atTop (𝓝 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul hsum
  have hdiff : Tendsto (fun k =>
      (∫ q,f' q ∂((S (zs k).2).law (zs k).1 : Measure (orderedNonnegativeChamber n)))-
      (∫ q,f' q ∂((S z.2).law (zs k).1 : Measure (orderedNonnegativeChamber n)))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun k => norm_nonneg _)
      (fun k => (S (zs k).2).law_integral_lipschitz_sub_le (S z.2) hθ0 (zs k).1 f' L hL)
      hboundlim
  have hh := hdiff.add htime
  simpa [S,laguerreSourceTransitionFamily,f',Function.comp_def] using hh

end LaguerreGeneral.Internal
