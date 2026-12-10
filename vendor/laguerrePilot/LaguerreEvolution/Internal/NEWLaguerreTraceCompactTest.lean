module

public import LaguerreEvolution.Internal.SymmetricLaguerreGeneratorExtension
public import LaguerreEvolution.Internal.JacobiLogVandermondeGenerator
public import LaguerreEvolution.Internal.LaguerreLogVandermondeGenerator
public import LaguerreEvolution.Internal.CompactVectorBounds
public import LaguerreEvolution.Internal.GeneralLaguerreTestLimit
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! Compact symmetric log tests. The cutoff has a unit of slack beyond the
trace cap, so its complete germs, including contact jets, are the log germs. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
namespace LaguerreGeneral.Internal

noncomputable def laguerreCompactLogTest (n : ℕ) (ℓ R : ℝ) (z : Fin n → ℝ) : ℝ :=
  jacobiSmoothLogVandermonde n ℓ z *
    (1-Real.smoothTransition (laguerreTrace n z-(R+1))) *
      ∏ i, Real.smoothTransition (z i+2)

lemma laguerreCompactLogTest_contDiff (n : ℕ) (ℓ R : ℝ) (hℓ : 0 < ℓ) :
    ContDiff ℝ 2 (laguerreCompactLogTest n ℓ R) := by
  unfold laguerreCompactLogTest
  apply ContDiff.mul
  · apply ContDiff.mul (jacobiSmoothLogVandermonde_contDiff n ℓ hℓ)
    apply ContDiff.sub contDiff_const
    apply Real.smoothTransition.contDiff.comp
    have ht : ContDiff ℝ 2 (laguerreTrace n) := by unfold laguerreTrace; fun_prop
    exact ht.sub contDiff_const
  · apply contDiff_prod
    intro i _
    exact Real.smoothTransition.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).add contDiff_const)

lemma laguerreCompactLogTest_perm (n : ℕ) (ℓ R : ℝ)
    (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    laguerreCompactLogTest n ℓ R (z ∘ σ)=laguerreCompactLogTest n ℓ R z := by
  have ht : laguerreTrace n (z ∘ σ)=laguerreTrace n z := by
    unfold laguerreTrace
    exact Equiv.sum_comp σ z
  have hp : (∏ i, Real.smoothTransition ((z ∘ σ) i+2))=
      ∏ i, Real.smoothTransition (z i+2) := by
    simpa only [Function.comp_apply] using Equiv.prod_comp σ (fun i => Real.smoothTransition (z i+2))
  simp only [laguerreCompactLogTest,ht,hp]
  rw [show jacobiSmoothLogVandermonde n ℓ (z ∘ σ)=jacobiSmoothLogVandermonde n ℓ z from jacobiSmoothLogVandermonde_perm n ℓ z σ]

lemma laguerreCompactLogTest_eventually_eq (n : ℕ) (ℓ R : ℝ)
    (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i) (ht : laguerreTrace n z ≤ R) :
    laguerreCompactLogTest n ℓ R =ᶠ[𝓝 z] jacobiSmoothLogVandermonde n ℓ := by
  have htr : ∀ᶠ y in 𝓝 z, laguerreTrace n y < R+1 :=
    (show Continuous (laguerreTrace n) by unfold laguerreTrace; fun_prop).continuousAt.eventually (gt_mem_nhds (by linarith only [ht]))
  have hcoord : ∀ᶠ y in 𝓝 z, ∀ i, -1 < y i := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually (lt_mem_nhds (show (-1 : ℝ) < z i by linarith only [hz i]))
  filter_upwards [htr,hcoord] with y hy hc
  have hp : (∏ i,Real.smoothTransition (y i+2))=1 := Finset.prod_eq_one fun i _ =>
    Real.smoothTransition.one_of_one_le (by linarith only [hc i])
  simp only [laguerreCompactLogTest,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le),sub_zero,hp,mul_one]

lemma vector_jets_eq_of_eventuallyEq {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    {z : Fin n → ℝ} (h : f =ᶠ[𝓝 z] g) :
    (∀ i,vectorPartial f i z=vectorPartial g i z) ∧
      ∀ i j,vectorSecondPartial f i j z=vectorSecondPartial g i j z := by
  constructor
  · intro i; exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) (h.fderiv_eq)
  · intro i j
    exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) =>
      L (Pi.single i 1) (Pi.single j 1)) ((h.fderiv (𝕜 := ℝ)).fderiv_eq)

lemma symmetricLaguerreGeneratorExtension_congr_germ {n : ℕ} (d θ : ℝ)
    {f g : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfs : ∀ (σ : Equiv.Perm (Fin n)) z,f (z ∘ σ)=f z)
    (hgs : ∀ (σ : Equiv.Perm (Fin n)) z,g (z ∘ σ)=g z)
    {z : Fin n → ℝ} (he : f =ᶠ[𝓝 z] g) :
    symmetricLaguerreGeneratorExtension n d θ f z=
      symmetricLaguerreGeneratorExtension n d θ g z := by
  obtain ⟨hp,hpp⟩ := vector_jets_eq_of_eventuallyEq he
  have hq (i j : Fin n) (hij : i ≠ j) :
      symmetricLaguerreC2DividedDifference f i j z=
        symmetricLaguerreC2DividedDifference g i j z := by
    by_cases hz : z i=z j
    · rw [symmetricLaguerreC2DividedDifference_on_diagonal f i j z hz,
        symmetricLaguerreC2DividedDifference_on_diagonal g i j z hz]
      have hn : symmetricLaguerreC2InteractionNumerator f i j =ᶠ[𝓝 z]
          symmetricLaguerreC2InteractionNumerator g i j := by
        filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
        simp only [symmetricLaguerreC2InteractionNumerator,vectorPartial,hy]
      rw [hn.fderiv_eq]
    · rw [symmetricLaguerreC2DividedDifference_eq_div f hf hfs i j hij z hz,
        symmetricLaguerreC2DividedDifference_eq_div g hg hgs i j hij z hz,hp,hp]
  unfold symmetricLaguerreGeneratorExtension
  simp only [hp,hpp]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  exact hq i j (ne_of_lt (Finset.mem_filter.mp hj).2)

lemma laguerreCompactLogTest_eq_zero_outside_box (n : ℕ) (ℓ R : ℝ)
    (z : Fin n → ℝ)
    (hz : z ∉ Icc (fun _ => (-2 : ℝ)) (fun _ => R+2+2*(n : ℝ))) :
    laguerreCompactLogTest n ℓ R z=0 := by
  by_cases hlo : ∀ i,-2 ≤ z i
  · have htr : R+2 ≤ laguerreTrace n z := by
      by_contra hh
      apply hz
      refine ⟨hlo,?_⟩
      intro i
      have hs : z i+2 ≤ ∑ j,(z j+2) :=
        Finset.single_le_sum (f := fun j : Fin n => z j+2) (fun j _ => by linarith only [hlo j]) (Finset.mem_univ i)
      have he : (∑ j,(z j+2))=laguerreTrace n z+2*(n : ℝ) := by simp [laguerreTrace,Finset.sum_add_distrib,mul_comm]
      rw [he] at hs
      linarith only [hs,lt_of_not_ge hh]
    have hw := Real.smoothTransition.one_of_one_le (show 1 ≤ laguerreTrace n z-(R+1) by linarith only [htr])
    simp [laguerreCompactLogTest,hw]
  · push Not at hlo
    obtain ⟨i,hi⟩ := hlo
    have hp : (∏ j,Real.smoothTransition (z j+2))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (Real.smoothTransition.zero_of_nonpos (by linarith only [hi]))
    simp [laguerreCompactLogTest,hp]

lemma laguerreCompactLogTest_zero_germ_outside_box (n : ℕ) (ℓ R : ℝ)
    (z : Fin n → ℝ)
    (hz : z ∉ Icc (fun _ => (-2 : ℝ)) (fun _ => R+2+2*(n : ℝ))) :
    laguerreCompactLogTest n ℓ R =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with y hy
  exact laguerreCompactLogTest_eq_zero_outside_box n ℓ R y hy

lemma symmetricLaguerreGeneratorExtension_zero (n : ℕ) (d θ : ℝ) (z : Fin n → ℝ) :
    symmetricLaguerreGeneratorExtension n d θ (fun _ => (0 : ℝ)) z=0 := by
  have hq (i j : Fin n) (hij : i ≠ j) :
      symmetricLaguerreC2DividedDifference (fun _ => (0 : ℝ)) i j z=0 := by
    by_cases hz : z i=z j
    · rw [symmetricLaguerreC2DividedDifference_on_diagonal _ i j z hz]
      have hn : symmetricLaguerreC2InteractionNumerator (fun _ : Fin n → ℝ => (0 : ℝ)) i j = (fun _ => (0 : ℝ)) := by
        funext y
        simp [symmetricLaguerreC2InteractionNumerator,vectorPartial]
      rw [hn]
      simp
    · rw [symmetricLaguerreC2DividedDifference_eq_div _ contDiff_const
        (fun _ _ => rfl) i j hij z hz]
      simp [vectorPartial]
  unfold symmetricLaguerreGeneratorExtension
  have hs : (∑ i,∑ j ∈ Finset.univ.filter (fun j => i<j),
      symmetricLaguerreC2DividedDifference (fun _ => (0 : ℝ)) i j z)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    exact hq i j (ne_of_lt (Finset.mem_filter.mp hj).2)
  simp [hs,vectorPartial,vectorSecondPartial]

lemma laguerreCompactLogTest_global_bounds (n : ℕ) (d θ ℓ R : ℝ) (hℓ : 0 < ℓ) :
    ∃ C₁ C₂ Cσ CΓ : ℝ≥0,
      (∀ z i, ‖vectorPartial (laguerreCompactLogTest n ℓ R) i z‖ ≤ (C₁ : ℝ)) ∧
      (∀ z i j, ‖vectorSecondPartial (laguerreCompactLogTest n ℓ R) i j z‖ ≤ (C₂ : ℝ)) ∧
      (∀ z i, ‖vectorPartial (laguerreCompactLogTest n ℓ R) i z *
        laguerreItoDiffusion (z i)‖ ≤ (Cσ : ℝ)) ∧
      ∀ z, ‖symmetricLaguerreGeneratorExtension n d θ
        (laguerreCompactLogTest n ℓ R) z‖ ≤ (CΓ : ℝ) := by
  let f := laguerreCompactLogTest n ℓ R
  let K := Icc (fun _ : Fin n => (-2 : ℝ)) (fun _ => R+2+2*(n : ℝ))
  have hf : ContDiff ℝ 2 f := laguerreCompactLogTest_contDiff n ℓ R hℓ
  have hsym := laguerreCompactLogTest_perm n ℓ R
  obtain ⟨C₁,C₂,h₁,h₂⟩ := compact_vector_derivative_bounds f hf K isCompact_Icc
  have hnoise (i : Fin n) : ∃ C : ℝ≥0, ∀ z ∈ K,
      ‖vectorPartial f i z * laguerreItoDiffusion (z i)‖ ≤ (C : ℝ) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
      (((vectorPartial_continuous f hf i).mul
        (laguerreItoDiffusion_continuous.comp (continuous_apply i))).continuousOn)
    exact ⟨⟨|C|,abs_nonneg C⟩,fun z hz => (hC z hz).trans (le_abs_self C)⟩
  choose Cσ hσ using hnoise
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
    (symmetricLaguerreGeneratorExtension_continuous n d θ f hf).continuousOn
  have hout (z : Fin n → ℝ) (hz : z ∉ K) :
      (∀ i,vectorPartial f i z=0) ∧ (∀ i j,vectorSecondPartial f i j z=0) ∧
      symmetricLaguerreGeneratorExtension n d θ f z=0 := by
    have he := laguerreCompactLogTest_zero_germ_outside_box n ℓ R z hz
    obtain ⟨hp,hpp⟩ := vector_jets_eq_of_eventuallyEq he
    refine ⟨?_,?_,?_⟩
    · intro i; simpa [vectorPartial] using hp i
    · intro i j; simpa [vectorSecondPartial] using hpp i j
    · exact (symmetricLaguerreGeneratorExtension_congr_germ d θ hf contDiff_const
        hsym (fun _ _ => rfl) he).trans (symmetricLaguerreGeneratorExtension_zero n d θ z)
  refine ⟨C₁,C₂,∑ i,Cσ i,⟨|D|,abs_nonneg D⟩,?_,?_,?_,?_⟩
  · intro z i
    by_cases hz : z ∈ K
    · exact h₁ z hz i
    · rw [(hout z hz).1 i,norm_zero]; exact C₁.coe_nonneg
  · intro z i j
    by_cases hz : z ∈ K
    · exact h₂ z hz i j
    · rw [(hout z hz).2.1 i j,norm_zero]; exact C₂.coe_nonneg
  · intro z i
    by_cases hz : z ∈ K
    · apply (hσ i z hz).trans
      have hs : Cσ i ≤ ∑ j,Cσ j := Finset.single_le_sum
        (f := Cσ) (fun j _ => by positivity) (Finset.mem_univ i)
      exact_mod_cast hs
    · rw [(hout z hz).1 i,zero_mul,norm_zero]; positivity
  · intro z
    by_cases hz : z ∈ K
    · exact (hD z hz).trans (le_abs_self D)
    · rw [(hout z hz).2.2,norm_zero]; exact abs_nonneg D

lemma laguerre_compact_log_test_ito_of_source_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P,Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P,∀ t,∀ i,0 ≤ X k t ω i)
    (hsep : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω))
    (ha : ∀ k i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X k r.toNNReal ω) i) volume s t)
    (hXI : ∀ k i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreItoDrift n d θ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, ∀ i,0 ≤ Y t ω i)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (ℓ R : ℝ) (hℓ : 0 < ℓ) :
    ∃ J : ℝ≥0 → Ω → ℝ, Martingale J ℱ P ∧
      (∀ᵐ ω ∂P,Continuous (fun t => J t ω)) ∧
      ∀ᵐ ω ∂P,∀ S,laguerreCompactLogTest n ℓ R (Y S ω)-laguerreCompactLogTest n ℓ R (Y 0 ω)=J S ω+
        ∫ r in Ioc (0 : ℝ) (S : ℝ), symmetricLaguerreGeneratorExtension n d θ
          (laguerreCompactLogTest n ℓ R) (Y r.toNNReal ω) := by
  obtain ⟨C₁,C₂,Cσ,CΓ,h₁,h₂,hσ,hΓ⟩ := laguerreCompactLogTest_global_bounds n d θ ℓ R hℓ
  have hf := laguerreCompactLogTest_contDiff n ℓ R hℓ
  have hs := laguerreCompactLogTest_perm n ℓ R
  obtain ⟨I,_hI,hJm,hJc,_hJ2,hF⟩ := laguerre_continuous_test_ito_of_source_limit n d θ
    B hB ℱ hBa hind hcross hjoint X hXa hXc hX hsep ha hXI Y hYa hYc hY hlim
    (laguerreCompactLogTest n ℓ R) hf C₁ C₂ h₁ h₂
    (symmetricLaguerreGeneratorExtension n d θ (laguerreCompactLogTest n ℓ R))
    (symmetricLaguerreGeneratorExtension_continuous n d θ _ hf)
    (fun z hinj hzn => (symmetricLaguerreGeneratorExtension_eq_ito_rate n d θ _ hf hs z hinj hzn).symm)
    Cσ CΓ (fun z _ i => hσ z i) (fun z _ => hΓ z)
  exact ⟨finiteItoDriverSum I Finset.univ,hJm,hJc,hF⟩

end LaguerreGeneral.Internal
