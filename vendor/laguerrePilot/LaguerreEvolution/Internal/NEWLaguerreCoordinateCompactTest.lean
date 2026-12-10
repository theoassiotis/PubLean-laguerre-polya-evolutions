module

public import LaguerreEvolution.Internal.NEWLaguerreTraceCompactTest
public import LaguerreEvolution.Internal.JacobiCoordinateCutoffTest
public import LaguerreEvolution.Internal.LaguerreDriftRegularity
import Mathlib.Tactic

/-! Actual compact coordinate tests and continuous Laguerre rates. The gap
cutoff is the existing literal coordinate test; spatial cutoffs have slack
beyond the prescribed trace cap and below the nonnegative orthant. -/

@[expose] public section
open Set Filter
open scoped BigOperators NNReal Topology
namespace LaguerreGeneral.Internal

noncomputable def laguerreTraceCompactMultiplier (n : ℕ) (R : ℝ) (z : Fin n → ℝ) : ℝ :=
  (1-Real.smoothTransition (laguerreTrace n z-(R+1))) *
    ∏ i, Real.smoothTransition (z i+2)

noncomputable def laguerreCoordinateCompactTest (n : ℕ) (δ R : ℝ) (i : Fin n)
    (z : Fin n → ℝ) : ℝ :=
  jacobiCoordinateCutoffTest n δ i z * laguerreTraceCompactMultiplier n R z

noncomputable def laguerreCoordinateCompactGenerator (n : ℕ) (d θ δ R : ℝ) (i : Fin n)
    (z : Fin n → ℝ) : ℝ :=
  (∑ j, vectorPartial (laguerreCoordinateCompactTest n δ R i) j z *
    laguerreDriftRegularization n d θ (R+2) (δ/4) z j) +
  ∑ j, 2*z j*vectorSecondPartial (laguerreCoordinateCompactTest n δ R i) j j z

lemma laguerreTraceCompactMultiplier_contDiff (n : ℕ) (R : ℝ) :
    ContDiff ℝ 2 (laguerreTraceCompactMultiplier n R) := by
  unfold laguerreTraceCompactMultiplier
  apply ContDiff.mul
  · apply ContDiff.sub contDiff_const
    apply Real.smoothTransition.contDiff.comp
    have ht : ContDiff ℝ 2 (laguerreTrace n) := by unfold laguerreTrace; fun_prop
    exact ht.sub contDiff_const
  · apply contDiff_prod
    intro i _
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).add contDiff_const)

lemma laguerreCoordinateCompactTest_contDiff (n : ℕ) (δ R : ℝ) (i : Fin n) :
    ContDiff ℝ 2 (laguerreCoordinateCompactTest n δ R i) :=
  (jacobiCoordinateCutoffTest_contDiff n δ i).mul (laguerreTraceCompactMultiplier_contDiff n R)

lemma laguerreTraceCompactMultiplier_eventuallyEq_one (n : ℕ) (R : ℝ)
    (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i) (ht : laguerreTrace n z ≤ R) :
    laguerreTraceCompactMultiplier n R =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
  have htr : ∀ᶠ y in 𝓝 z, laguerreTrace n y < R+1 :=
    (show Continuous (laguerreTrace n) by unfold laguerreTrace; fun_prop).continuousAt.eventually
      (gt_mem_nhds (by linarith only [ht]))
  have hcoord : ∀ᶠ y in 𝓝 z, ∀ i, -1 < y i := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (show (-1 : ℝ) < z i by linarith only [hz i]))
  filter_upwards [htr,hcoord] with y hy hc
  have hp : (∏ i,Real.smoothTransition (y i+2))=1 := Finset.prod_eq_one fun i _ =>
    Real.smoothTransition.one_of_one_le (by linarith only [hc i])
  simp only [laguerreTraceCompactMultiplier,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le),sub_zero,hp,mul_one]

lemma laguerreTraceCompactMultiplier_eq_zero_outside_box (n : ℕ) (R : ℝ)
    (z : Fin n → ℝ)
    (hz : z ∉ Icc (fun _ => (-2 : ℝ)) (fun _ => R+2+2*(n : ℝ))) :
    laguerreTraceCompactMultiplier n R z=0 := by
  by_cases hlo : ∀ i,-2 ≤ z i
  · have htr : R+2 ≤ laguerreTrace n z := by
      by_contra hh
      apply hz
      refine ⟨hlo,?_⟩
      intro i
      have hs : z i+2 ≤ ∑ j,(z j+2) :=
        Finset.single_le_sum (f := fun j : Fin n => z j+2)
          (fun j _ => by linarith only [hlo j]) (Finset.mem_univ i)
      have he : (∑ j,(z j+2))=laguerreTrace n z+2*(n : ℝ) := by
        simp [laguerreTrace,Finset.sum_add_distrib,mul_comm]
      rw [he] at hs
      linarith only [hs,lt_of_not_ge hh]
    have hw := Real.smoothTransition.one_of_one_le
      (show 1 ≤ laguerreTrace n z-(R+1) by linarith only [htr])
    simp only [laguerreTraceCompactMultiplier,hw,sub_self,zero_mul]
  · push Not at hlo
    obtain ⟨i,hi⟩ := hlo
    have hp : (∏ j,Real.smoothTransition (z j+2))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (Real.smoothTransition.zero_of_nonpos (by linarith only [hi]))
    simp only [laguerreTraceCompactMultiplier,hp,mul_zero]

lemma laguerreCoordinateCompactTest_eq_zero_outside_box (n : ℕ) (δ R : ℝ) (i : Fin n)
    (z : Fin n → ℝ)
    (hz : z ∉ Icc (fun _ => (-2 : ℝ)) (fun _ => R+2+2*(n : ℝ))) :
    laguerreCoordinateCompactTest n δ R i z=0 := by
  simp only [laguerreCoordinateCompactTest,
    laguerreTraceCompactMultiplier_eq_zero_outside_box n R z hz,mul_zero]

lemma laguerreCoordinateCompactTest_compactSupport (n : ℕ) (δ R : ℝ) (i : Fin n) :
    HasCompactSupport (laguerreCoordinateCompactTest n δ R i) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (fun _ : Fin n => (-2 : ℝ)) (fun _ => R+2+2*(n : ℝ))))
  intro z hz
  by_contra hn
  exact hz (laguerreCoordinateCompactTest_eq_zero_outside_box n δ R i z hn)

lemma laguerreCoordinateCompactTest_zero_germ_outside_box (n : ℕ) (δ R : ℝ) (i : Fin n)
    (z : Fin n → ℝ)
    (hz : z ∉ Icc (fun _ => (-2 : ℝ)) (fun _ => R+2+2*(n : ℝ))) :
    laguerreCoordinateCompactTest n δ R i =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with y hy
  exact laguerreCoordinateCompactTest_eq_zero_outside_box n δ R i y hy

lemma laguerreCoordinateCompactTest_zero_germ_of_trace (n : ℕ) (δ R : ℝ) (i : Fin n)
    (z : Fin n → ℝ) (ht : R+2 < laguerreTrace n z) :
    laguerreCoordinateCompactTest n δ R i =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
  have hh : ∀ᶠ y in 𝓝 z, R+2 < laguerreTrace n y :=
    (show Continuous (laguerreTrace n) by unfold laguerreTrace; fun_prop).continuousAt.eventually (lt_mem_nhds ht)
  filter_upwards [hh] with y hy
  have hw := Real.smoothTransition.one_of_one_le
    (show 1 ≤ laguerreTrace n y-(R+1) by linarith only [hy])
  simp only [laguerreCoordinateCompactTest,laguerreTraceCompactMultiplier,hw,sub_self,zero_mul,mul_zero]

lemma laguerreCoordinateCompactTest_zero_germ_of_small (n : ℕ) (δ R : ℝ) (hδ : 0 < δ)
    (i : Fin n) (z : Fin n → ℝ) (j k : Fin n) (hjk : j ≠ k) (hg : |z j-z k| < δ/2) :
    laguerreCoordinateCompactTest n δ R i =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
  filter_upwards [jacobiCoordinateCutoffTest_eventuallyEq_zero_of_small n δ hδ i z j k hjk hg]
    with y hy
  simp only [laguerreCoordinateCompactTest,hy,zero_mul]

lemma laguerreCoordinateCompactTest_zero_jets_of_zero_germ (n : ℕ) (δ R : ℝ) (i : Fin n)
    (z : Fin n → ℝ) (he : laguerreCoordinateCompactTest n δ R i =ᶠ[𝓝 z] (fun _ => (0 : ℝ))) :
    (∀ j, vectorPartial (laguerreCoordinateCompactTest n δ R i) j z=0) ∧
      ∀ j k, vectorSecondPartial (laguerreCoordinateCompactTest n δ R i) j k z=0 := by
  obtain ⟨hp,hpp⟩ := vector_jets_eq_of_eventuallyEq he
  constructor
  · intro j; simpa [vectorPartial] using hp j
  · intro j k; simpa [vectorSecondPartial] using hpp j k

lemma laguerreCoordinateCompactTest_eventuallyEq_coordinate (n : ℕ) (δ R : ℝ) (hδ : 0 < δ)
    (i : Fin n) (z : Fin n → ℝ) (hz : ∀ j,0 ≤ z j) (ht : laguerreTrace n z ≤ R)
    (hgap : ∀ j k,j ≠ k → δ ≤ |z j-z k|) :
    laguerreCoordinateCompactTest n δ R i =ᶠ[𝓝 z] (fun y => y i) := by
  filter_upwards [jacobiCoordinateCutoffTest_eventuallyEq_coordinate n δ hδ i z hgap,
    laguerreTraceCompactMultiplier_eventuallyEq_one n R z hz ht] with y hy hm
  simp only [laguerreCoordinateCompactTest,hy,hm,mul_one]

lemma laguerreCoordinateCompactTest_coordinate_jets (n : ℕ) (δ R : ℝ) (hδ : 0 < δ)
    (i : Fin n) (z : Fin n → ℝ) (hz : ∀ j,0 ≤ z j) (ht : laguerreTrace n z ≤ R)
    (hgap : ∀ j k,j ≠ k → δ ≤ |z j-z k|) :
    laguerreCoordinateCompactTest n δ R i z=z i ∧
      (∀ j,vectorPartial (laguerreCoordinateCompactTest n δ R i) j z=if i=j then 1 else 0) ∧
      ∀ j k,vectorSecondPartial (laguerreCoordinateCompactTest n δ R i) j k z=0 := by
  have he := laguerreCoordinateCompactTest_eventuallyEq_coordinate n δ R hδ i z hz ht hgap
  have ho := jacobiCoordinateCutoffTest_eventuallyEq_coordinate n δ hδ i z hgap
  have hj := vector_jets_eq_of_eventuallyEq (he.trans ho.symm)
  obtain ⟨_,hp,hpp⟩ := jacobiCoordinateCutoffTest_coordinate_jets n δ hδ i z hgap
  exact ⟨he.self_of_nhds,fun j => (hj.1 j).trans (hp j),fun j k => (hj.2 j k).trans (hpp j k)⟩

lemma laguerreCoordinateCompactGenerator_continuous (n : ℕ) (d θ δ R : ℝ)
    (hδ : 0 < δ) (hR : 0 ≤ R) (i : Fin n) :
    Continuous (laguerreCoordinateCompactGenerator n d θ δ R i) := by
  have hf := laguerreCoordinateCompactTest_contDiff n δ R i
  have hb := (laguerreDriftRegularization_lipschitz n d θ (R+2) (δ/4)
    (by linarith only [hR]) (by positivity)).continuous
  unfold laguerreCoordinateCompactGenerator
  apply Continuous.add
  · apply continuous_finsetSum
    intro j _
    exact (vectorPartial_continuous _ hf j).mul ((continuous_apply j).comp hb)
  · apply continuous_finsetSum
    intro j _
    exact (continuous_const.mul (continuous_apply j)).mul (vectorSecondPartial_continuous _ hf j j)

lemma laguerreCoordinateCompactGenerator_eq_source_rate (n : ℕ) (d θ δ R : ℝ)
    (hδ : 0 < δ) (i : Fin n) (z : Fin n → ℝ) (hz : ∀ j,0 ≤ z j) :
    laguerreCoordinateCompactGenerator n d θ δ R i z=
      (∑ j,vectorPartial (laguerreCoordinateCompactTest n δ R i) j z * laguerreItoDrift n d θ z j) +
      (1/2 : ℝ)*∑ j,vectorSecondPartial (laguerreCoordinateCompactTest n δ R i) j j z *
        laguerreItoDiffusion (z j)^2 := by
  classical
  have hvar (j) := laguerreItoDiffusion_sq (z j) (hz j)
  by_cases ht : laguerreTrace n z ≤ R+2
  · by_cases hgap : ∀ j k,j ≠ k → δ/4 ≤ |z j-z k|
    · have hbox (j) : z j ∈ Icc (0 : ℝ) (R+2) := by
        refine ⟨hz j,?_⟩
        exact (Finset.single_le_sum (f := z) (fun k _ => hz k) (Finset.mem_univ j)).trans ht
      have hb := laguerreDriftRegularization_eq_source n d θ (R+2) (δ/4) (by positivity) z hbox hgap
      unfold laguerreCoordinateCompactGenerator
      rw [hb]
      simp only [hvar,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    · push Not at hgap
      obtain ⟨j,k,hjk,hsmall⟩ := hgap
      obtain ⟨hp,hpp⟩ := laguerreCoordinateCompactTest_zero_jets_of_zero_germ n δ R i z
        (laguerreCoordinateCompactTest_zero_germ_of_small n δ R hδ i z j k hjk (by linarith only [hsmall,hδ]))
      simp only [laguerreCoordinateCompactGenerator,hp,hpp,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
  · obtain ⟨hp,hpp⟩ := laguerreCoordinateCompactTest_zero_jets_of_zero_germ n δ R i z
      (laguerreCoordinateCompactTest_zero_germ_of_trace n δ R i z (lt_of_not_ge ht))
    simp only [laguerreCoordinateCompactGenerator,hp,hpp,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]

lemma laguerreCoordinateCompactGenerator_eq_drift_of_separated (n : ℕ) (d θ δ R : ℝ)
    (hδ : 0 < δ) (i : Fin n) (z : Fin n → ℝ) (hz : ∀ j,0 ≤ z j)
    (ht : laguerreTrace n z ≤ R) (hgap : ∀ j k,j ≠ k → δ ≤ |z j-z k|) :
    laguerreCoordinateCompactGenerator n d θ δ R i z=laguerreItoDrift n d θ z i := by
  classical
  obtain ⟨_,hp,hpp⟩ := laguerreCoordinateCompactTest_coordinate_jets n δ R hδ i z hz ht hgap
  rw [laguerreCoordinateCompactGenerator_eq_source_rate n d θ δ R hδ i z hz]
  simp only [hp,hpp,zero_mul,Finset.sum_const_zero,mul_zero,add_zero,ite_mul,one_mul,zero_mul]
  simp

lemma laguerreCoordinateCompactGenerator_zero_of_zero_germ (n : ℕ) (d θ δ R : ℝ)
    (i : Fin n) (z : Fin n → ℝ)
    (he : laguerreCoordinateCompactTest n δ R i =ᶠ[𝓝 z] (fun _ => (0 : ℝ))) :
    laguerreCoordinateCompactGenerator n d θ δ R i z=0 := by
  obtain ⟨hp,hpp⟩ := laguerreCoordinateCompactTest_zero_jets_of_zero_germ n δ R i z he
  simp only [laguerreCoordinateCompactGenerator,hp,hpp,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]

lemma laguerreCoordinateCompactTest_global_bounds (n : ℕ) (d θ δ R : ℝ)
    (hδ : 0 < δ) (hR : 0 ≤ R) (i : Fin n) :
    ∃ C₁ C₂ Cσ CΓ : ℝ≥0,
      (∀ z j,‖vectorPartial (laguerreCoordinateCompactTest n δ R i) j z‖ ≤ (C₁ : ℝ)) ∧
      (∀ z j k,‖vectorSecondPartial (laguerreCoordinateCompactTest n δ R i) j k z‖ ≤ (C₂ : ℝ)) ∧
      (∀ z j,‖vectorPartial (laguerreCoordinateCompactTest n δ R i) j z * laguerreItoDiffusion (z j)‖ ≤ (Cσ : ℝ)) ∧
      ∀ z,‖laguerreCoordinateCompactGenerator n d θ δ R i z‖ ≤ (CΓ : ℝ) := by
  let f := laguerreCoordinateCompactTest n δ R i
  let g := laguerreCoordinateCompactGenerator n d θ δ R i
  let K := Icc (fun _ : Fin n => (-2 : ℝ)) (fun _ => R+2+2*(n : ℝ))
  have hf := laguerreCoordinateCompactTest_contDiff n δ R i
  obtain ⟨C₁,C₂,h₁,h₂⟩ := compact_vector_derivative_bounds f hf K isCompact_Icc
  have hnoise (j : Fin n) : ∃ C : ℝ≥0,∀ z ∈ K,‖vectorPartial f j z * laguerreItoDiffusion (z j)‖ ≤ (C : ℝ) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
      (((vectorPartial_continuous f hf j).mul
        (laguerreItoDiffusion_continuous.comp (continuous_apply j))).continuousOn)
    exact ⟨⟨|C|,abs_nonneg C⟩,fun z hz => (hC z hz).trans (le_abs_self C)⟩
  choose Cσ hσ using hnoise
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
    (laguerreCoordinateCompactGenerator_continuous n d θ δ R hδ hR i).continuousOn
  have hout (z : Fin n → ℝ) (hz : z ∉ K) :
      (∀ j,vectorPartial f j z=0) ∧ (∀ j k,vectorSecondPartial f j k z=0) ∧ g z=0 := by
    have he := laguerreCoordinateCompactTest_zero_germ_outside_box n δ R i z hz
    obtain ⟨hp,hpp⟩ := laguerreCoordinateCompactTest_zero_jets_of_zero_germ n δ R i z he
    exact ⟨hp,hpp,laguerreCoordinateCompactGenerator_zero_of_zero_germ n d θ δ R i z he⟩
  refine ⟨C₁,C₂,∑ j,Cσ j,⟨|D|,abs_nonneg D⟩,?_,?_,?_,?_⟩
  · intro z j
    by_cases hz : z ∈ K
    · exact h₁ z hz j
    · rw [(hout z hz).1 j,norm_zero]; exact C₁.coe_nonneg
  · intro z j k
    by_cases hz : z ∈ K
    · exact h₂ z hz j k
    · rw [(hout z hz).2.1 j k,norm_zero]; exact C₂.coe_nonneg
  · intro z j
    by_cases hz : z ∈ K
    · apply (hσ j z hz).trans
      have hs : Cσ j ≤ ∑ k,Cσ k := Finset.single_le_sum
        (f := Cσ) (fun k _ => by positivity) (Finset.mem_univ j)
      exact_mod_cast hs
    · rw [(hout z hz).1 j,zero_mul,norm_zero]; positivity
  · intro z
    by_cases hz : z ∈ K
    · exact (hD z hz).trans (le_abs_self D)
    · change ‖g z‖ ≤ |D|
      rw [(hout z hz).2.2,norm_zero]
      exact abs_nonneg D

end LaguerreGeneral.Internal
