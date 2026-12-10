module

public import LaguerreEvolution.Internal.EventuallyConstantVectorLimit
public import LaguerreEvolution.Internal.JacobiCollisionCutoffFamily
public import LaguerreEvolution.Internal.BoundedItoPrefixLocality
import Mathlib.Tactic

/-! Actual singular source equation obtained by gluing actual cutoff equations
on eventually identical, separated finite prefixes. No singular SDE is assumed. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem jacobi_source_sde_of_eventually_identical_cutoffs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ κ : ℝ) (hκ : 0 < κ) (ξ : Ω → Fin n → ℝ)
    (hξo : ∀ᵐ ω ∂P,StrictMono (ξ ω))
    (X J : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ k,StronglyAdapted ℱ (X k))
    (hXc : ∀ k,∀ᵐ ω ∂P,Continuous (fun t => X k t ω))
    (hX : ∀ k,∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hX0 : ∀ k,X k 0=ᵐ[P] ξ)
    (hJc : ∀ k,∀ᵐ ω ∂P,Continuous (fun t => J k t ω))
    (hJH : ∀ k i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
      (fun ω => J k S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hrec : ∀ k,∀ᵐ ω ∂P,∀ S i,X k S ω i=ξ ω i+
      (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ
        (jacobiCollisionScale κ k/2) (X k r.toNNReal ω) i)+J k S ω i)
    (hgood : ∀ᵐ ω ∂P,∀ m : ℕ,∀ᶠ k in atTop,∀ t ≤ (m : ℝ≥0),∀ i j,i ≠ j →
      jacobiCollisionScale κ k < |X k t ω i-X k t ω j|)
    (hevent : ∀ᵐ ω ∂P,∀ m : ℕ,∃ K : ℕ,∀ j,K ≤ j → ∀ k,j ≤ k →
      ∀ t ≤ (m : ℝ≥0),X j t ω=X k t ω) :
    ∃ Y W : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P,Continuous (fun t => Y t ω)) ∧ (Y 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P,∀ t,Y t ω ∈ Icc (0 : Fin n → ℝ) 1 ∧ StrictMono (Y t ω)) ∧
      StronglyAdapted ℱ W ∧ (∀ᵐ ω ∂P,Continuous (fun t => W t ω)) ∧
      (∀ i,Martingale (fun t ω => W t ω i) ℱ P ∧ (∀ t,MemLp (fun ω => W t ω i) 2 P) ∧
        ∀ S,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
          (fun ω => W S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
        (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P,∀ S i,Y S ω i=ξ ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i)+W S ω i) ∧
      (∀ i S,∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
        (fun ω => Y S ω i-Y 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) := by
  let Y := vectorPicardGlobalLimit X
  obtain ⟨hYa,hY0,hpaths⟩ := vector_global_limit_of_eventually_constant_prefixes
    ℱ n X hXa hXc hX ξ hX0 hevent
  have hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω) := hpaths.mono fun _ h => h.1
  have hYcube : ∀ᵐ ω ∂P,∀ t,Y t ω ∈ Icc (0 : Fin n → ℝ) 1 := hpaths.mono fun _ h => h.2.1
  have hprefix : ∀ᵐ ω ∂P,∀ m : ℕ,∃ k : ℕ,(∀ t ≤ (m : ℝ≥0),Y t ω=X k t ω) ∧
      ∀ t ≤ (m : ℝ≥0),∀ i j,i ≠ j → jacobiCollisionScale κ k/2 ≤ |Y t ω i-Y t ω j| := by
    filter_upwards [hpaths,hgood] with ω hp hg
    exact vector_limit_coarse_good_prefix n κ hκ X Y ω hp.2.2.2 hg
  have hYorder : ∀ᵐ ω ∂P,∀ t,StrictMono (Y t ω) := by
    filter_upwards [hYc,hY0,hξo,hprefix] with ω hc hz ho hp
    have hinj (t : ℝ≥0) : Function.Injective (Y t ω) := by
      obtain ⟨m,htm⟩ := exists_nat_gt t
      obtain ⟨k,_he,hg⟩ := hp m
      intro i j heq
      by_contra hij
      have hh := hg t htm.le i j hij
      rw [heq,sub_self,abs_zero] at hh
      exact (not_le_of_gt (half_pos (jacobiCollisionScale_pos κ hκ k))) hh
    apply continuous_strictMono_of_injective_paths n _ hc
    · change Y 0 ω=ξ ω at hz
      rw [hz]
      exact ho
    · exact hinj
  have hDc : ∀ᵐ ω ∂P,∀ i,Continuous (fun t => jacobiItoDrift n a b θ (Y t ω) i) := by
    filter_upwards [hprefix,ae_all_iff.mpr hXc,hYcube] with ω hp hc hy
    intro i
    apply continuous_of_continuous_nat_freezes
    intro m
    obtain ⟨k,he,hg⟩ := hp m
    have hδ : 0 < jacobiCollisionScale κ k/2 := half_pos (jacobiCollisionScale_pos κ hκ k)
    have heq : (fun t => jacobiItoDrift n a b θ (Y (min t (m : ℝ≥0)) ω) i)=
        (fun t => jacobiDriftRegularization n a b θ (jacobiCollisionScale κ k/2)
          (X k (min t (m : ℝ≥0)) ω) i) := by
      funext t
      rw [← he _ (min_le_right _ _)]
      exact (jacobiDriftRegularization_eq_source n a b θ _ hδ _ (hy _)
        (hg _ (min_le_right _ _)) i).symm
    rw [heq]
    exact ((jacobiDriftRegularization_lipschitz n a b θ _ hδ i).continuous.comp
      (hc k)).comp (continuous_id.min continuous_const)
  have hYd (i) : ∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t := by
    filter_upwards [hDc] with ω hd s t
    exact ((hd i).comp continuous_real_toNNReal).intervalIntegrable s t
  let K := fun (i : Fin n) t ω => jacobiItoDiffusion (Y t ω i)
  have hKa (i) : StronglyAdapted ℱ (K i) := fun t =>
    jacobiItoDiffusion_continuous.comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hYa t))
  have hKc (i) : ∀ᵐ ω ∂P,Continuous (fun t => K i t ω) :=
    hYc.mono fun _ hc => jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc)
  have hKb (i) : ∀ᵐ ω ∂P,∀ t,‖K i t ω‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    hYcube.mono fun _ hc t => jacobiItoDiffusion_bound _ ⟨(hc t).1 i,(hc t).2 i⟩
  choose I hIa hIm hIc hI2 hIH using fun i =>
    exists_global_bounded_ito_terminal (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i) 1 (hKb i)
  let W := fun t ω i => I i t ω
  have hWa : StronglyAdapted ℱ W := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.stronglyMeasurable (Measurable.of_eval fun i => (hIa i t).measurable)
  have hWc : ∀ᵐ ω ∂P,Continuous (fun t => W t ω) := by
    filter_upwards [ae_all_iff.mpr hIc] with ω hc
    exact continuous_pi fun i => hc i
  have hloc (k : ℕ) (i : Fin n) : ∀ᵐ ω ∂P,∀ T,
      (∀ s ≤ T,Y s ω=X k s ω) → ∀ t ≤ T,I i t ω=J k t ω i := by
    have hLa : StronglyAdapted ℱ (fun t ω => jacobiItoDiffusion (X k t ω i)) := fun t =>
      jacobiItoDiffusion_continuous.comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hXa k t))
    have hLc := (hXc k).mono fun _ hc => jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc)
    have hLb : ∀ᵐ ω ∂P,∀ t,‖jacobiItoDiffusion (X k t ω i)‖ ≤ ((1 : ℝ≥0) : ℝ) :=
      (hX k).mono fun _ hc t => jacobiItoDiffusion_bound _ ⟨(hc t).1 i,(hc t).2 i⟩
    have hh := bounded_ito_versions_prefix_locality_continuous (hB i).toIsPreBrownianReal
      ℱ (hBa i) (hind i) (K i) (fun t ω => jacobiItoDiffusion (X k t ω i))
      (hKa i) hLa (hKc i) hLc 1 1 (hKb i) hLb (I i) (fun t ω => J k t ω i)
      (hIc i) ((hJc k).mono fun _ hc => (continuous_apply i).comp hc) (hIH i) (hJH k i)
    filter_upwards [hh] with ω hhω T hp t ht
    exact hhω T (fun s hs => by change jacobiItoDiffusion (Y s ω i)=_; rw [hp s hs]) t ht
  have hsource : ∀ᵐ ω ∂P,∀ S i,Y S ω i=ξ ω i+
      (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i)+I i S ω := by
    filter_upwards [hprefix,ae_all_iff.mpr hrec,
      ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun i => hloc k i)),hYcube] with ω hp hr hl hy
    intro S i
    obtain ⟨m,hSm⟩ := exists_nat_gt S
    obtain ⟨k,he,hg⟩ := hp m
    have hδ : 0 < jacobiCollisionScale κ k/2 := half_pos (jacobiCollisionScale_pos κ hκ k)
    have hi : (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ
        (jacobiCollisionScale κ k/2) (X k r.toNNReal ω) i)=
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ (m : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hSm.le)
      change jacobiDriftRegularization n a b θ (jacobiCollisionScale κ k/2)
        (X k r.toNNReal ω) i=jacobiItoDrift n a b θ (Y r.toNNReal ω) i
      rw [← he r.toNNReal hrt]
      exact jacobiDriftRegularization_eq_source n a b θ _ hδ _ (hy _) (hg _ hrt) i
    have h := hr k S i
    rw [← he S hSm.le,hi,← hl k i m he S hSm.le] at h
    exact h
  have hRI (i : Fin n) (S : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand (K i) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i)=ᵐ[P]
      itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    obtain ⟨H,hH,hI⟩ := hIH i S
    refine ⟨H,hH,?_⟩
    filter_upwards [hsource,hY0,hI] with ω he h0 hi
    have h := he S i
    have hz := congrFun h0 i
    change I i S ω=_ at hi
    linarith only [h,hz,hi]
  refine ⟨Y,W,hYa,hYc,hY0,?_,hWa,hWc,?_,hYd,hsource,hRI⟩
  · filter_upwards [hYcube,hYorder] with ω hc ho t
    exact ⟨hc t,ho t⟩
  · intro i
    exact ⟨hIm i,hI2 i,hIH i⟩

end LaguerreGeneral.Internal
