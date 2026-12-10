module

public import LaguerreEvolution.Internal.JacobiSymmetricTestIto
public import LaguerreEvolution.Internal.DominatedItoTerminalLimit
public import LaguerreEvolution.Internal.WeakStartJacobiPathLimit
import Mathlib.Tactic

/-! Actual symmetric C² test Itô passage to an original-adapted weak-start path limit.
No coordinate SDE, separation, or integrability of the singular coordinate drift is
assumed for the limit. The generator is the explicit continuous Hadamard extension. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma compact_cube_drift_integrals_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (g : (Fin n → ℝ) → ℝ) (hg : Continuous g)
    (C : ℝ) (hbound : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, |g z| ≤ C)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t, X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) :
    ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
      Tendsto (fun k => ∫ r in Ioc (0 : ℝ) (S : ℝ), g (X k r.toNNReal ω)) atTop
        (𝓝 (∫ r in Ioc (0 : ℝ) (S : ℝ), g (Y r.toNNReal ω))) := by
  filter_upwards [ae_all_iff.mpr hc, ae_all_iff.mpr hX, hlim] with ω hcω hxω hl S
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun k => ((hg.comp (hcω k)).comp continuous_real_toNNReal).aestronglyMeasurable)
    (integrable_const _)
  · exact fun k => Eventually.of_forall fun r => by
      simpa only [Real.norm_eq_abs, Function.comp_def] using hbound _ (hxω k r.toNNReal)
  · exact Eventually.of_forall fun r => (hg.tendsto _).comp (hl r.toNNReal)

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_symmetric_C2_ito_of_source_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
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
    (hX : ∀ k, ∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hsep : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω))
    (ha : ∀ k i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X k r.toNNReal ω) i) volume s t)
    (hXI : ∀ k i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x) :
    ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i,StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P,Continuous (fun t => I i t ω)) ∧ (∀ t,MemLp (I i t) 2 P) ∧
        ∀ S,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => vectorPartial f i (Y t ω)*jacobiItoDiffusion (Y t ω i)) S ∧
          I i S=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      Martingale (finiteItoDriverSum I Finset.univ) ℱ P ∧
      (∀ᵐ ω ∂P,Continuous (fun t => finiteItoDriverSum I Finset.univ t ω)) ∧
      (∀ t,MemLp (finiteItoDriverSum I Finset.univ t) 2 P) ∧
      ∀ᵐ ω ∂P,∀ S,f (Y S ω)-f (Y 0 ω)=finiteItoDriverSum I Finset.univ S ω+
        ∫ r in Ioc (0 : ℝ) (S : ℝ),
          symmetricJacobiGeneratorExtension n a b θ f (Y r.toNNReal ω) := by
  classical
  obtain ⟨C₁,C₂,hC₁,_hC₂⟩ := compact_vector_derivative_bounds f hf
    (Icc (0 : Fin n → ℝ) 1) isCompact_Icc
  let L := fun (Z : ℝ≥0 → Ω → Fin n → ℝ) (i : Fin n) t ω =>
    vectorPartial f i (Z t ω) * jacobiItoDiffusion (Z t ω i)
  have hLa (i : Fin n) : StronglyAdapted ℱ (L Y i) := fun t =>
    ((vectorPartial_continuous f hf i).comp_stronglyMeasurable (hYa t)).mul
      (jacobiItoDiffusion_continuous.comp_stronglyMeasurable
        ((continuous_apply i).comp_stronglyMeasurable (hYa t)))
  have hLc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => L Y i t ω) :=
    hYc.mono fun _ hc => ((vectorPartial_continuous f hf i).comp hc).mul
      (jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc))
  have hLb (Z : ℝ≥0 → Ω → Fin n → ℝ)
      (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ Icc (0 : Fin n → ℝ) 1) (i : Fin n) :
      ∀ᵐ ω ∂P, ∀ t, ‖L Z i t ω‖ ≤ (C₁ : ℝ) := by
    filter_upwards [hZ] with ω hz t
    dsimp only [L]
    rw [norm_mul]
    have hσ := jacobiItoDiffusion_bound (Z t ω i) ⟨(hz t).1 i,(hz t).2 i⟩
    nlinarith only [hσ,hC₁ _ (hz t) i,norm_nonneg (vectorPartial f i (Z t ω)),
      norm_nonneg (jacobiItoDiffusion (Z t ω i))]
  have hex (i) := exists_global_bounded_ito_terminal (hB i) ℱ (hBa i) (hind i)
    (L Y i) (hLa i) (hLc i) C₁ (hLb Y hY i)
  choose I hIa hIm hIc hI2 hIH using hex
  have hsource (k : ℕ) := jacobi_source_symmetric_C2_ito_martingale n a b θ B hB ℱ hBa hind hcross hjoint
      (X k) (hXa k) (hXc k) (hX k) (hsep k) (ha k) (hXI k) f hf hsym
  choose Ik hIk hIkm hIkc hIk2 hIkF using hsource
  let M := finiteItoDriverSum I Finset.univ
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) :=
    finiteItoDriverSum_continuous I hIc _
  let R := fun S ω => f (Y S ω) - f (Y 0 ω) -
    ∫ r in Ioc (0 : ℝ) (S : ℝ), symmetricJacobiGeneratorExtension n a b θ f (Y r.toNNReal ω)
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => R t ω) := by
    filter_upwards [hYc] with ω hy
    exact ((hf.continuous.comp hy).sub continuous_const).sub
      (continuous_time_integral_of_path
        (fun t ω => symmetricJacobiGeneratorExtension n a b θ f (Y t ω)) ω
        ((symmetricJacobiGeneratorExtension_continuous n a b θ f hf).comp hy))
  obtain ⟨CΓ,_hCΓ,hΓbound⟩ := symmetricJacobiGeneratorExtension_bounded_on_cube n a b θ f hf
  have hΓlim := compact_cube_drift_integrals_tendsto n
    (symmetricJacobiGeneratorExtension n a b θ f)
    (symmetricJacobiGeneratorExtension_continuous n a b θ f hf)
    CΓ hΓbound X Y hXc hX hlim
  have heq (S : ℝ≥0) : R S =ᵐ[P] M S := by
    choose H hH hHI using fun k i => (hIk k i).2.2.2.2 S
    choose G hG hGI using fun i => hIH i S
    let A := fun k => ∑ i, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H k i)
    let Ainf := ∑ i, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (G i)
    have hconv (i : Fin n) : Tendsto
        (fun k => itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H k i))
        atTop (𝓝 (itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (G i))) := by
      apply itoTerminalIsometry_tendsto
      apply predictable_cutoff_dominated_tendsto ℱ
        (fun k => L (X k) i) (L Y i) C₁ S (fun k => H k i) (G i)
        (fun k => hH k i) (hG i) (fun k => hLb (X k) (hX k) i)
      filter_upwards [hlim] with ω hl t
      exact (((vectorPartial_continuous f hf i).tendsto _).comp (hl t)).mul
        ((jacobiItoDiffusion_continuous.tendsto _).comp
          (((continuous_apply i).tendsto _).comp (hl t)))
    have hsum : Tendsto A atTop (𝓝 Ainf) := tendsto_finsetSum _ (fun i _ => hconv i)
    have hterm (k) : (A k : Ω → ℝ) =ᵐ[P] finiteItoDriverSum (Ik k) Finset.univ S := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i => itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H k i)),
        ae_all_iff.mpr (hHI k)] with ω hs hi
      rw [hs]
      simp only [finiteItoDriverSum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (hi i).symm
    have hterminf : (Ainf : Ω → ℝ) =ᵐ[P] M S := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i => itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (G i)),
        ae_all_iff.mpr hGI] with ω hs hi
      rw [hs]
      simp only [M,finiteItoDriverSum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (hi i).symm
    have hp : ∀ᵐ ω ∂P, Tendsto (fun k => (A k : Ω → ℝ) ω) atTop (𝓝 (R S ω)) := by
      filter_upwards [hlim,hΓlim,ae_all_iff.mpr hIkF,ae_all_iff.mpr hterm]
        with ω hl hΓ hF htermω
      have ht := (((hf.continuous.tendsto _).comp (hl S)).sub
        ((hf.continuous.tendsto _).comp (hl 0))).sub (hΓ S)
      apply ht.congr'
      exact Eventually.of_forall fun k => by
        change f (X k S ω) - f (X k 0 ω) -
          (∫ r in Ioc (0 : ℝ) (S : ℝ), symmetricJacobiGeneratorExtension n a b θ f (X k r.toNNReal ω)) =
            (A k : Ω → ℝ) ω
        rw [htermω k]
        have hh := hF k S
        linarith only [hh]
    have hu : R S =ᵐ[P] (Ainf : Ω → ℝ) := tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_ae (fun k => (Lp.memLp (A k)).aestronglyMeasurable) hp)
      (tendstoInMeasure_of_tendsto_Lp hsum)
    exact hu.trans hterminf
  have hcommon := continuous_process_indistinguishable R M hRc hMc heq
  refine ⟨I,fun i => ⟨hIa i,hIm i,hIc i,hI2 i,hIH i⟩,
    finiteItoDriverSum_martingale ℱ I hIm _,hMc,finiteItoDriverSum_memLp_two I hI2 _,?_⟩
  filter_upwards [hcommon] with ω hω S
  have hh := hω S
  change f (Y S ω)-f (Y 0 ω)-_ = _ at hh
  linarith only [hh]

set_option backward.isDefEq.respectTransparency false in
theorem exists_weak_start_jacobi_symmetric_C2_ito
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedUnitCube n) :
    ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (Y 0 =ᵐ[P] fun _ω : Ω => x.val) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω ∈ orderedUnitCube n) ∧
      ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 f →
      (∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ), f (z ∘ σ) = f z) →
      ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) ∧ (∀ t, MemLp (I i t) 2 P) ∧
        ∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => vectorPartial f i (Y t ω) * jacobiItoDiffusion (Y t ω i)) S ∧
          I i S =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      Martingale (finiteItoDriverSum I Finset.univ) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => finiteItoDriverSum I Finset.univ t ω)) ∧
      (∀ t, MemLp (finiteItoDriverSum I Finset.univ t) 2 P) ∧
      ∀ᵐ ω ∂P, ∀ S, f (Y S ω) - f (Y 0 ω) = finiteItoDriverSum I Finset.univ S ω +
        ∫ r in Ioc (0 : ℝ) (S : ℝ),
          symmetricJacobiGeneratorExtension n a b θ f (Y r.toNNReal ω) := by
  obtain ⟨X,W,hsol,Y,_hYdef,hYa,hY0,hcommon,_hinc⟩ := exists_weak_start_jacobi_path_limit
    n B hB ℱ hBa hind hcross hjoint a b θ ha hb hθ x
  have hXcube (k) : ∀ᵐ ω ∂P, ∀ t, X k t ω ∈ Icc (0 : Fin n → ℝ) 1 :=
    (hsol k).2.2.2.1.mono fun _ h t => (h t).1
  have hsep (k) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (X k r.toNNReal ω) := by
    filter_upwards [(hsol k).2.2.2.1] with ω h
    exact Eventually.of_forall fun r => (h r.toNNReal).2.injective
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hcommon.mono fun _ h => h.1
  have hYcube : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1 :=
    hcommon.mono fun _ h t => (h.2 t).1.2
  have hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)) :=
    hcommon.mono fun _ h t => (h.2 t).2
  refine ⟨Y,hYa,hYc,hY0,hcommon.mono (fun _ h t => (h.2 t).1),?_⟩
  intro f hf hsym
  obtain ⟨I,hI,hIm,hIc,hI2,hIF⟩ := jacobi_symmetric_C2_ito_of_source_limit n a b θ
    B hB ℱ hBa hind hcross hjoint X (fun k => (hsol k).1)
    (fun k => (hsol k).2.1) hXcube hsep
    (fun k => (hsol k).2.2.2.2.2.2.2.1)
    (fun k => (hsol k).2.2.2.2.2.2.2.2.2)
    Y hYa hYc hYcube hlim f hf hsym
  exact ⟨I,hI,hIm,hIc,hI2,hIF⟩

end LaguerreGeneral.Internal
