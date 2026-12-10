module

public import LaguerreEvolution.Internal.LaguerreTraceExpectation
public import LaguerreEvolution.Internal.LaguerreAbsoluteDifferenceIto
public import LaguerreEvolution.Internal.BrownianTaylorRemainderLimit
import Mathlib.Tactic

/-! Actual canonical noises of a weak-start Laguerre path limit. Product Fatou
produces its finite energy; own terminal isometries and the source square-root
estimate give quantitative mean-square convergence of the original noises. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_laguerre_weak_limit_noise
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k)) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXn : ∀ k, ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i)
    (hYn : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i)
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hWH : ∀ k i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => laguerreItoDiffusion (X k t ω i)) T ∧
      (fun ω => W k T ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (C : ℝ≥0 → ℝ)
    (hbound : ∀ k i T, (∫ z, horizonIntegrand
      (fun t ω => laguerreItoDiffusion (X k t ω i)) T z ^ 2 ∂volume.prod P) ≤ C T)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (herror : ∀ k t, Integrable (fun ω => ∑ i, |X k t ω i-Y t ω i|) P ∧
      (∫ ω, ∑ i, |X k t ω i-Y t ω i| ∂P) ≤ e k) :
    ∃ J : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => laguerreItoDiffusion (Y t ω i)) T ∧
          (fun ω => J T ω i) =ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => J 0 ω i) =ᵐ[P] fun _ => 0) ∧
        (∀ T, (∫ ω, J T ω i ∂P) = 0) ∧
        ∀ T, (∫ ω, J T ω i ^ 2 ∂P) ≤ C T) ∧
      (∀ i, ∃ (hKa : StronglyAdapted ℱ (fun t ω => laguerreItoDiffusion (Y t ω i)))
        (hKc : ∀ᵐ ω ∂P, Continuous (fun t => laguerreItoDiffusion (Y t ω i))),
        (fun t ω => J t ω i) = continuousLocalIto (hB i) ℱ (hBa i) (hind i)
          (fun t ω => laguerreItoDiffusion (Y t ω i)) hKa hKc) ∧
      (∀ i T, Integrable (fun z => horizonIntegrand
        (fun t ω => laguerreItoDiffusion (Y t ω i)) T z ^ 2) (volume.prod P) ∧
        (∫ z, horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) T z ^ 2
          ∂volume.prod P) ≤ C T) ∧
      ∀ i T,
        (∀ k, (∫ ω, (W k T ω i-J T ω i)^2 ∂P) ≤ 4*(T : ℝ)*e k) ∧
        Tendsto (fun k => ∫ ω, (W k T ω i-J T ω i)^2 ∂P) atTop (𝓝 0) ∧
        TendstoInMeasure P (fun k ω => W k T ω i) atTop (fun ω => J T ω i) := by
  let K := fun i t ω => laguerreItoDiffusion (Y t ω i)
  have hKa (i) : StronglyAdapted ℱ (K i) := fun t =>
    laguerreItoDiffusion_continuous.comp_stronglyMeasurable
      ((continuous_apply i).comp_stronglyMeasurable (hYa t))
  have hKc (i) : ∀ᵐ ω ∂P, Continuous (fun t => K i t ω) :=
    hYc.mono fun _ hc => laguerreItoDiffusion_continuous.comp ((continuous_apply i).comp hc)
  have hXE (k i T) : Integrable (fun z => horizonIntegrand
      (fun t ω => laguerreItoDiffusion (X k t ω i)) T z ^ 2) (volume.prod P) := by
    obtain ⟨H,hH,_hW⟩ := hWH k i T
    exact ((Lp.memLp H.val).ae_eq hH).integrable_sq
  have hYE (i) : ∀ T, Integrable (fun z => horizonIntegrand (K i) T z ^ 2) (volume.prod P) ∧
      (∫ z, horizonIntegrand (K i) T z ^ 2 ∂volume.prod P) ≤ C T := by
    apply finite_horizon_noise_energy_of_ae_limit ℱ
      (fun k t ω => laguerreItoDiffusion (X k t ω i)) (K i)
      (fun k T => hXE k i T) C (fun k T => hbound k i T)
    filter_upwards [hconv] with ω hc t
    exact (laguerreItoDiffusion_continuous.tendsto _).comp
      (((continuous_apply i).tendsto _).comp (hc t))
  let I := fun i => continuousLocalIto (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i)
  let J := fun t ω i => I i t ω
  have hIa (i) : StronglyAdapted ℱ (I i) :=
    (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i)).1
  have hIc (i) : ∀ᵐ ω ∂P, Continuous (fun t => I i t ω) :=
    (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i)).2.1
  have hIm (i) : Martingale (I i) ℱ P :=
    continuousLocalIto_martingale_of_finiteEnergy (hB i) ℱ (hBa i) (hind i)
      (K i) (hKa i) (hKc i) (fun T => (hYE i T).1)
  have hI2 (i T) : MemLp (I i T) 2 P :=
    continuousLocalIto_memLp_of_finiteEnergy (hB i) ℱ (hBa i) (hind i)
      (K i) (hKa i) (hKc i) T (hYE i T).1
  have hIH (i) := continuousLocalIto_own_terminal_of_finiteEnergy (hB i) ℱ (hBa i) (hind i)
    (K i) (hKa i) (hKc i) (fun T => (hYE i T).1)
  have hmean (i) := continuousLocalIto_zero_mean_of_finiteEnergy (hB i) ℱ (hBa i) (hind i)
    (K i) (hKa i) (hKc i) (fun T => (hYE i T).1)
  have hIE (i T) : (∫ ω, I i T ω ^ 2 ∂P) ≤ C T := by
    obtain ⟨H,hH,hI⟩ := hIH i T
    calc
      _ = ∫ ω, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H ω ^ 2 ∂P :=
        integral_congr_ae (hI.mono fun _ h => congrArg (fun q : ℝ => q^2) h)
      _ = ∫ z, H.val z ^ 2 ∂volume.prod P :=
        itoTerminalIsometry_energy (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H
      _ = ∫ z, horizonIntegrand (K i) T z ^ 2 ∂volume.prod P :=
        integral_congr_ae (hH.mono fun _ h => congrArg (fun q : ℝ => q^2) h)
      _ ≤ C T := (hYE i T).2
  have hJa : StronglyAdapted ℱ J := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.stronglyMeasurable (Measurable.of_eval fun i => (hIa i t).measurable)
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) := by
    filter_upwards [ae_all_iff.mpr hIc] with ω hc
    exact continuous_pi fun i => hc i
  refine ⟨J,hJa,hJc,?_,?_,hYE,?_⟩
  · intro i
    exact ⟨hIm i,hI2 i,hIH i,
      continuousLocalIto_zero_time (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i),
      hmean i,hIE i⟩
  · intro i
    exact ⟨hKa i,hKc i,rfl⟩
  · intro i T
    have hpoint (k t) : (∫ ω, (laguerreItoDiffusion (X k t ω i)-K i t ω)^2 ∂P) ≤ 4*e k := by
      have hqm : AEStronglyMeasurable
          (fun ω => (laguerreItoDiffusion (X k t ω i)-K i t ω)^2) P :=
        (((laguerreItoDiffusion_continuous.comp_stronglyMeasurable
          ((continuous_apply i).comp_stronglyMeasurable ((hXa k t).mono (ℱ.le t)))).sub
          ((hKa i t).mono (ℱ.le t))).aestronglyMeasurable).pow 2
      have hb : ∀ᵐ ω ∂P, (laguerreItoDiffusion (X k t ω i)-K i t ω)^2 ≤
          4*(∑ j, |X k t ω j-Y t ω j|) := by
        filter_upwards [hXn k,hYn] with ω hx hy
        exact (laguerreItoDiffusion_sub_sq_le _ _ (hx t i) (hy t i)).trans
          (mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (fun j _ => abs_nonneg (X k t ω j-Y t ω j)) (Finset.mem_univ i)) (by norm_num))
      have hqi : Integrable (fun ω => (laguerreItoDiffusion (X k t ω i)-K i t ω)^2) P := by
        apply ((herror k t).1.const_mul 4).mono' hqm
        filter_upwards [hb] with ω h
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact h
      have h := integral_mono_ae hqi ((herror k t).1.const_mul 4) hb
      rw [integral_const_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_left (herror k t).2 (by norm_num))
    have hmsbound (k) : (∫ ω, (W k T ω i-J T ω i)^2 ∂P) ≤ 4*(T : ℝ)*e k := by
      obtain ⟨H,hH,hW⟩ := hWH k i T
      obtain ⟨G,hG,hI⟩ := hIH i T
      rw [ito_terminal_difference_energy_time (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
        (fun t ω => laguerreItoDiffusion (X k t ω i)) (K i) T H G hH hG
        (fun ω => W k T ω i) (I i T) hW hI]
      have h := integral_mono_of_nonneg (μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
        (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (integrable_const (4*e k)) (Eventually.of_forall fun r => hpoint k r.toNNReal)
      rw [setIntegral_const,Real.volume_real_Ioc_of_le T.coe_nonneg,sub_zero,smul_eq_mul] at h
      exact h.trans_eq (by ring)
    have hms : Tendsto (fun k => ∫ ω, (W k T ω i-J T ω i)^2 ∂P) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hmsbound
      simpa only [mul_zero] using he.const_mul (4*(T : ℝ))
    refine ⟨hmsbound,hms,?_⟩
    apply real_tendstoInMeasure_of_mean_square_tendsto _ _ _ hms
    intro k
    obtain ⟨H,_hH,hW⟩ := hWH k i T
    exact ((Lp.memLp _).ae_eq hW.symm).sub (hI2 i T)

end LaguerreGeneral.Internal
