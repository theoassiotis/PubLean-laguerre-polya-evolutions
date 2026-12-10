module

public import LaguerreEvolution.Internal.RegularizedJacobiNoiseEnergy
public import LaguerreEvolution.Internal.SynchronousItoDifference
import Mathlib.Tactic

/-! Actual centered noise-difference martingales for regularized Jacobi SDE
pairs, with global residual equations and uniform finite-horizon energy thresholds. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma regularized_jacobi_uniform_noise_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (d : ℕ) (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ : ℝ) (hδ : 0 < δ) (T : ℝ≥0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε η : ℝ, 0 ≤ ε → 0 ≤ η → ε ≤ τ → η ≤ τ →
    ∀
    (X Y : ℝ≥0 → Ω → Fin d → ℝ)
    (_hXa : StronglyAdapted ℱ X) (_hYa : StronglyAdapted ℱ Y)
    (_hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (_hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (_hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (_hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (_hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiNoiseRegularization ε (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization d a b θ δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (_hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiNoiseRegularization η (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization d a b θ δ (Y r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H), (X 0=ᵐ[P] Y 0) → ∀ i : Fin d,
      ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiNoiseRegularization ε (X t ω i)-jacobiNoiseRegularization η (Y t ω i)) S ∧
          I S=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (I 0=ᵐ[P] fun _ => 0) ∧ (∀ S, (∫ ω,I S ω ∂P)=0) ∧
        (∀ᵐ ω ∂P, ∀ S, X S ω i-Y S ω i=
          (∫ r in Ioc (0 : ℝ) (S : ℝ),
            jacobiDriftRegularization d a b θ δ (X r.toNNReal ω) i-
            jacobiDriftRegularization d a b θ δ (Y r.toNNReal ω) i)+I S ω) ∧
        ∀ t : ℝ≥0, t ≤ T → (∫ ω,I t ω^2 ∂P)<ρ := by
  let R := ρ/(48*((T : ℝ)+1))
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨τ₀,hτ₀,hcmp⟩ := regularized_jacobi_vector_uniform_l1_cauchy
    d B hB ℱ hBa hind a b θ δ hδ T R hR
  refine ⟨min τ₀ R,lt_min hτ₀ hR,?_⟩
  intro ε η hε hη he hh X Y hXa hYa hXc hYc hX hY hXI hYI h0 i
  have he₀ : ε ≤ τ₀ := he.trans (min_le_left _ _)
  have hh₀ : η ≤ τ₀ := hh.trans (min_le_left _ _)
  have heR : ε ≤ R := he.trans (min_le_right _ _)
  have hhR : η ≤ R := hh.trans (min_le_right _ _)
  have hsmall := hcmp ε η hε hη he₀ hh₀ X Y hXa hYa hXc hYc hX hY hXI hYI h0
  have hxi : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hyi : StronglyAdapted ℱ (fun t ω => Y t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hYa t)
  have hxc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω i) :=
    hXc.mono fun _ h => (continuous_apply i).comp h
  have hyc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω i) :=
    hYc.mono fun _ h => (continuous_apply i).comp h
  obtain ⟨I,hIa,hIm,hIc,hI2,hIH,hI0,hmean,henergy⟩ := exists_regularized_jacobi_noise_difference_energy
    (hB i) ℱ (hBa i) (hind i) ε η hε hη (fun t ω => X t ω i) (fun t ω => Y t ω i)
    hxi hyi hxc hyc (hX.mono fun _ h t => ⟨(h t).1 i,(h t).2 i⟩)
    (hY.mono fun _ h t => ⟨(h t).1 i,(h t).2 i⟩)
  have hrow := jacobiDriftRegularization_lipschitz d a b θ δ hδ i
  have hdx : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiDriftRegularization d a b θ δ (X r.toNNReal ω) i) volume s t := by
    filter_upwards [hXc] with ω hx s t
    exact ((hrow.continuous.comp hx).comp continuous_real_toNNReal).intervalIntegrable s t
  have hdy : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiDriftRegularization d a b θ δ (Y r.toNNReal ω) i) volume s t := by
    filter_upwards [hYc] with ω hy s t
    exact ((hrow.continuous.comp hy).comp continuous_real_toNNReal).intervalIntegrable s t
  let Z := fun t ω => (X t ω i-Y t ω i)-(X 0 ω i-Y 0 ω i)-
    ∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiDriftRegularization d a b θ δ (X r.toNNReal ω) i-
      jacobiDriftRegularization d a b θ δ (Y r.toNNReal ω) i
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hxc,hyc,hdx,hdy] with ω hx hy hdxω hdyω
    exact ((hx.sub hy).sub continuous_const).sub (timeIntegralPrimitive_continuous _
      (fun s t => (hdxω s t).sub (hdyω s t)))
  have hsub := scalar_ito_representation_sub (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
    (fun t ω => X t ω i) (fun t ω => Y t ω i)
    (fun t ω => jacobiDriftRegularization d a b θ δ (X t ω) i)
    (fun t ω => jacobiDriftRegularization d a b θ δ (Y t ω) i)
    (fun t ω => jacobiNoiseRegularization ε (X t ω i))
    (fun t ω => jacobiNoiseRegularization η (Y t ω i)) hdx hdy (hXI i) (hYI i)
  have heq (S : ℝ≥0) : I S=ᵐ[P] Z S := by
    obtain ⟨H,hH,hI⟩ := hIH S
    obtain ⟨G,hG,hZ⟩ := hsub S
    have hGH : G=H := Subtype.ext (Lp.ext (hG.trans hH.symm))
    rw [hGH] at hZ
    exact hI.trans hZ.symm
  have hcommon := continuous_process_indistinguishable I Z hIc hZc heq
  refine ⟨I,hIa,hIm,hIc,hI2,hIH,hI0,hmean,?_,?_⟩
  · filter_upwards [hcommon,h0] with ω hc hzero S
    have h := hc S
    change I S ω=(X S ω i-Y S ω i)-(X 0 ω i-Y 0 ω i)-_ at h
    rw [congrFun hzero i,sub_self,sub_zero] at h
    linarith only [h]
  · intro t ht
    have hU (s : ℝ≥0) : Integrable (fun ω => ∑ j,|X s ω j-Y s ω j|) P :=
      unitCube_l1_distance_integrable P d (X s) (Y s) ((hXa s).mono (ℱ.le s))
        ((hYa s).mono (ℱ.le s)) (hX.mono fun _ h => h s) (hY.mono fun _ h => h s)
    have hcoord (s : ℝ≥0) (hs : s ≤ T) : (∫ ω,|X s ω i-Y s ω i| ∂P) ≤ R := by
      have h := integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg (X s ω i-Y s ω i)) (hU s)
        (Eventually.of_forall fun ω => Finset.single_le_sum
          (fun j _ => abs_nonneg (X s ω j-Y s ω j)) (Finset.mem_univ i))
      exact h.trans (hsmall s hs).le
    have hint : (∫ r in Ioc (0 : ℝ) (t : ℝ),(∫ ω,|X r.toNNReal ω i-Y r.toNNReal ω i| ∂P)) ≤ R*t := by
      have h := integral_mono_of_nonneg (μ:=volume.restrict (Ioc (0 : ℝ) (t : ℝ)))
        (Eventually.of_forall fun r => integral_nonneg fun ω => abs_nonneg (X r.toNNReal ω i-Y r.toNNReal ω i))
        (integrable_const R) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact hcoord r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht))
      rw [setIntegral_const,Real.volume_real_Ioc_of_le t.coe_nonneg,sub_zero,smul_eq_mul] at h
      simpa only [mul_comm] using h
    have hRid : 48*((T : ℝ)+1)*R=ρ := by dsimp only [R]; field_simp
    have hfinal : 36*R*T<ρ := by nlinarith only [hRid,hR,mul_nonneg hR.le T.coe_nonneg]
    calc
      _ ≤ 12*(R*t)+12*(ε+η)*t := by linarith only [henergy t,hint]
      _ ≤ 36*R*T := by
        have hsum : ε+η ≤ 2*R := by linarith only [heR,hhR]
        have h1 := mul_le_mul_of_nonneg_right hsum t.coe_nonneg
        have h2 := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ T from ht) hR.le
        nlinarith only [h1,h2]
      _ < _ := hfinal

end LaguerreGeneral.Internal
