import ISDE.Finite.SymmetricCoreGeneratorLimit
import ISDE.Finite.ContinuousClosedExitMartingale
import ISDE.Finite.PhysicalSymmetricGenerator

/-! The stopped martingale passage in Proposition 3.7 on compact prefixes
in the strict chamber. The entrance problem for arbitrary laws is separate. -/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Interval NNReal Topology ZeroAtInfty

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

/-- The continuous compensator test of (80), with the actual extension
of the symmetric generator on closed rows. -/
noncomputable def symmetricCoreResidual (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (t : Time) (p : Path (WFin N)) : ℝ :=
  f (p t).val - f (p 0).val - ∫ r in (0:ℝ)..(t:ℝ), symmetricGeneratorExtension η f (p r.toNNReal).val

/-- The martingale tests of Proposition 3.7 in the canonical natural filtration. -/
def IsFiniteSymmetricMartingaleProblem (η : ℝ) (x : WFin N) (μ : ProbabilityMeasure (Path (WFin N))) : Prop :=
  timeLaw μ 0 = diracProba x ∧
    ∀ f : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ (σ : Equiv.Perm (Fin N)) z, f (z ∘ σ) = f z) →
      Martingale (symmetricCoreResidual η f) pathFiltration μ.toMeasure

private theorem martingale_capAtTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {M : Time → Ω → ℝ} (hM : Martingale M ℱ P) (T : Time) :
    Martingale (fun t => M (min t T)) ℱ P := by
  apply martingale_of_setIntegral_eq ℱ _
    (fun t => (hM.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left _ _)))
    (fun t => hM.integrable (min t T))
  intro s t hst A hA
  by_cases hs : s ≤ T
  · rw [min_eq_left hs]
    exact (hM.setIntegral_eq (le_min hst hs) hA).symm
  · rw [min_eq_right (le_of_not_ge hs), min_eq_right ((le_of_not_ge hs).trans hst)]

private theorem symmetricCoreResidual_continuous (η : ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (p : Path (WFin N)) : Continuous (fun t => symmetricCoreResidual η f t p) := by
  have h : Continuous (fun r : ℝ => symmetricGeneratorExtension η f (p r.toNNReal).val) :=
    (continuous_symmetricGeneratorExtension η f hf).comp
      (continuous_subtype_val.comp (p.continuous.comp continuous_real_toNNReal))
  exact ((hf.continuous.comp (continuous_subtype_val.comp p.continuous)).sub continuous_const).sub
    ((intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable a b) 0).comp continuous_subtype_val)

private theorem symmetricCoreResidual_capped_bound (η : ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) z, f (z ∘ σ) = f z) (T : Time) :
    ∃ C : ℝ, ∀ t (p : Path (WFin N)), ‖symmetricCoreResidual η f (min t T) p‖ ≤ C := by
  let v := finiteSymmetricTestC0 f hf.continuous hK
  let g := symmetricGeneratorC0 η f hf hsym hK
  refine ⟨2*‖v.toBCF‖+‖g.toBCF‖*(T:ℝ),?_⟩
  intro t p
  let s := min t T
  have hs : (s:ℝ) ≤ T := min_le_right t T
  have h₁ : ‖f (p s).val‖ ≤ ‖v.toBCF‖ := v.toBCF.norm_coe_le_norm (p s)
  have h₂ : ‖f (p 0).val‖ ≤ ‖v.toBCF‖ := v.toBCF.norm_coe_le_norm (p 0)
  have h₃ := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (s:ℝ))
    (C := ‖g.toBCF‖) (f := fun r : ℝ => symmetricGeneratorExtension η f (p r.toNNReal).val)
    (fun r _ => g.toBCF.norm_coe_le_norm (p r.toNNReal))
  rw [sub_zero,abs_of_nonneg s.coe_nonneg] at h₃
  calc
    _ ≤ ‖f (p s).val‖ + ‖f (p 0).val‖ +
        ‖∫ r in (0:ℝ)..(s:ℝ), symmetricGeneratorExtension η f (p r.toNNReal).val‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖v.toBCF‖ + ‖v.toBCF‖ + ‖g.toBCF‖*(s:ℝ) := add_le_add (add_le_add h₁ h₂) h₃
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hs (norm_nonneg g.toBCF)]

private noncomputable def strictCoreStoppedResidual (η : ℝ) (g : (Fin N → ℝ) → ℝ)
    (ρ : Path (WFin N) → Time) (t : Time) (p : Path (WFin N)) : ℝ :=
  g (p (min t (ρ p))).val - g (p 0).val - ∫ r in (0:ℝ)..((min t (ρ p) : Time):ℝ),
    unscaledInteractingGenerator η g (p r.toNNReal).val

private theorem exists_martingale_of_ae_tendsto_with_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (Z : ℕ → Time → Ω → ℝ) (hZ : ∀ n, Martingale (Z n) ℱ P)
    (R : Time → Ω → ℝ)
    (hlim : ∀ᵐ p ∂P, ∀ t, Tendsto (fun n => Z n t p) atTop (𝓝 (R t p)))
    (B : ℝ) (hDom : ∀ᶠ n in atTop, ∀ᵐ p ∂P, ∀ t, ‖Z n t p‖ ≤ B) :
    ∃ M : Time → Ω → ℝ, Martingale M ℱ P ∧ ∀ᵐ p ∂P, ∀ t, M t p = R t p := by
  let M (t : Time) (p : Ω) := limUnder atTop (fun n => Z n t p)
  have hMa : StronglyAdapted ℱ M := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder (fun n => (hZ n).stronglyAdapted t)
  have hMe : ∀ᵐ p ∂P, ∀ t, M t p = R t p := hlim.mono fun _ h t => (h t).limUnder_eq
  have hZto : ∀ᵐ p ∂P, ∀ t, Tendsto (fun n => Z n t p) atTop (𝓝 (M t p)) := by
    filter_upwards [hlim,hMe] with p h₁ h₂ t
    rw [h₂ t]
    exact h₁ t
  have hMb (t : Time) : ∀ᵐ p ∂P, ‖M t p‖ ≤ B := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp hDom
    filter_upwards [hZto, ae_all_iff.mpr (fun n => (hk (n+k) (Nat.le_add_left k n)))] with p hto hp
    exact le_of_tendsto ((hto t).norm.comp (tendsto_add_atTop_nat k))
      (Eventually.of_forall fun n => hp n t)
  have hm (t : Time) : AEStronglyMeasurable (M t) P :=
    ((hMa t).mono (ℱ.le t)).aestronglyMeasurable
  refine ⟨M,?_,hMe⟩
  apply martingale_of_setIntegral_eq ℱ _ hMa (fun t => (integrable_const B).mono' (hm t) (hMb t))
  intro s t hst E hE
  have hI (u : Time) : Tendsto (fun n => ∫ p in E, Z n u p ∂P) atTop (𝓝 (∫ p in E, M u p ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun n => ((hZ n).integrable u).aestronglyMeasurable.mono_ac Measure.restrict_le_self.absolutelyContinuous)
      (hDom.mono fun _ h => (ae_restrict_of_ae (h.mono fun _ hp => hp u))) (integrable_const _)
      (ae_restrict_of_ae (hZto.mono fun _ hp => hp u))
  exact tendsto_nhds_unique (hI t) ((hI s).congr fun n => (hZ n).setIntegral_eq hst hE)

set_option maxHeartbeats 1800000 in
/-- Any solution of the symmetric martingale problem has the stopped
coordinate-test martingales on a compact prefix in the strict chamber.
The stopped process agrees with the literal formal compensator simultaneously
at every time on one conull event. -/
theorem exists_stopped_formalMartingale_of_symmetricCore
    {η : ℝ} {x : WFin N} {μ : ProbabilityMeasure (Path (WFin N))}
    (hMP : IsFiniteSymmetricMartingaleProblem η x μ)
    (g : (Fin N → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
    (q : Time → Path (WFin N) → ℝ) (hqa : StronglyAdapted pathFiltration q)
    (hqc : ∀ᵐ p ∂μ.toMeasure, Continuous (fun t => q t p)) (T : Time)
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hKS : K ⊆ {z | StrictAnti z})
    (hStay : ∀ᵐ p ∂μ.toMeasure, ∀ t ≤ boundedClosedExitTime q T p, (p t).val ∈ K) :
    ∃ M : Time → Path (WFin N) → ℝ, Martingale M pathFiltration μ.toMeasure ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        M t p = g (p (min t (boundedClosedExitTime q T p))).val - g (p 0).val -
          ∫ r in (0:ℝ)..((min t (boundedClosedExitTime q T p) : Time):ℝ),
            unscaledInteractingGenerator η g (p r.toNNReal).val := by
  let P := μ.toMeasure
  let ρ := boundedClosedExitTime q T
  obtain ⟨F,hF,hVal,hGen⟩ := exists_symmetricCoreMollification_generator η g hg hgK
  have hGenK := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hGen.mono hKS)
  have hValK : TendstoUniformlyOn F g atTop K := by
    apply hVal.tendstoUniformlyOn.congr_right
    intro z hz
    exact extensionBySorting_eq (hKS hz).antitone
  let L (n : ℕ) := symmetricGeneratorExtension η (F n)
  let l := unscaledInteractingGenerator η g
  have hFC (n : ℕ) : ContDiff ℝ 2 (F n) := (hF n).1.of_le (by simp)
  have hLc (n : ℕ) : Continuous (L n) := continuous_symmetricGeneratorExtension η (F n) (hFC n)
  have hLU : TendstoUniformlyOn L l atTop K := hGenK.congr (.of_forall fun n z hz =>
    (symmetricGeneratorExtension_eq_unscaledInteractingGenerator η (F n) (hFC n) (hF n).2.2 z
      (show StrictAnti z from hKS hz).injective).symm)
  let A (n : ℕ) (t : Time) := symmetricCoreResidual η (F n) (min t T)
  let Z (n : ℕ) := closedExitStopped q T (A n)
  have hAc (n : ℕ) (p : Path (WFin N)) : Continuous (fun t => A n t p) :=
    (symmetricCoreResidual_continuous η (hFC n) p).comp (continuous_id.min continuous_const)
  have hAm (n : ℕ) : Martingale (A n) pathFiltration P :=
    martingale_capAtTime (hMP.2 (F n) (hF n).1 (hF n).2.1 (hF n).2.2) T
  have hZm (n : ℕ) : Martingale (Z n) pathFiltration P := by
    obtain ⟨C,hC⟩ := symmetricCoreResidual_capped_bound η (hFC n) (hF n).2.1 (hF n).2.2 T
    exact martingale_closedExitStopped pathFiltration q hqa hqc T (A n) (hAm n)
      (Eventually.of_forall (hAc n)) C (Eventually.of_forall fun p t => hC t p)
  have hZe (n : ℕ) : ∀ᵐ p ∂P, ∀ t, Z n t p = symmetricCoreResidual η (F n) (min t (ρ p)) p := by
    filter_upwards [ae_closedExitStopped_eq q T hqc (A n) (Eventually.of_forall (hAc n))] with p hp t
    rw [show Z n t p = _ from hp t]
    change symmetricCoreResidual η (F n) (min (min t (ρ p)) T) p = _
    rw [min_eq_left ((min_le_right _ _).trans (boundedClosedExitTime_le q T p))]
  let R := strictCoreStoppedResidual η g ρ
  have hZlim : ∀ᵐ p ∂P, ∀ t, Tendsto (fun n => Z n t p) atTop (𝓝 (R t p)) := by
    filter_upwards [hStay,ae_all_iff.mpr hZe] with p hp hZ t
    let b := min t (ρ p)
    have hb : b ≤ ρ p := min_le_right _ _
    let e (u : ℝ) := (p u.toNNReal).val
    have hB : [[(0:ℝ),(b:ℝ)]] ⊆ e ⁻¹' K := by
      rw [uIcc_of_le b.coe_nonneg]
      exact fun u hu => hp u.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hb)
    have hI : Tendsto (fun n => ∫ u in (0:ℝ)..(b:ℝ), L n (e u)) atTop
        (𝓝 (∫ u in (0:ℝ)..(b:ℝ), l (e u))) := by
      apply ((hLU.comp e).mono hB).tendsto_intervalIntegral_of_continuousOn
      exact Eventually.of_forall fun n => ((hLc n).comp (continuous_subtype_val.comp
        (p.continuous.comp continuous_real_toNNReal))).continuousOn
    exact (((hValK.tendsto_at (hp b hb)).sub (hValK.tendsto_at (hp 0 zero_le))).sub hI).congr
      fun n => (hZ n t).symm
  obtain ⟨C,hC⟩ := hK.bddAbove_image hg.continuous.norm.continuousOn
  have hlC : ContinuousOn l K := hLU.continuousOn (Frequently.of_forall fun n => (hLc n).continuousOn)
  obtain ⟨D,hD⟩ := hK.bddAbove_image hlC.norm
  let B := 2*(max C 0+1) + (max D 0+1)*(T:ℝ)
  have hFB : ∀ᶠ n in atTop, ∀ z ∈ K, ‖F n z‖ ≤ max C 0+1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn hValK).eventually_forall_le
      (show C < max C 0+1 by linarith [le_max_left C 0]) (fun z hz => hC (mem_image_of_mem _ hz))
  have hLB : ∀ᶠ n in atTop, ∀ z ∈ K, ‖L n z‖ ≤ max D 0+1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn hLU).eventually_forall_le
      (show D < max D 0+1 by linarith [le_max_left D 0]) (fun z hz => hD (mem_image_of_mem _ hz))
  have hDom : ∀ᶠ n in atTop, ∀ᵐ p ∂P, ∀ t, ‖Z n t p‖ ≤ B := by
    filter_upwards [hFB,hLB] with n hFn hLn
    filter_upwards [hStay,hZe n] with p hp he t
    rw [he t]
    let b := min t (ρ p)
    have hb₁ : b ≤ ρ p := min_le_right _ _
    have hb₂ : (b:ℝ) ≤ (T:ℝ) := hb₁.trans (boundedClosedExitTime_le q T p)
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (b:ℝ))
      (C := max D 0+1) (f := fun r : ℝ => L n (p r.toNNReal).val) (by
        intro u hu
        rw [uIoc_of_le b.coe_nonneg] at hu
        exact hLn _ (hp u.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hb₁)))
    rw [sub_zero,abs_of_nonneg b.coe_nonneg] at hI
    calc
      _ ≤ ‖F n (p b).val‖ + ‖F n (p 0).val‖ + ‖∫ u in (0:ℝ)..(b:ℝ), L n (p u.toNNReal).val‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (max C 0+1) + (max C 0+1) + (max D 0+1)*(b:ℝ) :=
        add_le_add (add_le_add (hFn _ (hp b hb₁)) (hFn _ (hp 0 zero_le))) hI
      _ ≤ B := by
        dsimp [B]
        linarith [mul_le_mul_of_nonneg_left hb₂ (by positivity : 0 ≤ max D 0+1)]
  exact exists_martingale_of_ae_tendsto_with_bound pathFiltration Z hZm R hZlim B hDom

end ISDE.Finite
