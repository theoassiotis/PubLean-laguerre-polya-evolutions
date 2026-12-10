module

public import LaguerreEvolution.Internal.RegularizedJacobiUniformL1
public import LaguerreEvolution.Internal.ItoCutoffEnergy
import Mathlib.Tactic

/-! Actual original-driver regularized noise-difference martingales and their
time-sliced energy bound. No energy, moment or interchange premise is assumed. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_regularized_jacobi_noise_difference_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (X Y : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : ℝ) 1) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => jacobiNoiseRegularization ε (X t ω)-jacobiNoiseRegularization η (Y t ω)) S ∧
        I S=ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      (I 0=ᵐ[P] fun _ => 0) ∧ (∀ S, (∫ ω,I S ω ∂P)=0) ∧
      ∀ S, (∫ ω,I S ω^2 ∂P) ≤
        12*(∫ r in Ioc (0 : ℝ) (S : ℝ), (∫ ω,|X r.toNNReal ω-Y r.toNNReal ω| ∂P))+
          12*(ε+η)*S := by
  let K := fun t ω => jacobiNoiseRegularization ε (X t ω)-jacobiNoiseRegularization η (Y t ω)
  have hKa : StronglyAdapted ℱ K := fun t =>
    ((jacobiNoiseRegularization_continuous ε).comp_stronglyMeasurable (hXa t)).sub
      ((jacobiNoiseRegularization_continuous η).comp_stronglyMeasurable (hYa t))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hXc,hYc] with ω hx hy
    exact ((jacobiNoiseRegularization_continuous ε).comp hx).sub
      ((jacobiNoiseRegularization_continuous η).comp hy)
  have hKb (t ω) : ‖K t ω‖ ≤ (2 : ℝ) := (norm_sub_le _ _).trans (by
    linarith only [jacobiNoiseRegularization_bound ε hε (X t ω),jacobiNoiseRegularization_bound η hη (Y t ω)])
  obtain ⟨I,hIa,hIm,hIc,hI2,hIH⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind
    K hKa hKc 2 (Eventually.of_forall fun ω t => hKb t ω)
  have hI0 : I 0=ᵐ[P] fun _ => 0 := by
    obtain ⟨H,hH,hI⟩ := hIH 0
    exact hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind K H hH)
  have hmean (S : ℝ≥0) : (∫ ω,I S ω ∂P)=0 := by
    have hm := hIm.setIntegral_eq (show (0 : ℝ≥0) ≤ S from bot_le) (s:=univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae hI0).trans (integral_zero Ω ℝ))
  refine ⟨I,hIa,hIm,hIc,hI2,hIH,hI0,hmean,?_⟩
  intro S
  let U := fun t ω => |X t ω-Y t ω|
  let Q := fun t ω => K t ω^2
  have hUm (t : ℝ≥0) : AEStronglyMeasurable (U t) P :=
    continuous_abs.comp_aestronglyMeasurable (((hXa t).mono (ℱ.le t)).aestronglyMeasurable.sub
      ((hYa t).mono (ℱ.le t)).aestronglyMeasurable)
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := by
    filter_upwards [hXc,hYc] with ω hx hy
    exact (hx.sub hy).abs
  have hUb : ∀ᵐ ω ∂P, ∀ t, ‖U t ω‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    filter_upwards [hX,hY] with ω hx hy t
    rw [Real.norm_eq_abs,abs_abs]
    change |X t ω-Y t ω| ≤ (1 : ℝ)
    exact abs_le.mpr ⟨by linarith only [(hx t).1,(hy t).2],by linarith only [(hx t).2,(hy t).1]⟩
  have hUi (t : ℝ≥0) : Integrable (U t) P :=
    (integrable_const (1 : ℝ)).mono' (hUm t) (hUb.mono fun _ h => h t)
  have hQm (t : ℝ≥0) : AEStronglyMeasurable (Q t) P :=
    (((hKa t).mono (ℱ.le t)).aestronglyMeasurable).pow 2
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := hKc.mono fun _ h => h.pow 2
  have hQb : ∀ᵐ ω ∂P, ∀ t, ‖Q t ω‖ ≤ ((4 : ℝ≥0) : ℝ) := by
    apply Eventually.of_forall
    intro ω t
    simpa only [Q,norm_pow,NNReal.coe_ofNat,show (2 : ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (norm_nonneg _) (hKb t ω) 2
  have hQi (t : ℝ≥0) : Integrable (Q t) P :=
    (integrable_const (4 : ℝ)).mono' (hQm t) (hQb.mono fun _ h => h t)
  have hD := bounded_process_expectation_continuous U hUm hUc 1 hUb
  have hE := bounded_process_expectation_continuous Q hQm hQc 4 hQb
  have hpoint (t : ℝ≥0) : (∫ ω,Q t ω ∂P) ≤ 12*(∫ ω,U t ω ∂P)+12*(ε+η) := by
    have h := integral_mono (hQi t) (((hUi t).const_mul 12).add (integrable_const (12*(ε+η))))
      (fun ω => jacobiNoiseRegularization_cross_sub_sq_le ε η hε hη (X t ω) (Y t ω))
    simp only [Pi.add_apply] at h
    rw [integral_add ((hUi t).const_mul _) (integrable_const _),integral_const_mul,integral_const] at h
    simpa only [probReal_univ,one_smul] using h
  have hEi : IntegrableOn (fun r : ℝ => ∫ ω,Q r.toNNReal ω ∂P) (Ioc (0 : ℝ) (S : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp
      ((hE.comp continuous_real_toNNReal).intervalIntegrable 0 S)
  have hDi : IntegrableOn (fun r : ℝ => ∫ ω,U r.toNNReal ω ∂P) (Ioc (0 : ℝ) (S : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp
      ((hD.comp continuous_real_toNNReal).intervalIntegrable 0 S)
  obtain ⟨H,hH,hI⟩ := hIH S
  calc
    _ = ∫ r in Ioc (0 : ℝ) (S : ℝ),∫ ω,Q r.toNNReal ω ∂P := by
      rw [integral_congr_ae (hI.mono fun _ h => congrArg (fun z : ℝ => z^2) h)]
      exact ito_terminal_cutoff_energy_time hB.toIsPreBrownianReal ℱ hBa hind K S H hH
    _ ≤ ∫ r in Ioc (0 : ℝ) (S : ℝ),12*(∫ ω,U r.toNNReal ω ∂P)+12*(ε+η) :=
      integral_mono hEi ((hDi.const_mul 12).add (integrable_const _)) (fun r => hpoint r.toNNReal)
    _ = _ := by
      rw [integral_add (hDi.const_mul _) (integrable_const _),integral_const_mul,setIntegral_const,
        Real.volume_real_Ioc_of_le S.coe_nonneg,sub_zero,smul_eq_mul]
      ring

end LaguerreGeneral.Internal
