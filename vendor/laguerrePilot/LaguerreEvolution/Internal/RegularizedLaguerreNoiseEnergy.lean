module

public import LaguerreEvolution.Internal.RegularizedLaguerreUniformL1
public import LaguerreEvolution.Internal.ItoCutoffEnergy
import Mathlib.Tactic

/-! Actual original-driver regularized noise-difference martingales and their
time-sliced energy bound. No energy, moment or interchange premise is assumed. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_regularized_laguerre_noise_difference_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (R ε η : ℝ) (hR : 0 ≤ R) (hε : 0 ≤ ε) (hη : 0 ≤ η) (n : ℕ) (i : Fin n) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hU : ∀ t, Integrable (fun ω => ∑ j, |X t ω j - Y t ω j|) P)
    (hDU : Continuous (fun t => ∫ ω, ∑ j, |X t ω j - Y t ω j| ∂P)) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreNoiseRegularization R ε (X t ω i)-laguerreNoiseRegularization R η (Y t ω i)) S ∧
        I S=ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      (I 0=ᵐ[P] fun _ => 0) ∧ (∀ S, (∫ ω,I S ω ∂P)=0) ∧
      ∀ S, (∫ ω,I S ω^2 ∂P) ≤
        12*(∫ r in Ioc (0 : ℝ) (S : ℝ), (∫ ω,∑ j,|X r.toNNReal ω j-Y r.toNNReal ω j| ∂P))+
          12*(ε+η)*S := by
  let K := fun t ω => laguerreNoiseRegularization R ε (X t ω i)-laguerreNoiseRegularization R η (Y t ω i)
  have hKa : StronglyAdapted ℱ K := fun t =>
    ((laguerreNoiseRegularization_continuous R ε).comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hXa t))).sub
      ((laguerreNoiseRegularization_continuous R η).comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hYa t)))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hXc,hYc] with ω hx hy
    exact ((laguerreNoiseRegularization_continuous R ε).comp ((continuous_apply i).comp hx)).sub
      ((laguerreNoiseRegularization_continuous R η).comp ((continuous_apply i).comp hy))
  have hKb (t ω) : ‖K t ω‖ ≤ (4 * Real.sqrt R : ℝ) := (norm_sub_le _ _).trans (by
    linarith only [laguerreNoiseRegularization_bound R ε hR hε (X t ω i),laguerreNoiseRegularization_bound R η hR hη (Y t ω i)])
  obtain ⟨I,hIa,hIm,hIc,hI2,hIH⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind
    K hKa hKc (⟨4 * Real.sqrt R, by positivity⟩ : ℝ≥0) (Eventually.of_forall fun ω t => hKb t ω)
  have hI0 : I 0=ᵐ[P] fun _ => 0 := by
    obtain ⟨H,hH,hI⟩ := hIH 0
    exact hI.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind K H hH)
  have hmean (S : ℝ≥0) : (∫ ω,I S ω ∂P)=0 := by
    have hm := hIm.setIntegral_eq (show (0 : ℝ≥0) ≤ S from bot_le) (s:=univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae hI0).trans (integral_zero Ω ℝ))
  refine ⟨I,hIa,hIm,hIc,hI2,hIH,hI0,hmean,?_⟩
  intro S
  let U := fun t ω => ∑ j, |X t ω j-Y t ω j|
  let Q := fun t ω => K t ω^2
  have hD := hDU
  have hUi (t : ℝ≥0) : Integrable (U t) P := hU t
  have hQm (t : ℝ≥0) : AEStronglyMeasurable (Q t) P :=
    (((hKa t).mono (ℱ.le t)).aestronglyMeasurable).pow 2
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := hKc.mono fun _ h => h.pow 2
  have hQb : ∀ᵐ ω ∂P, ∀ t, ‖Q t ω‖ ≤ ((⟨(4 * Real.sqrt R)^2, by positivity⟩ : ℝ≥0) : ℝ) := by
    apply Eventually.of_forall
    intro ω t
    simpa only [Q,norm_pow,NNReal.coe_mk] using
      pow_le_pow_left₀ (norm_nonneg _) (hKb t ω) 2
  have hQi (t : ℝ≥0) : Integrable (Q t) P :=
    (integrable_const ((4 * Real.sqrt R)^2 : ℝ)).mono' (hQm t) (hQb.mono fun _ h => h t)
  have hE := bounded_process_expectation_continuous Q hQm hQc (⟨(4 * Real.sqrt R)^2, by positivity⟩ : ℝ≥0) hQb
  have hpoint (t : ℝ≥0) : (∫ ω,Q t ω ∂P) ≤ 12*(∫ ω,U t ω ∂P)+12*(ε+η) := by
    have h := integral_mono (hQi t) (((hUi t).const_mul 12).add (integrable_const (12*(ε+η))))
      (fun ω => (laguerreNoiseRegularization_cross_sub_sq_le R ε η hε hη (X t ω i) (Y t ω i)).trans
        (add_le_add (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => abs_nonneg (X t ω j-Y t ω j)) (Finset.mem_univ i))
            (show 0 ≤ (12 : ℝ) by norm_num)) (le_refl (12 * (ε + η)))))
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
