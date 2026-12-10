import GLNSpde.Entire.HuaPickrellSPDEContourWindow
import GLNSpde.Entire.HuaPickrellFixedContour
import GLNSpde.Entire.HuaPickrellReciprocalRawTests

/-! Continuous versions of the extracted zero tests in the relative
filtration used by the signed particle reconstruction. -/

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

private theorem continuous_hpFixedContourRootDrift_path (s : ℂ) {p : HPJetPath}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).val (roots t))
    (i : ZeroIndex) : Continuous (fun t => hpFixedContourRootDrift s (p t).val (roots t i)) := by
  let u (t : Time) := roots t i
  have hu : Continuous u := (continuous_apply i).comp (continuous_huaPickrellRoots_of_labelsSignedZeros h)
  have hz : Continuous (fun t => (u t : ℂ)) := Complex.continuous_ofReal.comp hu
  have hF : Continuous (fun t => (p t).val) := continuous_subtype_val.comp p.continuous
  have h₁ : Continuous (fun t => deriv (p t).val.val (u t : ℂ)) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp hF).prodMk hz)
  have h₂ : Continuous (fun t => deriv₂ (p t).val.val (u t : ℂ)) :=
    continuous_entire_eval.comp (((continuous_entireDeriv.comp continuous_entireDeriv).comp hF).prodMk hz)
  have hR : Continuous (fun t => (deriv₂ (p t).val.val (u t : ℂ) /
      (2 * deriv (p t).val.val (u t : ℂ))).re) :=
    Complex.continuous_re.comp (h₂.div (h₁.const_mul 2)
      (fun t => mul_ne_zero (by norm_num) ((h t).2.2.2.2.2 i)))
  unfold hpFixedContourRootDrift
  simp only [regularLogDerivative_eq_jetRatio]
  exact (hu.const_mul _).add (((hu.pow 2).const_mul _).mul hR)

private theorem continuous_intervalIntegral_to_time
    {g : Time → ℝ} (hg : Continuous g) (a : Time) :
    Continuous (fun b : Time => ∫ r in (a : ℝ)..(b : ℝ), g r.toNNReal) :=
  (intervalIntegral.continuous_primitive (μ := volume)
    (fun x y => (hg.comp continuous_real_toNNReal).intervalIntegrable x y)
    (a : ℝ)).comp NNReal.continuous_coe

/-- The exact zero residuals and bracket are continuous on every
labelled path when the observation clock is continuous. -/
theorem continuous_hpFixedContourRootTests_path (s : ℂ) {p : HPJetPath}
    (roots : HPJetPath → Time → ZeroIndex → ℝ) (i j : ZeroIndex)
    (a : HPJetPath → Time) (b : Time → HPJetPath → Time) (E : Set HPJetPath)
    (h : ∀ t, labelsSignedZeros (p t).val (roots p t))
    (hb : Continuous (fun t => b t p)) :
    (∀ k, Continuous (fun t => hpFixedContourRootResidual s id roots k a b E t p)) ∧
    Continuous (fun t => hpFixedContourRootCompensator roots i j a b E t p) := by
  have hRoots (k : ZeroIndex) : Continuous (fun t => roots p t k) :=
    (continuous_apply k).comp (continuous_huaPickrellRoots_of_labelsSignedZeros h)
  by_cases he : p ∈ E
  · constructor
    · intro k
      simp only [hpFixedContourRootResidual, indicator_of_mem he, id_eq]
      exact (((hRoots k).comp hb).sub continuous_const).sub
        ((continuous_intervalIntegral_to_time (continuous_hpFixedContourRootDrift_path s h k) (a p)).comp hb)
    · simp only [hpFixedContourRootCompensator, indicator_of_mem he]
      split
      · exact (continuous_intervalIntegral_to_time ((hRoots i).pow 2 |>.const_mul 2) (a p)).comp hb
      · exact continuous_const
  · simp only [hpFixedContourRootResidual, hpFixedContourRootCompensator,
      indicator_of_notMem he, continuous_const, implies_true, and_self]

/-- An almost surely continuous raw martingale has a continuous path
version which remains a martingale in the relative null augmentation. -/
theorem exists_relativeContinuousMartingaleVersion
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {M : Process Ω ℝ} (hM : Martingale M F P)
    (hc : ∀ᵐ p ∂P, Continuous (fun t => M t p)) :
    ∃ V : Ω → Path ℝ, Martingale (fun t p => V p t) (relativeFiltration P F) P ∧
      ∀ᵐ p ∂P, ∀ t, V p t = M t p := by
  obtain ⟨V, hVm, hV⟩ := ISDE.Finite.exists_continuousPath_version 0 M
    (fun t => ((hM.stronglyMeasurable t).mono (F.le t)).measurable) hc
  have hVa := stronglyAdapted_of_measurable_modifications P F (fun t p => V p t)
    (fun t => (ContinuousMap.measurable_eval t).comp hVm)
    (fun t => ⟨M t, hM.stronglyMeasurable t, hV.mono fun p hp => hp t⟩)
  exact ⟨V, (martingale_relativeFiltration F hM).congr hVa
    (fun t => hV.mono fun p hp => (hp t).symm), hV⟩

/-- The stopped residue tests have continuous path versions in the same
relative filtration as the eventual Brownian drivers. -/
theorem exists_hpFixedContourRootTests_continuousVersions
    {s : ℂ} {μ : PathLaw (LP (1/2))} (roots : HPJetPath → Time → ZeroIndex → ℝ) (i j : ZeroIndex)
    (a : HPJetPath → Time) (b : Time → HPJetPath → Time) (E : Set HPJetPath)
    (hLabels : ∀ᵐ p ∂μ.toMeasure, ∀ t, labelsSignedZeros (p t).val (roots p t))
    (hb : ∀ p, Continuous (fun t => b t p))
    (U V W : Time → HPJetPath → ℝ)
    (hU : Martingale U pathFiltration μ.toMeasure) (hV : Martingale V pathFiltration μ.toMeasure)
    (hW : Martingale W pathFiltration μ.toMeasure)
    (hEq : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      U t p = hpFixedContourRootResidual s id roots i a b E t p ∧
      V t p = hpFixedContourRootResidual s id roots j a b E t p ∧
      W t p = U t p * V t p - hpFixedContourRootCompensator roots i j a b E t p) :
    let F := relativeFiltration μ.toMeasure pathFiltration
    ∃ U' V' W' : HPJetPath → Path ℝ,
      Martingale (fun t p => U' p t) F μ.toMeasure ∧ Martingale (fun t p => V' p t) F μ.toMeasure ∧
      Martingale (fun t p => W' p t) F μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U' p t = hpFixedContourRootResidual s id roots i a b E t p ∧
        V' p t = hpFixedContourRootResidual s id roots j a b E t p ∧
        W' p t = U' p t * V' p t - hpFixedContourRootCompensator roots i j a b E t p := by
  have hc : ∀ᵐ p ∂μ.toMeasure, Continuous (fun t => U t p) ∧
      Continuous (fun t => V t p) ∧ Continuous (fun t => W t p) := by
    filter_upwards [hLabels, hEq] with p hp he
    obtain ⟨hR, hC⟩ := continuous_hpFixedContourRootTests_path s roots i j a b E hp (hb p)
    have hu : Continuous (fun t => U t p) := (hR i).congr fun t => (he t).1.symm
    have hv : Continuous (fun t => V t p) := (hR j).congr fun t => (he t).2.1.symm
    exact ⟨hu, hv, ((hu.mul hv).sub hC).congr fun t => (he t).2.2.symm⟩
  obtain ⟨U', hU', heU⟩ := exists_relativeContinuousMartingaleVersion hU (hc.mono fun _ h => h.1)
  obtain ⟨V', hV', heV⟩ := exists_relativeContinuousMartingaleVersion hV (hc.mono fun _ h => h.2.1)
  obtain ⟨W', hW', heW⟩ := exists_relativeContinuousMartingaleVersion hW (hc.mono fun _ h => h.2.2)
  refine ⟨U', V', W', hU', hV', hW', ?_⟩
  filter_upwards [heU, heV, heW, hEq] with p hu hv hw hp t
  exact ⟨(hu t).trans (hp t).1, (hv t).trans (hp t).2.1, by rw [hw t, hu t, hv t, (hp t).2.2]⟩

end GLNSpde
