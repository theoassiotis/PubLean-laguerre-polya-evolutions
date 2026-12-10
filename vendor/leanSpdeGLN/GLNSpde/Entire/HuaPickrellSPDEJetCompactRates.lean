import GLNSpde.Entire.HuaPickrellSPDEJetPrimitive

/-! Joint continuity of all the real jet rates in the two spectral sites. -/

noncomputable section

open MeasureTheory
open scoped NNReal ComplexConjugate

namespace GLNSpde
open Draft

private theorem continuous_hpJetSite_prod (i : Bool) :
    Continuous (fun q : ℂ × ℂ => hpJetSite q.1 q.2 i) := by
  cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem continuous_hpEntireJet_apply (d : Bool) :
    Continuous (fun q : Entire × ℂ => hpSpectralJet d q.1.1 q.2) := by
  cases d
  · exact continuous_entire_eval
  · exact continuous_entire_eval.comp ((continuous_entireDeriv.comp continuous_fst).prodMk continuous_snd)

theorem continuous_hpJetStateVector_joint (i : HPJetIndex) :
    Continuous (fun q : LP (1/2) × ℂ × ℂ => hpJetStateVector q.2.1 q.2.2 q.1 i) :=
  (complexProjection i.2.2).continuous.comp ((continuous_hpEntireJet_apply i.2.1).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_hpJetSite_prod i.1).comp continuous_snd)))

theorem continuous_hpSpectralJetDrift_joint (s : ℂ) (i : HPJetIndex) :
    Continuous (fun q : LP (1/2) × ℂ × ℂ => hpSpectralJetDrift s q.2.1 q.2.2 i q.1) := by
  unfold hpSpectralJetDrift
  simp_rw [← hpJetDriftEntire_eval s]
  exact (complexProjection i.2.2).continuous.comp ((continuous_hpEntireJet_apply i.2.1).comp
    (((continuous_hpJetDriftEntire s).comp continuous_fst).prodMk
      ((continuous_hpJetSite_prod i.1).comp continuous_snd)))

theorem continuous_hpSpectralJetRealCovariance_joint (i j : HPJetIndex) :
    Continuous (fun q : LP (1/2) × ℂ × ℂ => hpSpectralJetRealCovariance q.2.1 q.2.2 i j q.1) := by
  let Q := LP (1/2) × ℂ × ℂ
  let u (q : Q) := hpJetSite q.2.1 q.2.2 i.1
  let v (q : Q) := hpJetSite q.2.1 q.2.2 j.1
  have hu : Continuous u := (continuous_hpJetSite_prod i.1).comp continuous_snd
  have hv : Continuous v := (continuous_hpJetSite_prod j.1).comp continuous_snd
  have hB := continuous_hpJetKernelDoubleJet i.2.1 j.2.1
  have hA : Continuous (fun q : Q => hpSpectralDoubleJet i.2.1 j.2.1 (hpJetKernel q.1) (u q) (v q)) :=
    hB.comp (continuous_fst.prodMk (hu.prodMk hv))
  have hC : Continuous (fun q : Q =>
      hpSpectralDoubleJet i.2.1 j.2.1 (hpJetKernel q.1) (u q) (conj (v q))) :=
    hB.comp (continuous_fst.prodMk (hu.prodMk (Complex.continuous_conj.comp hv)))
  exact (hpJetRealBracket i.2.2 j.2.2).continuous.comp (hA.prodMk hC)

end GLNSpde
