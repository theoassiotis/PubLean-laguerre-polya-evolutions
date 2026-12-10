import GLNSpde.Entire.HuaPickrellSPDEJetFields
import GLNSpde.Entire.CovariationJets

/-! Spectral differentiation of the ordinary drift and bracket time
integrals of the canonical Cauchy SPDE, through the spectral diagonal. -/

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ComplexConjugate

namespace GLNSpde
open Draft

private theorem spectralTimeIntegral_of_entire {S : Type} [TopologicalSpace S]
    (A : S → ℂ → ℂ) (hD : ∀ x, Differentiable ℂ (A x))
    (hC : Continuous (Function.uncurry A)) (p : Path S) (t : Time) :
    Differentiable ℂ (fun z => timeIntegral (fun u => A (p u) z) t) ∧
    ∀ d z, hpSpectralJet d (fun w => timeIntegral (fun u => A (p u) w) t) z =
      timeIntegral (fun u => hpSpectralJet d (A (p u)) z) t := by
  let E (x : S) : Entire := ⟨⟨A x, (hD x).continuous⟩, hD x⟩
  have hE : Continuous E := by
    apply Continuous.subtype_mk
    exact ContinuousMap.continuous_of_continuous_uncurry _ hC
  let Q : Path Entire := (⟨E, hE⟩ : C(S, Entire)).comp p
  refine ⟨differentiable_entire_timeIntegral Q t, fun d z => ?_⟩
  cases d
  · rfl
  · exact (hasDerivAt_entire_timeIntegral Q t z).deriv

private theorem hpJetBracketPrimitive_right (t : Time) (p : HPJetPath) (z : ℂ) :
    Differentiable ℂ (hpJetBracketPrimitive t p z) ∧
    ∀ e w, hpSpectralJet e (hpJetBracketPrimitive t p z) w =
      timeIntegral (fun u => hpSpectralJet e (hpJetKernel (p u) z) w) t :=
  spectralTimeIntegral_of_entire (fun f => hpJetKernel f z)
    (fun f => (differentiable_covariationDensity_right f.1 z).const_mul _)
    (continuous_hpJetKernel.comp (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd))) p t

private theorem hpJetBracketPrimitive_leftJet (e : Bool) (t : Time) (p : HPJetPath) (w : ℂ) :
    Differentiable ℂ (fun z => hpSpectralJet e (hpJetBracketPrimitive t p z) w) ∧
    ∀ d z, hpSpectralDoubleJet d e (hpJetBracketPrimitive t p) z w =
      timeIntegral (fun u => hpSpectralDoubleJet d e (hpJetKernel (p u)) z w) t := by
  let A (f : LP (1/2)) (z : ℂ) := hpSpectralJet e (hpJetKernel f z) w
  have hD (f : LP (1/2)) : Differentiable ℂ (A f) := by
    cases e
    · exact (differentiable_covariationDensity_left f.1 w).const_mul _
    · change Differentiable ℂ (fun z => deriv (fun u => 2 * covariationDensity f.1.1 z u) w)
      simp only [deriv_const_mul_field]
      exact (differentiable_covariationDensity_mixed f.1 w).const_mul _
  have hC : Continuous (Function.uncurry A) := by
    have he : Continuous (fun q : LP (1/2) × ℂ => (q.1.1, q.2, w)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
    cases e
    · exact continuous_hpJetKernel.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    · change Continuous (fun q : LP (1/2) × ℂ =>
        deriv (fun u => 2 * covariationDensity q.1.1.1 q.2 u) w)
      simp only [deriv_const_mul_field]
      exact continuous_const.mul (continuous_covariationDensity_deriv_right.comp he)
  have ht : (fun z => hpSpectralJet e (hpJetBracketPrimitive t p z) w) =
      fun z => timeIntegral (fun u => A (p u) z) t :=
    funext fun z => (hpJetBracketPrimitive_right t p z).2 e w
  obtain ⟨htD, htJet⟩ := spectralTimeIntegral_of_entire A hD hC p t
  refine ⟨ht ▸ htD, ?_⟩
  intro d z
  unfold hpSpectralDoubleJet
  rw [ht]
  exact htJet d z

theorem differentiable_hpJetBracketPrimitive_right (t : Time) (p : HPJetPath) (z : ℂ) :
    Differentiable ℂ (hpJetBracketPrimitive t p z) :=
  (hpJetBracketPrimitive_right t p z).1

theorem differentiable_hpJetBracketPrimitive_leftJet (e : Bool) (t : Time)
    (p : HPJetPath) (w : ℂ) :
    Differentiable ℂ (fun z => hpSpectralJet e (hpJetBracketPrimitive t p z) w) :=
  (hpJetBracketPrimitive_leftJet e t p w).1

theorem hpSpectralDoubleJet_hpJetBracketPrimitive (d e : Bool) (t : Time)
    (p : HPJetPath) (z w : ℂ) :
    hpSpectralDoubleJet d e (hpJetBracketPrimitive t p) z w =
      timeIntegral (fun u => hpSpectralDoubleJet d e (hpJetKernel (p u)) z w) t :=
  (hpJetBracketPrimitive_leftJet e t p w).2 d z

set_option maxHeartbeats 900000 in
theorem continuous_hpJetKernelDoubleJet (d e : Bool) :
    Continuous (fun q : LP (1/2) × ℂ × ℂ =>
      hpSpectralDoubleJet d e (hpJetKernel q.1) q.2.1 q.2.2) := by
  have hE : Continuous (fun q : LP (1/2) × ℂ × ℂ => (q.1.1, q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hTwo : Continuous (fun _ : LP (1/2) × ℂ × ℂ => (2 : ℂ)) := continuous_const
  cases d <;> cases e
  · exact continuous_hpJetKernel
  · change Continuous (fun q : LP (1/2) × ℂ × ℂ =>
      deriv (fun y => 2 * covariationDensity q.1.1.1 q.2.1 y) q.2.2)
    simp only [deriv_const_mul_field]
    exact hTwo.mul (continuous_covariationDensity_deriv_right.comp hE)
  · simp only [hpSpectralDoubleJet, hpSpectralJet, Bool.false_eq_true, ite_false, ite_true,
      hpJetKernel, deriv_const_mul_field]
    exact hTwo.mul (continuous_covariationDensity_deriv_left.comp hE)
  · change Continuous (fun q : LP (1/2) × ℂ × ℂ =>
      deriv (fun x => deriv (fun y => 2 * covariationDensity q.1.1.1 x y) q.2.2) q.2.1)
    have h := hTwo.mul (continuous_covariationDensity_deriv_mixed.comp hE)
    apply h.congr
    intro q
    change (2 : ℂ) * deriv (fun x => deriv (covariationDensity q.1.1.1 x) q.2.2) q.2.1 =
      deriv (fun x => deriv (fun y => 2 * covariationDensity q.1.1.1 x y) q.2.2) q.2.1
    rw [show (fun x => deriv (fun y => 2 * covariationDensity q.1.1.1 x y) q.2.2) =
      (fun x => 2 * deriv (covariationDensity q.1.1.1 x) q.2.2) from
        funext fun x => deriv_const_mul_field 2, deriv_const_mul_field]

theorem continuous_hpJetKernelDoubleJet_at (d e : Bool) (u v : ℂ) :
    Continuous (fun f : LP (1/2) => hpSpectralDoubleJet d e (hpJetKernel f) u v) := by
  let g (f : LP (1/2)) : LP (1/2) × ℂ × ℂ := (f, u, v)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def, g] using (continuous_hpJetKernelDoubleJet d e).comp hg

theorem continuous_hpSpectralJetRealCovariance (z w : ℂ) (i j : HPJetIndex) :
    Continuous (hpSpectralJetRealCovariance z w i j) := by
  let h := continuous_hpJetKernelDoubleJet_at i.2.1 j.2.1
  let u := hpJetSite z w i.1
  let v := hpJetSite z w j.1
  exact (hpJetRealBracket i.2.2 j.2.2).continuous.comp
    ((h u v).prodMk (h u (conj v)))

def hpJetDriftEntire (s : ℂ) (f : LP (1/2)) : Entire :=
  hpApproxDriftEntire s (0, f.1)

theorem hpJetDriftEntire_eval (s : ℂ) (f : LP (1/2)) :
    ((hpJetDriftEntire s f).1 : ℂ → ℂ) = hpDrift s f.1.1 := by
  funext z
  exact hpApproxDrift_zero s f.1.1 z

theorem continuous_hpJetDriftEntire (s : ℂ) : Continuous (hpJetDriftEntire s) :=
  (continuous_hpApproxDriftEntire s).comp (continuous_const.prodMk continuous_subtype_val)

theorem continuous_hpSpectralJetDrift (s z w : ℂ) (i : HPJetIndex) :
    Continuous (hpSpectralJetDrift s z w i) := by
  unfold hpSpectralJetDrift
  simp_rw [← hpJetDriftEntire_eval s]
  apply (complexProjection i.2.2).continuous.comp
  cases he : i.2.1
  · exact continuous_entire_eval.comp ((continuous_hpJetDriftEntire s).prodMk continuous_const)
  · exact continuous_entire_eval.comp
      ((continuous_entireDeriv.comp (continuous_hpJetDriftEntire s)).prodMk continuous_const)

private theorem hpSpectralJet_add (d : Bool) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (z : ℂ) :
    hpSpectralJet d (fun y => f y + g y) z = hpSpectralJet d f z + hpSpectralJet d g z := by
  cases d
  · rfl
  · exact deriv_fun_add (hf z) (hg z)

theorem hpSpectralJet_hpResidualEquation (s : ℂ) (p : HPJetPath) (t : Time) (d : Bool) (z : ℂ) :
    hpSpectralJet d (p t).1.1 z =
      hpSpectralJet d (p 0).1.1 z + hpSpectralJet d (hpResidualPath s p t).1 z +
        timeIntegral (fun u => hpSpectralJet d (hpDrift s (p u).1.1) z) t := by
  let A (f : LP (1/2)) := ((hpJetDriftEntire s f).1 : ℂ → ℂ)
  have hA (f : LP (1/2)) : A f = hpDrift s f.1.1 := hpJetDriftEntire_eval s f
  have hD (f : LP (1/2)) : Differentiable ℂ (A f) := (hpJetDriftEntire s f).2
  obtain ⟨hIntD, hIntJet⟩ := spectralTimeIntegral_of_entire A hD
    (continuous_entire_eval.comp ((continuous_hpJetDriftEntire s).comp continuous_fst |>.prodMk
      continuous_snd)) p t
  have hEq : ((p t).1.1 : ℂ → ℂ) = fun z =>
      (p 0).1.1 z + (hpResidualPath s p t).1 z + timeIntegral (fun u => A (p u) z) t := by
    funext z
    simp_rw [hA]
    exact hpResidualPath_equation s p t z
  let f : ℂ → ℂ := (p 0).1.1
  let g : ℂ → ℂ := (hpResidualPath s p t).1
  let J (y : ℂ) := timeIntegral (fun u => A (p u) y) t
  have hf : Differentiable ℂ f := (p 0).1.2
  have hg : Differentiable ℂ g := (hpResidualPath s p t).2
  have hfg : Differentiable ℂ (fun y => f y + g y) := hf.add hg
  calc
    _ = hpSpectralJet d (fun y => f y + g y + J y) z := congrArg (fun h => hpSpectralJet d h z) hEq
    _ = hpSpectralJet d (fun y => f y + g y) z + hpSpectralJet d J z :=
      hpSpectralJet_add d hfg hIntD z
    _ = _ := by
      rw [hpSpectralJet_add d hf hg, show hpSpectralJet d J z = _ from hIntJet d z]
      simp_rw [hA, f, g]

end GLNSpde
