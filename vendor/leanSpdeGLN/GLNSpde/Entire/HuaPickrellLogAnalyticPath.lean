import GLNSpde.Entire.GLLogarithmicAnalyticPath
import GLNSpde.Entire.HuaPickrellLogDerivative

/-! Deterministic analyticity for the signed logarithmic drift in (68).
The common spectral domain can contain real points when the whole path
prefix avoids zero there. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace GLNSpde

open Draft

/-- Spectral points at which every entire function of the path prefix
is nonzero. -/
def huaPickrellZeroFreePrefix (p : Path (LP (1/2))) (T : Time) : Set ℂ :=
  {z | ∀ r ≤ T, (p r).val.val z ≠ 0}

theorem isOpen_huaPickrellZeroFreePrefix (p : Path (LP (1/2))) (T : Time) :
    IsOpen (huaPickrellZeroFreePrefix p T) := by
  have hEval : Continuous (fun q : ℂ × Time => (p q.2).val.val q.1) :=
    continuous_entire_eval.comp
      (((continuous_subtype_val.comp p.continuous).comp continuous_snd).prodMk continuous_fst)
  let E (z : ℂ) : Path ℂ :=
    ⟨fun r => (p r).val.val z, hEval.comp (continuous_const.prodMk continuous_id)⟩
  have hE : Continuous E := ContinuousMap.continuous_of_continuous_uncurry E hEval
  let V : Set ℂ := {z | z ≠ 0}
  have hV : IsOpen V := isOpen_ne
  have he : huaPickrellZeroFreePrefix p T = E ⁻¹' {g : Path ℂ | MapsTo g (Icc 0 T) V} := by
    ext z
    change (∀ r ≤ T, (p r).val.val z ≠ 0) ↔ MapsTo (E z) (Icc 0 T) V
    exact ⟨fun h r hr => h r hr.2, fun h r hr => h ⟨bot_le, hr⟩⟩
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc : IsCompact (Icc (0 : Time) T)) hV).preimage hE

/-- The normalized primitive of the signed logarithmic drift in (68).
The (s)-dependent polynomial is added to twice the common logarithmic
quadratic term. -/
def hpLogarithmicDrift (s : ℂ) (f : Entire) (z : ℂ) : ℂ :=
  -(2 * (s.im : ℂ) * z + z^2) + 2 * glLogarithmicDrift (-2 * s.re) f z

theorem hpLogarithmicDrift_eq_normalized (s : ℂ) (f : Entire) (z : ℂ) (hz : f.val z ≠ 0) :
    hpLogarithmicDrift s f z =
      hpDrift s f.val z / f.val z - covariationDensity f.val z z / (f.val z)^2 := by
  rw [hpNormalizedLogDrift s f z hz]
  unfold hpLogarithmicDrift glLogarithmicDrift entireLogDerivative
  rw [logDeriv_apply]
  push_cast
  ring

theorem deriv_hpLogarithmicDrift (s : ℂ) (f : Entire) (z : ℂ) (hz : f.val z ≠ 0) :
    deriv (hpLogarithmicDrift s f) z =
      -2 * ((s.im : ℂ) + z) -
        2 * (s.re : ℂ) * deriv (fun r => r * logDeriv f.val r) z -
        deriv (fun r => r^2 * (logDeriv f.val r)^2) z := by
  have hNear : ∀ᶠ r in 𝓝 z, f.val r ≠ 0 :=
    f.val.continuous.continuousAt.eventually
      (isOpen_ne.mem_nhds (show f.val z ∈ {w : ℂ | w ≠ 0} from hz))
  have he : hpLogarithmicDrift s f =ᶠ[𝓝 z]
      (fun r => hpDrift s f.val r / f.val r - covariationDensity f.val r r / (f.val r)^2) :=
    hNear.mono fun r hr => hpLogarithmicDrift_eq_normalized s f r hr
  rw [he.deriv_eq]
  exact deriv_hpNormalizedLogDrift s f z hz

private theorem hasDerivAt_hpLogarithmicDrift (s : ℂ) (f : Entire) (z : ℂ) (hz : f.val z ≠ 0) :
    HasDerivAt (hpLogarithmicDrift s f)
      (-2 * ((s.im : ℂ) + z) + 2 * deriv (glLogarithmicDrift (-2 * s.re) f) z) z := by
  have hp : HasDerivAt (fun w : ℂ => -(2 * (s.im : ℂ) * w + w^2)) (-2 * ((s.im : ℂ) + z)) z := by
    have hi := hasDerivAt_id z
    convert (((hi.const_mul (2 * (s.im : ℂ))).fun_add (hi.pow 2)).neg) using 1
    · funext w
      simp
    · norm_num [id]
      ring
  exact hp.fun_add (((differentiableAt_glLogarithmicDrift (-2 * s.re) f z hz).hasDerivAt).const_mul 2)

private theorem continuousOn_hpLogarithmicDrift_and_deriv (s : ℂ) :
    let S : Set (Entire × ℂ) := {q | q.1.val q.2 ≠ 0}
    ContinuousOn (fun q : Entire × ℂ => hpLogarithmicDrift s q.1 q.2) S ∧
      ContinuousOn (fun q : Entire × ℂ => deriv (hpLogarithmicDrift s q.1) q.2) S := by
  let S : Set (Entire × ℂ) := {q | q.1.val q.2 ≠ 0}
  have hp : Continuous (fun q : Entire × ℂ => -(2 * (s.im : ℂ) * q.2 + q.2^2)) :=
    ((continuous_snd.const_mul _).add (continuous_snd.pow 2)).neg
  have hpd : Continuous (fun q : Entire × ℂ => -2 * ((s.im : ℂ) + q.2)) :=
    (continuous_const.add continuous_snd).const_mul _
  obtain ⟨hG, hGD⟩ := continuousOn_glLogarithmicDrift_and_deriv (-2 * s.re)
  refine ⟨hp.continuousOn.add (hG.const_mul 2), ?_⟩
  apply (hpd.continuousOn.add (hGD.const_mul 2)).congr
  intro q hq
  exact (hasDerivAt_hpLogarithmicDrift s q.1 q.2 hq).deriv

/-- Exact spectral differentiation of the time-integrated primitive in
(68) at any point free of zeros over the whole prefix. -/
theorem hasDerivAt_hpLogarithmicDrift_timeIntegral (s : ℂ) (p : Path (LP (1/2))) (T : Time)
    (z : ℂ) (hz : z ∈ huaPickrellZeroFreePrefix p T) :
    HasDerivAt (fun w => timeIntegral (fun r => hpLogarithmicDrift s (p r).val w) T)
      (timeIntegral (fun r => deriv (hpLogarithmicDrift s (p r).val) z) T) z := by
  let q : Path Entire := (⟨Subtype.val, continuous_subtype_val⟩ : C(LP (1/2), Entire)).comp p
  obtain ⟨hA, hD⟩ := continuousOn_hpLogarithmicDrift_and_deriv s
  exact hasDerivAt_entireTimeIntegral_of_zeroFree (isOpen_huaPickrellZeroFreePrefix p T)
    q T (hpLogarithmicDrift s) hA hD
    (fun f w hw => (hasDerivAt_hpLogarithmicDrift s f w hw).differentiableAt)
    (fun r hr w hw => (show ∀ r ≤ T, (p r).val.val w ≠ 0 from hw) r hr) z hz

theorem analyticOnNhd_hpLogarithmicDrift_timeIntegral (s : ℂ) (p : Path (LP (1/2))) (T : Time) :
    AnalyticOnNhd ℂ (fun z => timeIntegral (fun r => hpLogarithmicDrift s (p r).val z) T)
      (huaPickrellZeroFreePrefix p T) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_huaPickrellZeroFreePrefix p T)
  intro z hz
  exact (hasDerivAt_hpLogarithmicDrift_timeIntegral s p T z hz).differentiableAt.differentiableWithinAt

/-- The actual time-integrated drift in the logarithmic derivative
equation is also holomorphic on the common nonvanishing set. -/
theorem analyticOnNhd_hpLogarithmicDriftDerivative_timeIntegral (s : ℂ) (p : Path (LP (1/2))) (T : Time) :
    AnalyticOnNhd ℂ (fun z => timeIntegral (fun r => deriv (hpLogarithmicDrift s (p r).val) z) T)
      (huaPickrellZeroFreePrefix p T) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_huaPickrellZeroFreePrefix p T)
  apply (analyticOnNhd_hpLogarithmicDrift_timeIntegral s p T).deriv.differentiableOn.congr
  intro z hz
  exact (hasDerivAt_hpLogarithmicDrift_timeIntegral s p T z hz).deriv.symm

end GLNSpde
