import GLNSpde.Entire.HuaPickrellReciprocalDrivers
import GLNSpde.Finite.MatrixGLBrownian
import GLNSpde.Finite.ZeroTailReduction
import ISDE.Characteristic.ResidualLocalizationAugmented
import ISDE.Probability.ContinuousMartingaleLocalizationLimit
import ISDE.Probability.LevyStoppedBracketLimit
import MatrixBougerol.BrownianCharacterizationAssembly

/-! The generic gluing and Lévy-characterization steps from the pinned
ISDE formalisation apply to signed reciprocal-zero windows. The stopped
compensated martingale hypotheses remain explicit in the window data. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

/-- The native joint deterministic increment law gives the receiving
Brownian family in the same filtration. -/
private theorem nativeBrownianDrivers_isBrownianFamily {Ω I : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration Time m)
    (B : I → Ω → Path ℝ) (hB : ISDE.BrownianDrivers P F B) :
    isBrownianFamily P F B := by
  obtain ⟨hAdapted, hMeas, hZero, hIndep, hInc⟩ := hB
  apply isBrownianFamily_of_raw F B hMeas hIndep _ hAdapted
    (fun s t hst => (hInc s t hst).2)
  intro i
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw ?_ ?_, ?_⟩
  · intro t
    have hIncLaw : HasLaw (fun p => B i p t - B i p 0) (gaussianReal 0 t) P := by
      refine ⟨(((hAdapted i t).mono (F.le t) le_rfl).sub
        ((hAdapted i 0).mono (F.le 0) le_rfl)).aemeasurable, ?_⟩
      simpa only [tsub_zero] using (hInc 0 t zero_le).1 i
    exact hIncLaw.congr (hZero.mono fun p hp => by simp only [hp i, sub_zero])
  · apply MatrixBougerol.BrownianCharacterizationAssembly.hasIndepIncrements_of_indep_past F
      (fun t p => B i p t) (fun t => (hAdapted i t).stronglyMeasurable)
    intro s t hst
    apply indep_of_indep_of_le_left (hInc s t hst).2
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun x : I → ℝ => x i) (measurable_pi_apply i) rfl
  · exact Eventually.of_forall fun p => (B i p).continuous

private theorem ae_signedReciprocalDrivers_agree
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    {J : ℕ → Ω → Path ℝ} (σ : ℕ → Process Ω ℝ)
    {k l : ℕ} (τ τ' : Ω → Time)
    (κ : Fin (k+1) → Process Ω ℝ) (κ' : Fin (l+1) → Process Ω ℝ)
    (U : ISDE.StoppedReciprocalDriverPaths P F
      (fun i t w => J i.val w (min t (τ w))) κ τ)
    (V : ISDE.StoppedReciprocalDriverPaths P F
      (fun j t w => J j.val w (min t (τ' w))) κ' τ')
    (i : Fin (k+1)) (j : Fin (l+1)) (hij : i.val = j.val)
    (hκ : ∀ᵐ w ∂P, 0 < τ w → ∀ t ≤ τ w, κ i t w = σ i.val t w)
    (hκ' : ∀ᵐ w ∂P, 0 < τ' w → ∀ t ≤ τ' w, κ' j t w = σ j.val t w) :
    ∀ᵐ w ∂P, ∀ t ≤ min (τ w) (τ' w), U.B i w t = V.B j w t := by
  apply ISDE.ae_eq_on_stopped_prefix_of_fixed_time (fun t w => U.B i w t) (fun t w => V.B j w t)
    (fun w => min (τ w) (τ' w)) (ae_of_all _ fun w => (U.B i w).continuous)
    (ae_of_all _ fun w => (V.B j w).continuous)
  intro t
  rcases eq_zero_or_pos t with rfl | ht
  · filter_upwards [U.zero i, V.zero j] with w hu hv _
    exact hu.trans hv.symm
  · apply ISDE.ae_eq_on_of_tendstoInMeasure _ _ _ _ {w | t ≤ min (τ w) (τ' w)}
      (U.reciprocal i t) (V.reciprocal j t)
    intro d
    filter_upwards [hκ, hκ'] with w hw hw' hwt
    have h₁ : t ≤ τ w := hwt.trans (min_le_left _ _)
    have h₂ : t ≤ τ' w := hwt.trans (min_le_right _ _)
    apply ISDE.itoSum_eq_on_prefix
    · intro r hr
      change (κ i r w)⁻¹ = (κ' j r w)⁻¹
      rw [hw (ht.trans_le h₁) r (hr.2.trans h₁), hw' (ht.trans_le h₂) r (hr.2.trans h₂), hij]
    · intro r hr
      change J i.val w (min r (τ w)) = J j.val w (min r (τ' w))
      rw [min_eq_left (hr.2.trans h₁), min_eq_left (hr.2.trans h₂), hij]

set_option maxHeartbeats 1600000 in
/-- Stopped inverse-integrand windows glue on one original probability
space. Their stopped identity brackets imply independence of the entire
countable Brownian family in the relative augmentation. -/
theorem exists_brownianFamily_of_stoppedReciprocalWindows
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F₀ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (J : ℕ → Ω → Path ℝ) (σ : ℕ → Process Ω ℝ)
    (τ : ℕ → ℕ → Ω → Time)
    (hτ : ∀ k m, IsStoppingTime (relativeFiltration P F₀) (fun w => (τ k m w : WithTop Time)))
    (hMono : ∀ k w, Monotone (fun m => τ k m w))
    (hEx : ∀ k, ∀ᵐ w ∂P, Tendsto (fun m => τ k m w) atTop atTop)
    (κ : (k m : ℕ) → Fin (k+1) → Process Ω ℝ)
    (hκ : ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)), 0 < τ k m w →
      ∀ t ≤ τ k m w, κ k m i t w = σ i.val t w)
    (D : ∀ k m, ISDE.StoppedReciprocalDriverPaths P (relativeFiltration P F₀)
      (fun i t w => J i.val w (min t (τ k m w))) (κ k m) (τ k m)) :
    ∃ B : ℕ → Ω → Path ℝ, isBrownianFamily P (relativeFiltration P F₀) B ∧
      ∀ i t, TendstoInMeasure P (fun n => Draft.itoSum (σ i) (fun r w => B i w r) t n)
        atTop (fun w => J i w t) := by
  let F := relativeFiltration P F₀
  let B (k m : ℕ) := (D k m).B
  have hBa (k m : ℕ) (i : Fin (k+1)) : StronglyAdapted F (fun t w => B k m i w t) :=
    ((D k m).martingale i).stronglyAdapted
  have hOne (k m l n : ℕ) (i : Fin (k+1)) (j : Fin (l+1)) :
      ∀ᵐ w ∂P, i.val = j.val → ∀ t ≤ min (τ k m w) (τ l n w), B k m i w t = B l n j w t := by
    by_cases he : i.val = j.val
    · exact (ae_signedReciprocalDrivers_agree σ (τ k m) (τ l n) (κ k m) (κ l n) (D k m)
        (D l n) i j he (hκ.mono fun _ hw => hw k m i) (hκ.mono fun _ hw => hw l n j)).mono
          fun _ hw _ => hw
    · exact ae_of_all _ fun _ h => (he h).elim
  have hCompat : ∀ᵐ w ∂P, ∀ k m l n (i : Fin (k+1)) (j : Fin (l+1)), i.val = j.val →
      ∀ t ≤ min (τ k m w) (τ l n w), B k m i w t = B l n j w t := by
    exact ae_all_iff.mpr fun k => ae_all_iff.mpr fun m => ae_all_iff.mpr fun l =>
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hOne k m l n i j
  obtain ⟨W, _, hWa, hAgree⟩ := ISDE.exists_gluedStoppedPathFamily F P B τ hBa hEx hCompat
  have hW (i : ℕ) : StronglyAdapted F (fun t w => W i w t) := by
    simpa only [F, ISDE.relativeFiltration_idempotent] using hWa i
  have hConst : ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)) t,
      τ k m w ≤ t → B k m i w t = B k m i w (τ k m w) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun m => ae_all_iff.mpr fun i => ?_
    exact ((D k m).stopped i).mono fun w hw t ht => by
      have he := hw t
      change B k m i w (min t (τ k m w)) = B k m i w t at he
      rw [min_eq_right ht] at he
      exact he.symm
  have hStopped : ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)) t,
      W i.val w (min t (τ k m w)) = B k m i w t :=
    (ISDE.ae_stoppedProcess_gluedPath_eq P B τ W hAgree hConst).mono fun w hw k m i t => by
      simpa only [ISDE.stoppedProcess_coeTime_apply] using hw k m i t
  have hW₀ : ∀ᵐ w ∂P, ∀ i, W i w 0 = 0 := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [hAgree, (D i 0).zero (Fin.last i)] with w hw h0
    exact (hw i 0 (Fin.last i) 0 bot_le).trans h0
  let U (k m : ℕ) (i : Fin (k+1)) (t : Time) (w : Ω) :=
    W i.val w (min t (τ k m w))
  have hUa (k m : ℕ) (i : Fin (k+1)) : StronglyAdapted F (U k m i) := by
    have h := (hW i.val).stoppedProcess (fun w => (W i.val w).continuous) (hτ k m)
    have he : stoppedProcess (fun t w => W i.val w t) (fun w => (τ k m w : WithTop Time)) =
        U k m i := by
      funext t w
      exact ISDE.stoppedProcess_coeTime_apply _ _ t w
    exact he ▸ h
  have hUM (k m : ℕ) (i : Fin (k+1)) : Martingale (U k m i) F P :=
    ((D k m).martingale i).congr (hUa k m i)
      (fun t => hStopped.mono fun _ hw => (hw k m i t).symm)
  have hUV (k m : ℕ) (i j : Fin (k+1)) : Martingale (fun t w => U k m i t w * U k m j t w -
      ISDE.stoppedIdentityCovariance (τ k m) i j t w) F P := by
    apply ((D k m).martingale_products i j).congr
      (((hUa k m i).mul (hUa k m j)).sub
        (ISDE.stronglyAdapted_stoppedIdentityCovariance F (τ k m) (hτ k m) i j))
    intro t
    filter_upwards [hStopped] with w hw
    change _ = U k m i t w * U k m j t w - _
    rw [show U k m i t w = B k m i w t from hw k m i t,
      show U k m j t w = B k m j w t from hw k m j t]
  have hBrown := ISDE.brownianDrivers_of_stopped_deterministicBrackets F W hW hW₀ (by
    intro i j
    let k := max i j
    let fi : Fin (k+1) := ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let fj : Fin (k+1) := ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩
    refine ⟨τ k, hτ k, hMono k, hEx k, fun m => hUM k m fi, fun m => hUM k m fj, ?_, ?_, ?_⟩
    · intro m
      simpa only [U, fi, ISDE.stoppedIdentityCovariance, ite_true, pow_two, NNReal.coe_min]
        using hUV k m fi fi
    · intro m
      simpa only [U, fj, ISDE.stoppedIdentityCovariance, ite_true, pow_two, NNReal.coe_min]
        using hUV k m fj fj
    · intro m
      have he : fi = fj ↔ i = j := ⟨congrArg Fin.val, fun h => Fin.ext h⟩
      simpa only [U, ISDE.stoppedIdentityCovariance, he, fi, fj, NNReal.coe_min] using hUV k m fi fj)
  refine ⟨W, nativeBrownianDrivers_isBrownianFamily F W hBrown, ?_⟩
  intro i t
  let k := i
  let fi : Fin (k+1) := Fin.last i
  let E (m : ℕ) : Set Ω := {w | t ≤ τ k m w}
  have hEmeas (m : ℕ) : MeasurableSet (E m) := by
    have he : E m = {w | (t : WithTop Time) ≤ (τ k m w : WithTop Time)} := by
      ext w
      change t ≤ τ k m w ↔ (t : WithTop Time) ≤ (τ k m w : WithTop Time)
      rw [WithTop.coe_le_coe]
    rw [he]
    exact F.le t _ ((hτ k m).measurableSet_ge t)
  have hE : Monotone E := fun _ _ h w hw => hw.trans (hMono k w h)
  have hFull : ∀ᵐ w ∂P, ∃ m, w ∈ E m :=
    (hEx k).mono fun _ he => ((tendsto_atTop.mp he) t).exists
  let I (m n : ℕ) (w : Ω) := ISDE.itoSum (fun r => κ k m fi r w) (B k m fi w) t n
  let f (m : ℕ) (w : Ω) := J i w (min t (τ k m w))
  change TendstoInMeasure P (fun n w => ISDE.itoSum (fun r => σ i r w) (W i w) t n)
    atTop (fun w => J i w t)
  apply ISDE.tendstoInMeasure_of_localized_event_exhaustion _ _ E hEmeas hE hFull I f
    (fun m => (D k m).recover fi t)
  · intro m n
    filter_upwards [hAgree, hκ] with w hw hSig hwt
    have ht : t ≤ τ k m w := hwt
    by_cases h0 : t = 0
    · simp [I, ISDE.itoSum, h0]
    · have hpos : 0 < τ k m w := (pos_iff_ne_zero.mpr h0).trans_le ht
      apply ISDE.itoSum_eq_on_prefix
      · intro r hr
        exact hSig k m fi hpos r (hr.2.trans ht)
      · intro r hr
        exact (hw k m fi r (hr.2.trans ht)).symm
  · intro m
    exact ae_of_all _ fun w (hw : t ≤ τ k m w) => by
      change J i w (min t (τ k m w)) = J i w t
      rw [min_eq_left hw]

/-- The diagonal compensator furnished by the signed square-root
coefficient is the literal stopped integral in (70). -/
theorem hpStoppedReciprocalCovariance_eq {Ω I : Type} [DecidableEq I]
    (y : I → Process Ω ℝ) (τ : Ω → Time) (i j : I) (t : Time) (w : Ω) :
    ISDE.stoppedDiagonalCovariance (fun i r w => Real.sqrt 2 * y i r w) τ i j t w =
      if i = j then 2 * timeIntegral (fun r => y i r w ^ 2) (min t (τ w)) else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ISDE.stoppedDiagonalCovariance, ite_true, timeIntegral,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    calc
      _ = (Real.sqrt 2)^2 * y i r.toNNReal w ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · simp [ISDE.stoppedDiagonalCovariance, hij]

/-- The countable receiving drivers of Proposition 1.8, conditional on
the exact stopped reciprocal windows. The coefficients retain their signs
on both branches. -/
theorem exists_hpBrownianFamily_of_stoppedReciprocalWindows
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F₀ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (J : ZeroIndex → Ω → Path ℝ) (y : ZeroIndex → Process Ω ℝ)
    (τ : ℕ → ℕ → Ω → Time)
    (hτ : ∀ k m, IsStoppingTime (relativeFiltration P F₀) (fun w => (τ k m w : WithTop Time)))
    (hMono : ∀ k w, Monotone (fun m => τ k m w))
    (hEx : ∀ k, ∀ᵐ w ∂P, Tendsto (fun m => τ k m w) atTop atTop)
    (κ : (k m : ℕ) → Fin (k+1) → Process Ω ℝ)
    (hκ : ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)), 0 < τ k m w →
      ∀ t ≤ τ k m w, κ k m i t w = y (Equiv.natSumNatEquivNat.symm i.val) t w)
    (D : ∀ k m, ISDE.StoppedReciprocalDriverPaths P (relativeFiltration P F₀)
      (fun i t w => J (Equiv.natSumNatEquivNat.symm i.val) w (min t (τ k m w)))
      (fun i r w => Real.sqrt 2 * κ k m i r w) (τ k m)) :
    ∃ B : ZeroIndex → Ω → Path ℝ, isBrownianFamily P (relativeFiltration P F₀) B ∧
      ∀ i t, TendstoInMeasure P
        (fun n => Draft.itoSum (fun r w => Real.sqrt 2 * y i r w) (fun r w => B i w r) t n)
        atTop (fun w => J i w t) := by
  let e := Equiv.natSumNatEquivNat
  have hLoc : ∀ᵐ w ∂P, ∀ k m (i : Fin (k+1)), 0 < τ k m w →
      ∀ t ≤ τ k m w, Real.sqrt 2 * κ k m i t w = Real.sqrt 2 * y (e.symm i.val) t w := by
    filter_upwards [hκ] with w hw k m i hpos t ht
    exact congrArg (Real.sqrt 2 * ·) (hw k m i hpos t ht)
  obtain ⟨W, hW, hRep⟩ := exists_brownianFamily_of_stoppedReciprocalWindows P F₀
    (fun i => J (e.symm i)) (fun i r w => Real.sqrt 2 * y (e.symm i) r w)
    τ hτ hMono hEx (fun k m i r w => Real.sqrt 2 * κ k m i r w) hLoc D
  refine ⟨fun i => W (e i), isBrownianFamily_precomp hW e e.injective, ?_⟩
  intro i t
  simpa only [Equiv.symm_apply_apply] using hRep (e i) t

end GLNSpde
