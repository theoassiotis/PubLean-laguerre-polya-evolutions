import GLNSpde.Entire.HuaPickrellFiniteBracketPathLimit
import GLNSpde.Entire.HuaPickrellFiniteStoppedParticles
import GLNSpde.Entire.HuaPickrellMarkedTests
import GLNSpde.Entire.HuaPickrellStrictApproximation

/-! Finite marked martingale tests on the common signed entire path space. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open LaguerreGeneral.Internal

namespace GLNSpde
open Draft

private theorem finiteSignedPolynomial_all_scaledSquare_le_delta {N : ℕ} (a : W N) (k : Fin N) :
    (scaledRow a.val k)^2 ≤ (signedCanonicalHomeomorph.symm (finiteSignedPolynomial N a)).val.2.2.2 := by
  rw [finiteSignedPolynomial_eq_canonical, Homeomorph.symm_apply_apply, finiteSignedState_data]
  change (scaledRow a.val k)^2 ≤ ∑ l, (scaledRow a.val l)^2
  exact Finset.single_le_sum (fun l _ => sq_nonneg (scaledRow a.val l)) (Finset.mem_univ k)

set_option maxHeartbeats 1600000 in
/-- At the true finite law, both marked identities hold after transport
to the common entire path space and division by the physical rank. -/
theorem finiteSignedPolynomialLaw_stoppedMarkedTests (s : ℂ) (n : ℕ) (a : W (n+1))
    (ha : StrictAnti a.val) (i j : ZeroIndex)
    (hi : i.elim id id < n+1) (hj : j.elim id id < n+1)
    (hDistinct : hpFiniteMarkedRowIndex n i = hpFiniteMarkedRowIndex n j ↔ i = j)
    (T : Time) {d : ℝ} (hd : 0 < d)
    (hInit : d ≤ hpMarkedPairMargin i j (finiteSignedPolynomial (n+1) a)) :
    let ε := ((n+1 : ℕ) : ℝ)⁻¹
    let μ := (finiteSignedPolynomialLaw (huaPickrellISDEFinitePointLaw s n a)).toMeasure
    hpRawPastTests μ (hpStoppedMarkedResidual s ε i i j T d) ∧
      hpRawPastTests μ (hpStoppedMarkedCompensated s ε i j T d) := by
  let N : ℝ := (n+1 : ℕ)
  let ε := N⁻¹
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  let ρ := (huaPickrellISDEFinitePointLaw s n a).toMeasure
  let F (p : Path (W (n+1))) := (finiteSignedPolynomial (n+1)).comp p
  have hF : Continuous F := (finiteSignedPolynomial (n+1)).continuous_postcomp
  have hFa (t : Time) : @Measurable (Path (W (n+1))) (Path (LP (1/2)))
      (pathFiltration t) (pathFiltration t) F := measurable_iff_comap_le.mpr
    (pathFiltration_comap_le pathFiltration F (fun r => (finiteSignedPolynomial (n+1)).continuous.measurable.comp
      (pathFiltration_measurable_eval r r le_rfl)) t)
  let Q (r : Time) (p : Path (W (n+1))) := hpMarkedPairMarginPath i j (F p) r - d
  have hQa : StronglyAdapted pathFiltration Q := fun t =>
    (((stronglyAdapted_hpMarkedPairMarginPath i j t).measurable.comp (hFa t)).sub measurable_const).stronglyMeasurable
  have hQc : ∀ᵐ p ∂ρ, Continuous (fun t => Q t p) :=
    ae_of_all _ fun p => (hpMarkedPairMarginPath i j (F p)).continuous.sub continuous_const
  let τ := boundedClosedExitTime Q T
  have hτ (p : Path (W (n+1))) : τ p = hpPairExit i j T d (F p) :=
    ISDE.boundedClosedExitTime_eq_cappedDownwardHitTime (hpMarkedPairMarginPath i j ∘ F) T d p
  have hSafe : ∀ᵐ p ∂ρ, ∀ r ≤ τ p, d ≤ hpMarkedPairMargin i j (F p r) := by
    filter_upwards [(huaPickrellISDEFinitePointLaw_solvesSDE s n a).1] with p h0 r hr
    have h0' : d ≤ hpMarkedPairMargin i j (F p 0) := by
      change d ≤ hpMarkedPairMargin i j (finiteSignedPolynomial (n+1) (p 0))
      rw [h0]
      exact hInit
    rw [hτ p] at hr
    exact hpMarkedPairMargin_ge_through i j (F p) T h0' hr
  let C : Time := (Real.sqrt (2 * (N^2*d⁻¹ + 1))).toNNReal
  have hCB : ∀ᵐ p ∂ρ, ∀ r ≤ τ p, ∀ k, ‖hpFiniteDiffusion (p r).val k‖ ≤ (C : ℝ) := by
    filter_upwards [hSafe] with p h r hr k
    have hsq := (finiteSignedPolynomial_all_scaledSquare_le_delta (p r) k).trans
      (hpMarkedPairMargin_bounds i j (F p r) hd (h r hr)).1
    have hRaw : ((p r).val k)^2 ≤ N^2*d⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg N)
      change N^2 * (((p r).val k / N)^2) ≤ _ at h1
      rw [div_pow, ← mul_div_assoc, mul_comm (N^2), mul_div_cancel_right₀ _ (pow_ne_zero _ hN.ne')] at h1
      exact h1
    rw [show (C : ℝ) = Real.sqrt (2 * (N^2*d⁻¹+1)) from Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      hpFiniteDiffusion, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith only [hRaw])
  let k := hpFiniteMarkedRowIndex n i
  let l := hpFiniteMarkedRowIndex n j
  have hData : ∀ᵐ p ∂ρ, ∀ r ≤ τ p,
      (hpMarkedValue i (F p r) = scaledRow (p r).val k ∧
       hpJetDrift s ε i (F p r) = hpFiniteDrift s (p r).val k / N) ∧
      (hpMarkedValue j (F p r) = scaledRow (p r).val l ∧
       hpJetDrift s ε j (F p r) = hpFiniteDrift s (p r).val l / N) := by
    filter_upwards [hSafe, huaPickrellISDEFinitePointLaw_alwaysStrict s n a ha] with p h hStrict r hr
    obtain ⟨_, hmi, hmj⟩ := hpMarkedPairMargin_bounds i j (F p r) hd (h r hr)
    have hNZ (m : ZeroIndex) (hm : d ≤ hpMarkedMargin m (F p r)) : hpMarkedValue m (F p r) ≠ 0 :=
      abs_pos.mp (hd.trans_le (hm.trans (hpMarkedMargin_le_abs m (F p r))))
    exact ⟨⟨signedParticle_finitePolynomial_eq_marked_of_nonzero n (p r) i hi (hNZ i hmi),
        hpFinite_scaledDrift_eq_markedJet s n (p r) i hi (hStrict r) (hNZ i hmi)⟩,
      ⟨signedParticle_finitePolynomial_eq_marked_of_nonzero n (p r) j hj (hNZ j hmj),
        hpFinite_scaledDrift_eq_markedJet s n (p r) j hj (hStrict r) (hNZ j hmj)⟩⟩
  have hRes (p : Path (W (n+1))) (r : Time) (m : ZeroIndex) (u : Fin (n+1))
      (h : ∀ v ≤ r, hpMarkedValue m (F p v) = scaledRow (p v).val u ∧
        hpJetDrift s ε m (F p v) = hpFiniteDrift s (p v).val u / N) :
      hpMarkedResidual s ε m r (F p) = ε * hpFiniteParticleResidual s u r p := by
    have hJ : timeIntegral (fun t => hpJetDrift s ε m (F p t)) r =
        ε * timeIntegral (fun t => hpFiniteDrift s (p t).val u) r := by
      unfold timeIntegral
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le r.coe_nonneg] at hv
      change hpJetDrift s ε m (F p v.toNNReal) = ε * hpFiniteDrift s (p v.toNNReal).val u
      rw [(h v.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hv.2)).2, div_eq_inv_mul]
    rw [hpMarkedResidual, (h r le_rfl).1, (h 0 bot_le).1, hJ, hpFiniteParticleResidual]
    simp only [scaledRow, div_eq_inv_mul]
    ring
  have hBr (p : Path (W (n+1))) (r : Time)
      (h : ∀ v ≤ r, hpMarkedValue i (F p v) = scaledRow (p v).val k) :
      hpMarkedBracket ε i j r (F p) = ε^2 * hpFiniteParticleBracket k l r p := by
    by_cases he : i = j
    · have hkl : k = l := hDistinct.mpr he
      rw [hpMarkedBracket, ite_eq_left he, hpFiniteParticleBracket]
      simp only [hkl.symm, ite_true]
      unfold timeIntegral
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le r.coe_nonneg] at hv
      change 2 * (hpMarkedValue i (F p v.toNNReal)^2 + ε^2) =
        ε^2 * (hpFiniteDiffusion (p v.toNNReal).val k * hpFiniteDiffusion (p v.toNNReal).val k)
      rw [h v.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hv.2), ← hpFinite_scaledVariance]
      simp only [ε, inv_pow]
      ring
    · have hkl : k ≠ l := he ∘ hDistinct.mp
      simp [hpMarkedBracket, hpFiniteParticleBracket, he, hkl, timeIntegral]
  let U (t : Time) (p : Path (W (n+1))) := hpFiniteParticleResidual s k (min t (τ p)) p
  let V (t : Time) (p : Path (W (n+1))) := U t p * hpFiniteParticleResidual s l (min t (τ p)) p -
    hpFiniteParticleBracket k l (min t (τ p)) p
  have hU (t : Time) : hpStoppedMarkedResidual s ε i i j T d t ∘ F =ᵐ[ρ] fun p => ε * U t p := by
    filter_upwards [hData] with p hp
    change hpMarkedResidual s ε i (min t (hpPairExit i j T d (F p))) (F p) = _
    rw [← hτ p]
    exact hRes p _ i k (fun r hr => (hp r (hr.trans (min_le_right _ _))).1)
  have hV (t : Time) : hpStoppedMarkedCompensated s ε i j T d t ∘ F =ᵐ[ρ] fun p => ε^2 * V t p := by
    filter_upwards [hData] with p hp
    let r := min t (τ p)
    have hd' (v : Time) (hv : v ≤ r) := hp v (hv.trans (min_le_right _ _))
    change hpMarkedResidual s ε i (min t (hpPairExit i j T d (F p))) (F p) *
      hpMarkedResidual s ε j (min t (hpPairExit i j T d (F p))) (F p) -
      hpMarkedBracket ε i j (min t (hpPairExit i j T d (F p))) (F p) = _
    rw [← hτ p, hRes p r i k (fun v hv => (hd' v hv).1),
      hRes p r j l (fun v hv => (hd' v hv).2), hBr p r (fun v hv => (hd' v hv).1.1)]
    dsimp only [V, U, r]
    ring
  obtain ⟨⟨hUi, hUe⟩, ⟨hVi, hVe⟩⟩ :=
    huaPickrellISDEFinitePointLaw_stoppedParticles s n a Q hQa hQc T C hCB k l
  have hscale {G : Time → Path (W (n+1)) → ℝ} (z : ℝ)
      (h : ∀ a b, a ≤ b → ∀ A : Set (Path (W (n+1))), MeasurableSet[pathFiltration a] A →
        (∫ p in A, G b p ∂ρ) = ∫ p in A, G a p ∂ρ) :
      ∀ a b, a ≤ b → ∀ A : Set (Path (W (n+1))), MeasurableSet[pathFiltration a] A →
        (∫ p in A, z * G b p ∂ρ) = ∫ p in A, z * G a p ∂ρ := by
    intro a b hab A hA
    simp only [integral_const_mul, h a b hab A hA]
  have hU' := stoppedPathTests_map ρ pathFiltration pathFiltration F hF.measurable hFa
    (hpStoppedMarkedResidual s ε i i j T d) (fun t => (measurable_hpStoppedMarkedResidual s ε i i j T d t).aemeasurable)
    (fun t p => ε * U t p) hU (fun t => (hUi t).const_mul ε) (hscale ε hUe)
  have hV' := stoppedPathTests_map ρ pathFiltration pathFiltration F hF.measurable hFa
    (hpStoppedMarkedCompensated s ε i j T d) (fun t => (measurable_hpStoppedMarkedCompensated s ε i j T d t).aemeasurable)
    (fun t p => ε^2 * V t p) hV (fun t => (hVi t).const_mul (ε^2)) (hscale (ε^2) hVe)
  change hpRawPastTests (ρ.map F) _ ∧ hpRawPastTests (ρ.map F) _
  exact ⟨hU',hV'⟩

end GLNSpde
