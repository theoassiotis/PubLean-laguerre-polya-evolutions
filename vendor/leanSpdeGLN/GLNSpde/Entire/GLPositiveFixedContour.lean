import GLNSpde.Entire.FixedContourTimeIntegral
import GLNSpde.Entire.GLPositiveContourDrift
import GLNSpde.Entire.GLPositiveContourNoiseBracket
import GLNSpde.Entire.GLPositiveContourJointContinuity
import GLNSpde.Entire.GLPositiveZeroWindows

/-! The actual real residual and bracket obtained by integrating the
positive logarithmic equation on a fixed isolating window. -/

noncomputable section

open Complex Metric Set
open scoped Topology

namespace GLNSpde
open Draft

/-- Normalization for a counterclockwise contour integral. -/
def glContourNormalization : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹

private theorem glContourNormalization_mul : glContourNormalization * (2 * (Real.pi : ℂ) * I) = 1 :=
  inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)

/-- The zeroth residue extracts the labeled reciprocal coordinate itself. -/
theorem glFixedContour_normalizedRoot (p : Path LPPlus) (i : ℕ) (t : Time)
    {c : ℂ} {r : ℝ} (hp : strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1)
    (hIso : glPositiveDiskIsolatesZero p i t c r) :
    glContourNormalization * (∮ z in C(c,r), z * logDeriv (p t).val.val z) =
      (glReciprocalZeroOnPath p i t : ℂ) := by
  obtain ⟨hR,hZ,hS,hNo⟩ := glPositiveDiskIsolatesZero_simpleRoot hp hIso
  rw [circleIntegral_mul_logDeriv_of_simpleRoot (p t).val hR hZ hS hNo,
    ← mul_assoc, glContourNormalization_mul, one_mul]

set_option maxHeartbeats 700000 in
/-- In a fixed spectral circle on a time window, the integral of the
logarithmic equation residual gives the literal real zero residual (59). -/
theorem glFixedContour_extract_root (θ : ℝ) (p : Path LPPlus) (i : ℕ)
    {a b : Time} (hab : a ≤ b) {c : ℂ} {r : ℝ}
    (hp : ∀ q ∈ Icc a b, strictPositive (positiveCanonicalHomeomorph.symm (p q)).val.1)
    (hIso : ∀ q ∈ Icc a b, glPositiveDiskIsolatesZero p i q c r) :
    glContourNormalization * (∮ z in C(c,r),
      z * (logDeriv (p b).val.val z - logDeriv (p a).val.val z -
        ∫ q in (a : ℝ)..(b : ℝ), deriv (glLogarithmicDrift θ (p q.toNNReal).val) z)) =
      ((glReciprocalZeroOnPath p i b - glReciprocalZeroOnPath p i a -
        ∫ q in (a : ℝ)..(b : ℝ), glContourZeroDrift θ (positiveCanonicalHomeomorph.symm (p q.toNNReal)) i : ℝ) : ℂ) := by
  let D (q : ℝ) (z : ℂ) := deriv (glLogarithmicDrift θ (p q.toNNReal).val) z
  let K := Icc (a : ℝ) (b : ℝ)
  let S := sphere c r
  have hA : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hB : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp (hIso a hA).1)).le
  have hAB : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hF (q : Time) (hq : q ∈ Icc a b) (z : ℂ) (hz : z ∈ S) : (p q).val.val z ≠ 0 :=
    glPositiveDiskIsolatesZero_sphere_ne_zero (hp q hq) (hIso q hq) z hz
  let J (q : ℝ × ℂ) : Entire × ℂ := ((p q.1.toNNReal).val, q.2)
  have hJ : Continuous J :=
    (continuous_subtype_val.comp (p.continuous.comp
      (continuous_real_toNNReal.comp continuous_fst))).prodMk continuous_snd
  have hD : ContinuousOn (Function.uncurry D) (K ×ˢ S) := by
    change ContinuousOn ((fun q : Entire × ℂ => deriv (glLogarithmicDrift θ q.1) q.2) ∘ J) _
    apply (continuousOn_glLogarithmicDrift_and_deriv θ).2.comp hJ.continuousOn
    intro q hq
    change (p q.1.toNNReal).val.val q.2 ≠ 0
    exact hF q.1.toNNReal (hpFixedContour_time_mem hq.1) q.2 hq.2
  have hW : ContinuousOn (Function.uncurry (fun q z => z * D q z)) (K ×ˢ S) := by
    change ContinuousOn (fun q : ℝ × ℂ => q.2 * (Function.uncurry D) q) _
    exact continuous_snd.continuousOn.mul hD
  have hFlip : ContinuousOn (Function.uncurry (fun z q => D q z)) (S ×ˢ K) := by
    change ContinuousOn ((Function.uncurry D) ∘ (Prod.swap : ℂ × ℝ → ℝ × ℂ)) (S ×ˢ K)
    exact hD.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩)
  have hT : ContinuousOn (fun z => ∫ q in (a : ℝ)..(b : ℝ), D q z) S :=
    continuousOn_fixedTimeIntegral (A := S) (D := fun z q => D q z) hAB hFlip
  have hL (q : Time) (hq : q ∈ Icc a b) :
      CircleIntegrable (fun z => z * logDeriv (p q).val.val z) c r := by
    have hLog : ContinuousOn (logDeriv (p q).val.val) S :=
      (differentiable_deriv_entire (p q).val).continuous.continuousOn.div
        (p q).val.val.continuous.continuousOn (hF q hq)
    exact (continuous_id.continuousOn.mul hLog).circleIntegrable hr
  have hDT : CircleIntegrable (fun z => z * ∫ q in (a : ℝ)..(b : ℝ), D q z) c r :=
    (continuous_id.continuousOn.mul hT).circleIntegrable hr
  have hI : glContourNormalization * (∮ z in C(c,r), z * ∫ q in (a : ℝ)..(b : ℝ), D q z) =
      ((∫ q in (a : ℝ)..(b : ℝ), glContourZeroDrift θ (positiveCanonicalHomeomorph.symm (p q.toNNReal)) i : ℝ) : ℂ) := by
    have hSwap : (∮ z in C(c,r), z * ∫ q in (a : ℝ)..(b : ℝ), D q z) =
        ∫ q in (a : ℝ)..(b : ℝ), ∮ z in C(c,r), z * D q z := by
      rw [← fixedCircleIntegral_timeIntegral hAB hr (D := fun q z => z * D q z) hW]
      exact circleIntegral.integral_congr hr (fun z _ =>
        (intervalIntegral.integral_const_mul z (fun q => D q z)).symm)
    rw [hSwap, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hAB] at hq
    have hqt := hpFixedContour_time_mem hq
    let v := positiveCanonicalHomeomorph.symm (p q.toNNReal)
    have he : positiveCanonicalHomeomorph v = p q.toNNReal := positiveCanonicalHomeomorph.apply_symm_apply _
    have h := normalized_circleIntegral_glLogarithmicDriftDerivative θ v (hp _ hqt) i
      (hIso _ hqt).1 (hIso _ hqt).2
    rw [he] at h
    exact h
  have hSplit : (∮ z in C(c,r), z * (logDeriv (p b).val.val z - logDeriv (p a).val.val z -
      ∫ q in (a : ℝ)..(b : ℝ), D q z)) =
      (∮ z in C(c,r), z * logDeriv (p b).val.val z) -
        (∮ z in C(c,r), z * logDeriv (p a).val.val z) -
        (∮ z in C(c,r), z * ∫ q in (a : ℝ)..(b : ℝ), D q z) := by
    rw [← circleIntegral.integral_sub (hL b hB) (hL a hA)]
    have hSub := circleIntegral.integral_sub ((hL b hB).sub (hL a hA)) hDT
    simp only [Pi.sub_apply] at hSub
    exact (circleIntegral.integral_congr hr (fun z _ => by ring)).trans hSub
  change glContourNormalization * (∮ z in C(c,r), z * (logDeriv (p b).val.val z -
    logDeriv (p a).val.val z - ∫ q in (a : ℝ)..(b : ℝ), D q z)) = _
  rw [hSplit, mul_sub, mul_sub,
    glFixedContour_normalizedRoot p i b (hp b hB) (hIso b hB),
    glFixedContour_normalizedRoot p i a (hp a hA) (hIso a hA), hI, Complex.ofReal_sub, Complex.ofReal_sub]

set_option maxHeartbeats 700000 in
/-- The two fixed-circle integrals commute with the time integral of
(54). The extracted real compensator is the diagonal integral of `Xᵢ²`. -/
theorem glFixedContour_extract_bracket (p : Path LPPlus) (i j : ℕ)
    {a b : Time} (hab : a ≤ b) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hp : ∀ q ∈ Icc a b, strictPositive (positiveCanonicalHomeomorph.symm (p q)).val.1)
    (hIso₁ : ∀ q ∈ Icc a b, glPositiveDiskIsolatesZero p i q c₁ r₁)
    (hIso₂ : ∀ q ∈ Icc a b, glPositiveDiskIsolatesZero p j q c₂ r₂) :
    glContourNormalization^2 * (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂),
      z * w * (∫ q in (a : ℝ)..(b : ℝ), glLogCovariationDensity (p q.toNNReal).val z w)) =
      ((if i = j then ∫ q in (a : ℝ)..(b : ℝ), (glReciprocalZeroOnPath p i q.toNNReal)^2 else 0 : ℝ) : ℂ) := by
  let D (q : ℝ) (z w : ℂ) := glLogCovariationDensity (p q.toNNReal).val z w
  have hAB : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hA : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hr₁ : 0 ≤ r₁ := (dist_nonneg.trans_lt (mem_ball.mp (hIso₁ a hA).1)).le
  have hr₂ : 0 ≤ r₂ := (dist_nonneg.trans_lt (mem_ball.mp (hIso₂ a hA).1)).le
  let J (q : ℝ × (ℂ × ℂ)) : LPPlus × (ℂ × ℂ) := (p q.1.toNNReal, q.2)
  have hJ : Continuous J := (p.continuous.comp (continuous_real_toNNReal.comp continuous_fst)).prodMk continuous_snd
  have hD : ContinuousOn (fun q : ℝ × (ℂ × ℂ) => D q.1 q.2.1 q.2.2)
      (Icc (a : ℝ) (b : ℝ) ×ˢ (sphere c₁ r₁ ×ˢ sphere c₂ r₂)) := by
    change ContinuousOn ((fun q : LPPlus × (ℂ × ℂ) => glLogCovariationDensity q.1.val q.2.1 q.2.2) ∘ J) _
    apply continuousOn_glLogCovariationDensity_offZero.comp hJ.continuousOn
    intro q hq
    have hqt := hpFixedContour_time_mem hq.1
    change (p q.1.toNNReal).val.val q.2.1 ≠ 0 ∧ (p q.1.toNNReal).val.val q.2.2 ≠ 0
    exact ⟨glPositiveDiskIsolatesZero_sphere_ne_zero (hp _ hqt) (hIso₁ _ hqt) _ hq.2.1,
      glPositiveDiskIsolatesZero_sphere_ne_zero (hp _ hqt) (hIso₂ _ hqt) _ hq.2.2⟩
  have hW : ContinuousOn (fun q : ℝ × (ℂ × ℂ) => q.2.1 * q.2.2 * D q.1 q.2.1 q.2.2)
      (Icc (a : ℝ) (b : ℝ) ×ˢ (sphere c₁ r₁ ×ˢ sphere c₂ r₂)) :=
    (((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)).continuousOn).mul hD
  have hR : (if i = j then ∫ q in (a : ℝ)..(b : ℝ), (glReciprocalZeroOnPath p i q.toNNReal)^2 else 0 : ℝ) =
      ∫ q in (a : ℝ)..(b : ℝ), if i = j then (glReciprocalZeroOnPath p i q.toNNReal)^2 else 0 := by
    by_cases hij : i = j <;> simp [hij]
  have hSwap : (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂),
      z * w * (∫ q in (a : ℝ)..(b : ℝ), D q z w)) =
      ∫ q in (a : ℝ)..(b : ℝ), ∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂), z * w * D q z w := by
    rw [← fixedDoubleCircleIntegral_timeIntegral hAB hr₁ hr₂
      (D := fun q z w => z * w * D q z w) hW]
    apply circleIntegral.integral_congr hr₁
    intro z _
    exact circleIntegral.integral_congr hr₂ (fun w _ =>
      (intervalIntegral.integral_const_mul (z*w) (fun q => D q z w)).symm)
  change glContourNormalization^2 * (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂),
    z * w * (∫ q in (a : ℝ)..(b : ℝ), D q z w)) = _
  rw [hSwap, ← intervalIntegral.integral_const_mul, hR, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le hAB] at hq
  have hqt := hpFixedContour_time_mem hq
  let v := positiveCanonicalHomeomorph.symm (p q.toNNReal)
  have he : positiveCanonicalHomeomorph v = p q.toNNReal := positiveCanonicalHomeomorph.apply_symm_apply _
  have h := glPositiveNormalizedDoubleCircleNoiseBracket v (hp _ hqt) i j
    (hIso₁ _ hqt).1 (hIso₂ _ hqt).1 (hIso₁ _ hqt).2 (hIso₂ _ hqt).2
  rw [he] at h
  change (2 * (Real.pi : ℂ) * I)⁻¹ ^ 2 * (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂),
    z * w * glLogCovariationDensity (p q.toNNReal).val z w) =
    ((if i = j then (glReciprocalZeroOnPath p i q.toNNReal)^2 else 0 : ℝ) : ℂ)
  rw [h]
  split <;> push_cast <;> rfl

end GLNSpde
