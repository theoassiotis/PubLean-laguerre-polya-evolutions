import GLNSpde.Entire.GLPositiveContourCovariation
import GLNSpde.Entire.GLPositiveContourRoots
import GLNSpde.Entire.HuaPickrellContourNoiseBracket

/-! Deterministic double-circle evaluation of the positive logarithmic
noise in Section 2.4, equations (54) and (58). -/

noncomputable section

open Complex Metric Set
open scoped Topology

namespace GLNSpde
open Draft

/-- A single positive particle noise amplitude weighted by the spectral coordinate. -/
def glPositiveContourParticleNoise (v : UpsilonPlus) (i : ℕ) (z : ℂ) : ℂ :=
  z * glLogParticleNoise (v.val.1 i) z

private theorem glPositive_noZero_on_isolatingSphere (v : UpsilonPlus) (hv : strictPositive v.val.1)
    (i : ℕ) {c : ℂ} {r : ℝ} (hRoot : (glReciprocalZero v i : ℂ) ∈ ball c r)
    (hOther : ∀ j ≠ i, (glReciprocalZero v j : ℂ) ∉ closedBall c r) :
    ∀ z ∈ sphere c r, (positiveCanonicalHomeomorph v).val.val z ≠ 0 := by
  intro z hz hf
  obtain ⟨j, rfl⟩ := (glPositiveEntire_eq_zero_iff v hv z).mp hf
  by_cases hj : j = i
  · subst j
    exact (mem_ball.mp hRoot).ne (mem_sphere.mp hz)
  · exact hOther j hj (sphere_subset_closedBall hz)

/-- The weighted single particle contribution is `−2πI Xᵢ` for its own
circle and zero for every other label. -/
theorem circleIntegral_glPositiveContourParticleNoise (v : UpsilonPlus) (hv : strictPositive v.val.1)
    (i j : ℕ) {c : ℂ} {r : ℝ} (hRoot : (glReciprocalZero v i : ℂ) ∈ ball c r)
    (hOther : ∀ k ≠ i, (glReciprocalZero v k : ℂ) ∉ closedBall c r) :
    (∮ z in C(c,r), glPositiveContourParticleNoise v j z) =
      if j = i then -(2 * (Real.pi : ℂ) * I) * (glReciprocalZero v i : ℂ) else 0 := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hRoot)).le
  have hxi : (glReciprocalZero v i : ℂ) = (v.val.1 i : ℂ)⁻¹ := Complex.ofReal_inv _
  change (∮ z in C(c,r), z * glLogParticleNoise (v.val.1 j) z) = _
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, hxi]
    rw [hxi] at hRoot
    exact circleIntegral_weightedLogNoise_of_marked (hv.2 i).ne' hRoot
  · rw [ite_eq_right hj]
    apply circleIntegral_weightedLogNoise_of_other _ hr
    intro z hz h0
    have hm : z * (v.val.1 j : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have hxj : (v.val.1 j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv.2 j).ne'
    have he : z = (glReciprocalZero v j : ℂ) := by
      rw [glReciprocalZero, Complex.ofReal_inv]
      simpa only [mul_assoc, mul_inv_cancel₀ hxj, mul_one, one_mul] using
        congrArg (fun q : ℂ => q * (v.val.1 j : ℂ)⁻¹) hm
    exact hOther j hj (he ▸ hz)

private theorem continuousOn_glPositiveContourParticleNoise (v : UpsilonPlus) (i : ℕ)
    {K : Set ℂ} (hF : ∀ z ∈ K, (positiveCanonicalHomeomorph v).val.val z ≠ 0) :
    ContinuousOn (glPositiveContourParticleNoise v i) K := by
  let x := v.val.1 i
  have hD : Continuous (fun z : ℂ => 1 - z * (x : ℂ)) := continuous_const.sub (continuous_id.mul_const _)
  have hB : ContinuousOn (fun z => glLogParticleNoise x z) K := by
    change ContinuousOn (fun z : ℂ => -(x : ℂ) / (1 - z * (x : ℂ))^2) K
    exact continuous_const.continuousOn.div (hD.pow 2).continuousOn
      (fun z hz => pow_ne_zero 2 (glPositive_factor_ne_zero v (hF z hz) i))
  exact continuous_id.continuousOn.mul hB

private theorem exists_glPositiveContourParticleNoise_bound (v : UpsilonPlus) {K : Set ℂ} (hK : IsCompact K)
    (hF : ∀ z ∈ K, (positiveCanonicalHomeomorph v).val.val z ≠ 0) :
    ∃ D ≥ (0 : ℝ), ∀ z ∈ K, ∀ i, ‖glPositiveContourParticleNoise v i z‖ ≤ D * v.val.1 i := by
  obtain ⟨B,hB,hNoise⟩ := exists_glPositiveLogParticle_bounds_on_compact v hK hF
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn
  refine ⟨max 0 R * B, mul_nonneg (le_max_left _ _) hB, fun z hz i => ?_⟩
  rw [glPositiveContourParticleNoise, norm_mul, mul_assoc]
  exact mul_le_mul ((hR z hz).trans (le_max_right _ _)) (hNoise z hz i).2 (norm_nonneg _) (le_max_left _ _)

/-- The normalized double-circle bracket selects the diagonal noise
of the two zero labels. The two contours may coincide. -/
theorem glPositiveNormalizedDoubleCircleNoiseBracket (v : UpsilonPlus) (hv : strictPositive v.val.1)
    (i j : ℕ) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hRoot₁ : (glReciprocalZero v i : ℂ) ∈ ball c₁ r₁)
    (hRoot₂ : (glReciprocalZero v j : ℂ) ∈ ball c₂ r₂)
    (hOther₁ : ∀ k ≠ i, (glReciprocalZero v k : ℂ) ∉ closedBall c₁ r₁)
    (hOther₂ : ∀ k ≠ j, (glReciprocalZero v k : ℂ) ∉ closedBall c₂ r₂) :
    ((2 * (Real.pi : ℂ) * I)⁻¹)^2 *
      (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂),
        z * w * glLogCovariationDensity (positiveCanonicalHomeomorph v).val z w) =
      if i = j then (glReciprocalZero v i : ℂ)^2 else 0 := by
  let f := positiveCanonicalHomeomorph v
  let k₀ : ℂ := 2 * (Real.pi : ℂ) * I
  let N := glPositiveContourParticleNoise v
  have hr₁ : 0 ≤ r₁ := (dist_nonneg.trans_lt (mem_ball.mp hRoot₁)).le
  have hr₂ : 0 ≤ r₂ := (dist_nonneg.trans_lt (mem_ball.mp hRoot₂)).le
  have hF₁ := glPositive_noZero_on_isolatingSphere v hv i hRoot₁ hOther₁
  have hF₂ := glPositive_noZero_on_isolatingSphere v hv j hRoot₂ hOther₂
  obtain ⟨B,hB,hBound₁⟩ := exists_glPositiveContourParticleNoise_bound v (isCompact_sphere c₁ r₁) hF₁
  obtain ⟨C,_,hBound₂⟩ := exists_glPositiveContourParticleNoise_bound v (isCompact_sphere c₂ r₂) hF₂
  have hInner : EqOn (fun z => ∮ w in C(c₂,r₂), z * w * glLogCovariationDensity f.val z w)
      (fun z => (-k₀ * (glReciprocalZero v j : ℂ)) * N j z) (sphere c₁ r₁) := by
    intro z hz
    let G (l : ℕ) (w : ℂ) := N l z * N l w
    let b (l : ℕ) := (B*C) * (v.val.1 l)^2
    have hG (l : ℕ) : ContinuousOn (G l) (sphere c₂ r₂) :=
      (continuousOn_glPositiveContourParticleNoise v l hF₂).const_mul (N l z)
    have hb : Summable b := (positiveState_square_summable v).mul_left _
    have hNB (l : ℕ) (w : ℂ) (hw : w ∈ sphere c₂ r₂) : ‖G l w‖ ≤ b l := by
      change ‖N l z * N l w‖ ≤ b l
      rw [norm_mul]
      exact (mul_le_mul (hBound₁ z hz l) (hBound₂ w hw l) (norm_nonneg _)
        (mul_nonneg hB (v.property.1.2 l))).trans_eq (by dsimp [b]; ring)
    have hEq : EqOn (fun w => z * w * glLogCovariationDensity f.val z w)
        (fun w => ∑' l, G l w) (sphere c₂ r₂) := by
      intro w hw
      change z * w * glLogCovariationDensity (positiveCanonicalHomeomorph v).val z w = ∑' l, G l w
      rw [glPositiveLogCovariationDensity_eq_tsum_offZero v (hF₁ z hz) (hF₂ w hw), ← tsum_mul_left]
      apply tsum_congr
      intro l
      dsimp [G, N, glPositiveContourParticleNoise]
      ring
    have hIntG (l : ℕ) : (∮ w in C(c₂,r₂), G l w) =
        N l z * (if l = j then -k₀ * (glReciprocalZero v j : ℂ) else 0) := by
      rw [show G l = fun w => N l z * N l w from rfl, circleIntegral.integral_const_mul]
      exact congrArg (fun q : ℂ => N l z * q)
        (circleIntegral_glPositiveContourParticleNoise v hv j l hRoot₂ hOther₂)
    change (∮ w in C(c₂,r₂), z * w * glLogCovariationDensity f.val z w) = _
    rw [circleIntegral.integral_congr hr₂ hEq, circleIntegral_tsum_of_norm_bound hr₂ hG hb hNB]
    simp_rw [hIntG]
    rw [tsum_eq_single j]
    · simp [mul_comm]
    · intro l hl
      simp [hl]
  change k₀⁻¹^2 * (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂), z * w * glLogCovariationDensity f.val z w) = _
  rw [circleIntegral.integral_congr hr₁ hInner, circleIntegral.integral_const_mul,
    circleIntegral_glPositiveContourParticleNoise v hv i j hRoot₁ hOther₁]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hk : k₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
    change k₀⁻¹^2 * (-k₀ * (glReciprocalZero v i : ℂ) * (-k₀ * (glReciprocalZero v i : ℂ))) = _
    field_simp [hk]
  · simp [hij, Ne.symm hij]

/-- The reciprocal Itô change of coordinates multiplies each bracket by
two negative inverse-square factors and gives the particle bracket. -/
theorem glInverseZeroItoNoiseBracket_eq_particleBracket (v : UpsilonPlus)
    (hv : strictPositive v.val.1) (i j : ℕ) :
    (-(v.val.1 i)^2) * (-(v.val.1 j)^2) * (if i = j then (glReciprocalZero v i)^2 else 0) =
      if i = j then (v.val.1 i)^2 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [glReciprocalZero, ite_true]
    field_simp [(hv.2 i).ne']
  · simp [h]

end GLNSpde
