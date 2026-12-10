import GLNSpde.Entire.HuaPickrellContourCovariation
import GLNSpde.Entire.HuaPickrellReciprocalGraph
import GLNSpde.Entire.HuaPickrellSimpleResidue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Deterministic contour integration of the signed logarithmic bracket
in (68), on circles isolating the labeled simple zeros. -/

noncomputable section

open Filter Set MeasureTheory Complex Metric
open scoped Interval Topology

namespace GLNSpde

open Draft

theorem circleIntegral_tsum_of_norm_bound {ι : Type*} [Countable ι]
    {G : ι → ℂ → ℂ} {b : ι → ℝ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hG : ∀ i, ContinuousOn (G i) (sphere c r)) (hb : Summable b)
    (hBound : ∀ i z, z ∈ sphere c r → ‖G i z‖ ≤ b i) :
    (∮ z in C(c,r), ∑' i, G i z) = ∑' i, ∮ z in C(c,r), G i z := by
  have hS (θ : ℝ) : circleMap c r θ ∈ sphere c r := by
    have h := mem_range_self (f := circleMap c r) θ
    rwa [range_circleMap, abs_of_nonneg hr] at h
  have hderiv : Continuous (deriv (circleMap c r)) := by
    rw [show deriv (circleMap c r) = (fun θ => circleMap 0 r θ * I) from funext (deriv_circleMap c r)]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hCont (i : ι) : Continuous (fun θ : ℝ => deriv (circleMap c r) θ • G i (circleMap c r θ)) := by
    have hc : Continuous (fun θ : ℝ => G i (circleMap c r θ)) := continuousOn_univ.mp
      ((hG i).comp' (continuous_circleMap c r).continuousOn (fun θ _ => hS θ))
    exact hderiv.smul hc
  have hNorm (i : ι) (θ : ℝ) : ‖deriv (circleMap c r) θ • G i (circleMap c r θ)‖ ≤ r * b i := by
    calc
      _ = r * ‖G i (circleMap c r θ)‖ := by simp [abs_of_nonneg hr]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBound i _ (hS θ)) hr
  have hSum (θ : ℝ) : Summable (fun i => G i (circleMap c r θ)) :=
    hb.of_norm_bounded (fun i => hBound i _ (hS θ))
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 2 * Real.pi)
    (f := fun θ => deriv (circleMap c r) θ • ∑' i, G i (circleMap c r θ))
    (fun i (_ : ℝ) => r * b i) (fun i => (hCont i).stronglyMeasurable.aestronglyMeasurable)
    (fun i => ae_of_all _ fun θ _ => hNorm i θ) (ae_of_all _ fun _ _ => hb.mul_left r)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ => (hSum θ).hasSum.const_smul (deriv (circleMap c r) θ))
  exact h.tsum_eq.symm

/-- The Brownian particle coefficient after weighting by the spectral
argument, as in the recovery of the zero coordinate. -/
def hpContourParticleNoise (f : LP (1/2)) (i : ZeroIndex) (z : ℂ) : ℂ :=
  z * glLogParticleNoise (signedParticle (signedCanonicalHomeomorph.symm f) i) z

theorem circleIntegral_weightedLogNoise_of_marked {a : ℝ} {c : ℂ} {r : ℝ}
    (ha : a ≠ 0) (hRoot : ((a : ℂ)⁻¹) ∈ ball c r) :
    (∮ z in C(c,r), z * glLogParticleNoise a z) = -(2 * (Real.pi : ℂ) * I) * (a : ℂ)⁻¹ := by
  let u := (a : ℂ)⁻¹
  let U : Set ℂ := {z | 1 - z * (a : ℂ) ≠ 0}
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hRoot)).le
  have hU : IsOpen U := isOpen_ne_fun (continuous_const.sub (continuous_id.mul_const _)) continuous_const
  have hFact (z : ℂ) : 1 - z * (a : ℂ) = -(a : ℂ) * (z-u) := by
    calc
      _ = -(a : ℂ) * z + 1 := by ring
      _ = _ := by simp only [mul_sub, neg_mul, u, mul_inv_cancel₀ haC, sub_neg_eq_add]
  have hOther (z : ℂ) (hz : z ∈ sphere c r) : z ≠ u := by
    rintro rfl
    exact (mem_ball.mp hRoot).ne (mem_sphere.mp hz)
  have hSub : sphere c r ⊆ U := fun z hz => by
    change 1 - z * (a : ℂ) ≠ 0
    rw [hFact]
    exact mul_ne_zero (neg_ne_zero.mpr haC) (sub_ne_zero.mpr (hOther z hz))
  have hD : DifferentiableOn ℂ (glLogNormalizedParticle a) U := fun z hz =>
    (hasDerivAt_glLogNormalizedParticle_of_factor_ne_zero a hz).differentiableAt.differentiableWithinAt
  have hNoise : EqOn (fun z => z * glLogParticleNoise a z)
      (fun z => z * deriv (glLogNormalizedParticle a) z) (sphere c r) := by
    intro z hz
    change z * glLogParticleNoise a z = z * deriv (glLogNormalizedParticle a) z
    rw [(hasDerivAt_glLogNormalizedParticle_of_factor_ne_zero a (hSub hz)).deriv]
  have hEq : EqOn (glLogNormalizedParticle a) (fun z => (z - u)⁻¹ • z) (sphere c r) := by
    intro z hz
    change -z * (a : ℂ) / (1 - z * (a : ℂ)) = (z-u)⁻¹ * z
    rw [hFact]
    field_simp [haC, sub_ne_zero.mpr (hOther z hz)]
  rw [circleIntegral.integral_congr hr hNoise,
    circleIntegral_mul_deriv_eq_neg_of_differentiableOn_open hr hU hSub hD,
    circleIntegral.integral_congr hr hEq]
  have hIntegral : (∮ z in C(c,r), (z-u)⁻¹ • z) = (2 * (Real.pi : ℂ) * I) • u :=
    (show DifferentiableOn ℂ id (closedBall c r) from differentiableOn_id).circleIntegral_sub_inv_smul hRoot
  rw [hIntegral]
  change -((2 * (Real.pi : ℂ) * I) • u) = _
  simp [smul_eq_mul, u, neg_mul]

theorem circleIntegral_weightedLogNoise_of_other (a : ℝ) {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hN : ∀ z ∈ closedBall c r, 1 - z * (a : ℂ) ≠ 0) :
    (∮ z in C(c,r), z * glLogParticleNoise a z) = 0 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => 1 - z * (a : ℂ)) (closedBall c r) :=
    (differentiable_const (1 : ℂ)).differentiableOn.sub (differentiableOn_id.mul_const _)
  have h : DifferentiableOn ℂ (fun z : ℂ => z * glLogParticleNoise a z) (closedBall c r) :=
    differentiableOn_id.mul ((differentiable_const (-(a : ℂ))).differentiableOn.div (hd.pow 2)
      (fun z hz => pow_ne_zero 2 (hN z hz)))
  exact (h.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr

private theorem hpLabel_root_ne_zero {f : Entire} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f roots) (j : ZeroIndex) : roots j ≠ 0 := by
  cases j with
  | inl j => exact (h.2.1 j).ne
  | inr j => exact (h.2.2.2.1 j).ne'

private theorem hpNoZero_on_isolatingSphere {f : LP (1/2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.val roots) (i : ZeroIndex) {c : ℂ} {r : ℝ}
    (hRoot : (roots i : ℂ) ∈ ball c r)
    (hOther : ∀ j ≠ i, (roots j : ℂ) ∉ closedBall c r) :
    ∀ z ∈ sphere c r, f.val.val z ≠ 0 := by
  intro z hz hf0
  obtain ⟨j, rfl⟩ := (h.2.2.2.2.1 z).mp hf0
  by_cases hj : j = i
  · subst j
    exact (mem_ball.mp hRoot).ne (mem_sphere.mp hz)
  · exact hOther j hj (sphere_subset_closedBall hz)

/-- The contour amplitude is the negative marked zero, with the usual
factor `2πI`, and is zero for every other signed particle. -/
theorem circleIntegral_hpContourParticleNoise (f : LP (1/2)) (roots : ZeroIndex → ℝ)
    (h : labelsSignedZeros f.val roots) (i j : ZeroIndex) {c : ℂ} {r : ℝ}
    (hRoot : (roots i : ℂ) ∈ ball c r)
    (hOther : ∀ k ≠ i, (roots k : ℂ) ∉ closedBall c r) :
    (∮ z in C(c,r), hpContourParticleNoise f j z) =
      if j = i then -(2 * (Real.pi : ℂ) * I) * (roots i : ℂ) else 0 := by
  let a := signedParticle (signedCanonicalHomeomorph.symm f) j
  have ha : a = (roots j)⁻¹ := signedParticle_eq_inv_labelsSignedZeros h j
  have hC : (a : ℂ) = (roots j : ℂ)⁻¹ := by rw [ha, Complex.ofReal_inv]
  have hR : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hRoot)).le
  change (∮ z in C(c,r), z * glLogParticleNoise a z) = _
  by_cases hj : j = i
  · rw [ite_eq_left hj]
    have hIn : (a : ℂ)⁻¹ ∈ ball c r := by rwa [hC, inv_inv, hj]
    rw [circleIntegral_weightedLogNoise_of_marked (by rw [ha]; exact inv_ne_zero (hpLabel_root_ne_zero h j)) hIn,
      hC, inv_inv, hj]
  · rw [ite_eq_right hj]
    apply circleIntegral_weightedLogNoise_of_other a hR
    intro z hz hZero
    have hNZ : (roots j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpLabel_root_ne_zero h j)
    have hm : z * (roots j : ℂ)⁻¹ = 1 := by simpa only [hC] using (sub_eq_zero.mp hZero).symm
    have he : z * (roots j : ℂ)⁻¹ * (roots j : ℂ) = 1 * (roots j : ℂ) :=
      congrArg (fun w : ℂ => w * (roots j : ℂ)) hm
    rw [mul_assoc, inv_mul_cancel₀ hNZ, mul_one, one_mul] at he
    exact hOther j hj (he ▸ hz)

/-- The logarithmic bracket density after both spectral derivatives in (68). -/
def hpLogarithmicNoiseBracketDensity (f : LP (1/2)) (z w : ℂ) : ℂ :=
  deriv (fun a => deriv (fun b => 2 * logarithmicCovariationKernel f.val a b) w) z

private theorem continuousOn_hpContourParticleNoise (f : LP (1/2)) (i : ZeroIndex)
    {K : Set ℂ} (hF : ∀ z ∈ K, f.val.val z ≠ 0) : ContinuousOn (hpContourParticleNoise f i) K := by
  let a := signedParticle (signedCanonicalHomeomorph.symm f) i
  have hd : Continuous (fun z : ℂ => 1 - z * (a : ℂ)) := continuous_const.sub (continuous_id.mul_const _)
  have hN : ContinuousOn (fun z : ℂ => glLogParticleNoise a z) K := by
    change ContinuousOn (fun z : ℂ => -(a : ℂ) / (1 - z * (a : ℂ))^2) K
    exact continuous_const.continuousOn.div (hd.pow 2).continuousOn
      (fun z hz => pow_ne_zero 2 (hpSignedParticle_factor_ne_zero f (hF z hz) i))
  exact continuous_id.continuousOn.mul hN

private theorem exists_hpContourParticleNoise_bound (f : LP (1/2)) {K : Set ℂ} (hK : IsCompact K)
    (hF : ∀ z ∈ K, f.val.val z ≠ 0) :
    let a := signedParticle (signedCanonicalHomeomorph.symm f)
    ∃ D ≥ (0 : ℝ), ∀ z ∈ K, ∀ i, ‖hpContourParticleNoise f i z‖ ≤ D * |a i| := by
  let v := signedCanonicalHomeomorph.symm f
  let a := signedParticle v
  obtain ⟨C, hC, hB⟩ := exists_hpLogParticle_bounds_on_compact v hK
    (fun z hz i => hpSignedParticle_factor_ne_zero f (hF z hz) i)
  obtain ⟨Z,hZ⟩ := hK.exists_bound_of_continuousOn (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn
  let R := max 0 Z
  have hR : 0 ≤ R := le_max_left _ _
  refine ⟨R * C, mul_nonneg hR hC, ?_⟩
  intro z hz i
  have hzR : ‖z‖ ≤ R := (hZ z hz).trans (le_max_right _ _)
  rw [hpContourParticleNoise, norm_mul]
  exact (mul_le_mul hzR (hB z hz i).2 (norm_nonneg _) hR).trans_eq (by rw [mul_assoc])

set_option maxHeartbeats 800000 in
/-- The two fixed spectral circles pick out the diagonal Brownian
covariation of their marked zero labels. Each contour carries the weight
of its spectral variable and the normalization `(2πI)⁻¹`. -/
theorem hpNormalizedDoubleCircleNoiseBracket (f : LP (1/2)) (roots : ZeroIndex → ℝ)
    (h : labelsSignedZeros f.val roots) (i j : ZeroIndex) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hRoot₁ : (roots i : ℂ) ∈ ball c₁ r₁)
    (hRoot₂ : (roots j : ℂ) ∈ ball c₂ r₂)
    (hOther₁ : ∀ k ≠ i, (roots k : ℂ) ∉ closedBall c₁ r₁)
    (hOther₂ : ∀ k ≠ j, (roots k : ℂ) ∉ closedBall c₂ r₂) :
    ((2 * (Real.pi : ℂ) * I)⁻¹)^2 *
      (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂), z * w * hpLogarithmicNoiseBracketDensity f z w) =
      if i = j then 2 * (roots i : ℂ)^2 else 0 := by
  classical
  let v := signedCanonicalHomeomorph.symm f
  let a := signedParticle v
  let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
  let N := hpContourParticleNoise f
  let k₀ : ℂ := 2 * (Real.pi : ℂ) * I
  have hr₁ : 0 ≤ r₁ := (dist_nonneg.trans_lt (mem_ball.mp hRoot₁)).le
  have hr₂ : 0 ≤ r₂ := (dist_nonneg.trans_lt (mem_ball.mp hRoot₂)).le
  have hF₁ := hpNoZero_on_isolatingSphere h i hRoot₁ hOther₁
  have hF₂ := hpNoZero_on_isolatingSphere h j hRoot₂ hOther₂
  obtain ⟨B, hB, hBound₁⟩ := exists_hpContourParticleNoise_bound f (isCompact_sphere c₁ r₁) hF₁
  obtain ⟨C, _, hBound₂⟩ := exists_hpContourParticleNoise_bound f (isCompact_sphere c₂ r₂) hF₂
  have hInner : EqOn (fun z => ∮ w in C(c₂,r₂), z * w * hpLogarithmicNoiseBracketDensity f z w)
      (fun z => (-2 * k₀ * (roots j : ℂ)) * N j z) (sphere c₁ r₁) := by
    intro z hz
    let G (l : ZeroIndex) (w : ℂ) := N l z * N l w
    let b (l : ZeroIndex) := (B * C) * (a l)^2
    let P (w : ℂ) := 2 * e * z * w
    have hG (l : ZeroIndex) : ContinuousOn (G l) (sphere c₂ r₂) :=
      (continuousOn_hpContourParticleNoise f l hF₂).const_mul (N l z)
    have hb : Summable b := (hpSignedParticle_sq_summable v).mul_left (B * C)
    have hNB (l : ZeroIndex) (w : ℂ) (hw : w ∈ sphere c₂ r₂) : ‖G l w‖ ≤ b l := by
      change ‖N l z * N l w‖ ≤ b l
      rw [norm_mul]
      calc
        _ ≤ (B * |a l|) * (C * |a l|) :=
          mul_le_mul (hBound₁ z hz l) (hBound₂ w hw l) (norm_nonneg _) (mul_nonneg hB (abs_nonneg _))
        _ = b l := by dsimp [b]; rw [← sq_abs (a l)]; ring
    have hEq : EqOn (fun w => z * w * hpLogarithmicNoiseBracketDensity f z w)
        (fun w => P w + 2 * (∑' l, G l w)) (sphere c₂ r₂) := by
      intro w hw
      change z * w * hpLogarithmicNoiseBracketDensity f z w = P w + 2 * (∑' l, G l w)
      have hSeries : z * w * (∑' l, glLogParticleNoise (a l) z * glLogParticleNoise (a l) w) =
          ∑' l, G l w := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro l
        dsimp [G, N, hpContourParticleNoise, a, v]
        ring
      unfold hpLogarithmicNoiseBracketDensity
      rw [mixed_deriv_hpNormalizedLogCovariation f (hF₁ z hz) (hF₂ w hw)]
      change z * w * (2 * e + 2 * (∑' l, glLogParticleNoise (a l) z * glLogParticleNoise (a l) w)) = _
      dsimp only [P]
      linear_combination 2 * hSeries
    have hP : Differentiable ℂ P := differentiable_id.const_mul _
    have hIntP : (∮ w in C(c₂,r₂), P w) = 0 := hP.differentiableOn.diffContOnCl.circleIntegral_eq_zero hr₂
    have hIntG (l : ZeroIndex) : (∮ w in C(c₂,r₂), G l w) = N l z *
        (if l = j then -k₀ * (roots j : ℂ) else 0) := by
      rw [show G l = fun w => N l z * N l w from rfl, circleIntegral.integral_const_mul]
      exact congrArg (fun x : ℂ => N l z * x) (circleIntegral_hpContourParticleNoise f roots h j l hRoot₂ hOther₂)
    change (∮ w in C(c₂,r₂), z * w * hpLogarithmicNoiseBracketDensity f z w) =
      (-2 * k₀ * (roots j : ℂ)) * N j z
    rw [circleIntegral.integral_congr hr₂ hEq]
    change (∮ w in C(c₂,r₂), P w + (fun u => 2 * (∑' l, G l u)) w) = _
    rw [circleIntegral.integral_add (hP.continuous.continuousOn.circleIntegrable hr₂)
      (((continuousOn_tsum hG hb hNB).const_mul (2 : ℂ)).circleIntegrable hr₂), hIntP, zero_add,
      circleIntegral.integral_const_mul, circleIntegral_tsum_of_norm_bound hr₂ hG hb hNB]
    simp_rw [hIntG]
    rw [tsum_eq_single j (fun l hl => by simp [hl])]
    simp only [ite_true]
    ring
  rw [circleIntegral.integral_congr hr₁ hInner, circleIntegral.integral_const_mul]
  change k₀⁻¹ ^ 2 * ((-2 * k₀ * (roots j : ℂ)) * (∮ z in C(c₁,r₁), hpContourParticleNoise f j z)) = _
  rw [circleIntegral_hpContourParticleNoise f roots h i j hRoot₁ hOther₁]
  by_cases hij : i = j
  · subst j
    have hk₀ : k₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    simp only [ite_true]
    change k₀⁻¹ ^ 2 * ((-2 * k₀ * (roots i : ℂ)) * (-k₀ * (roots i : ℂ))) = _
    field_simp [hk₀]
  · simp [hij, Ne.symm hij]

end GLNSpde
