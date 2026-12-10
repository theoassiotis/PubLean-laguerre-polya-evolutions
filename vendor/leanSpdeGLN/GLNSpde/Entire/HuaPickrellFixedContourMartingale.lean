import GLNSpde.Entire.WeightedContourMartingale
import GLNSpde.Entire.FixedContourTimeIntegral
import GLNSpde.Entire.HuaPickrellContourDrift
import GLNSpde.Entire.HuaPickrellContourNoiseBracket
import GLNSpde.Entire.LogarithmicCovariationJointContinuity

/-! Fixed-circle extraction of the stopped zero martingale and its real
compensated product from the logarithmic-derivative tests in (68)–(69). -/

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- Continuity of the differentiated logarithmic drift on the zero-free domain. -/
theorem continuousOn_hpLogarithmicDriftDerivative (s : ℂ) :
    ContinuousOn (fun q : Entire × ℂ => deriv (hpLogarithmicDrift s q.1) q.2)
      {q | q.1.val q.2 ≠ 0} := by
  have hP : Continuous (fun q : Entire × ℂ => -2 * ((s.im : ℂ) + q.2)) :=
    (continuous_const.add continuous_snd).const_mul _
  have hG := (continuousOn_glLogarithmicDrift_and_deriv (-2 * s.re)).2
  apply (hP.continuousOn.add (hG.const_mul 2)).congr
  intro q hq
  have hp : HasDerivAt (fun w : ℂ => -(2 * (s.im : ℂ) * w + w^2))
      (-2 * ((s.im : ℂ) + q.2)) q.2 := by
    have hi := hasDerivAt_id q.2
    convert (((hi.const_mul (2 * (s.im : ℂ))).fun_add (hi.pow 2)).neg) using 1
    · funext w
      simp
    · norm_num [id]
      ring
  exact (hp.fun_add
    (((differentiableAt_glLogarithmicDrift (-2 * s.re) q.1 q.2 hq).hasDerivAt).const_mul 2)).deriv

/-- Joint continuity of the exact signed logarithmic bracket density,
including on the diagonal at every point off the spectral zero sets. -/
theorem continuousOn_hpLogarithmicNoiseBracketDensity :
    ContinuousOn (fun q : LP (1/2) × (ℂ × ℂ) =>
      hpLogarithmicNoiseBracketDensity q.1 q.2.1 q.2.2)
      {q | q.1.val.val q.2.1 ≠ 0 ∧ q.1.val.val q.2.2 ≠ 0} := by
  let J (q : LP (1/2) × (ℂ × ℂ)) : Entire × (ℂ × ℂ) := (q.1.val, q.2)
  have hJ : Continuous J := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  change ContinuousOn ((fun q : Entire × (ℂ × ℂ) =>
    deriv (fun a => deriv (fun b => (2 : ℂ) * logarithmicCovariationKernel q.1 a b) q.2.2) q.2.1) ∘ J) _
  exact (continuousOn_logarithmicCovariationMixedDeriv_offZero 2).comp hJ.continuousOn
    (fun _ hq => hq)

/-- The real drift of the zero itself in (69), before taking reciprocals. -/
def hpFixedContourRootDrift (s : ℂ) (f : Entire) (u : ℝ) : ℝ :=
  2 * (s.re + 1) * u + 2 * u^2 * (logDeriv (dslope f.val (u : ℂ)) (u : ℂ)).re

private def hpContourNormalization : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹

private theorem hpContourNormalization_mul :
    hpContourNormalization * (2 * (Real.pi : ℂ) * I) = 1 :=
  inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)

private theorem hpFixedContour_otherZero {f : Entire} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f roots) (i : ZeroIndex) {c : ℂ} {r : ℝ}
    (hOut : ∀ j ≠ i, (roots j : ℂ) ∉ closedBall c r) :
    ∀ z ∈ closedBall c r, z ≠ (roots i : ℂ) → f.val z ≠ 0 := by
  intro z hz hne hZ
  obtain ⟨j, rfl⟩ := (h.2.2.2.2.1 z).mp hZ
  exact hOut j (fun hj => hne (by rw [hj])) hz

private theorem hpFixedContour_nonzeroSphere {f : Entire} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f roots) (i : ZeroIndex) {c : ℂ} {r : ℝ}
    (hIn : (roots i : ℂ) ∈ ball c r)
    (hOut : ∀ j ≠ i, (roots j : ℂ) ∉ closedBall c r) :
    ∀ z ∈ sphere c r, f.val z ≠ 0 := by
  intro z hz
  apply hpFixedContour_otherZero h i hOut z (sphere_subset_closedBall hz)
  intro hEq
  rw [hEq] at hz
  exact (mem_ball.mp hIn).ne (mem_sphere.mp hz)

private theorem hpFixedContour_regularLogDerivative_isReal
    {f : LP (1/2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.val roots) (i : ZeroIndex) :
    ((logDeriv (dslope f.val.val (roots i : ℂ)) (roots i : ℂ)).re : ℂ) =
      logDeriv (dslope f.val.val (roots i : ℂ)) (roots i : ℂ) := by
  have hR : roots i ≠ 0 := by
    cases i with
    | inl i => exact (h.2.1 i).ne
    | inr i => exact (h.2.2.2.1 i).ne'
  let y := signedParticle (signedCanonicalHomeomorph.symm f) i
  have hy : y = (roots i)⁻¹ := signedParticle_eq_inv_labelsSignedZeros h i
  have hu : (y : ℂ)⁻¹ = (roots i : ℂ) := by rw [hy, Complex.ofReal_inv, inv_inv]
  have hS : deriv f.val.val ((y : ℂ)⁻¹) ≠ 0 := hu ▸ h.2.2.2.2.2 i
  have hyNZ : y ≠ 0 := by rw [hy]; exact inv_ne_zero hR
  obtain hEq := huaPickrell_regularLogDerivative_of_simpleParticle f i hyNZ hS
  dsimp only at hEq
  change logDeriv (dslope f.val.val ((y : ℂ)⁻¹)) ((y : ℂ)⁻¹) = _ at hEq
  rw [hu] at hEq
  rw [hEq, Complex.ofReal_re]

private theorem hpFixedContour_normalizedRoot (f : LP (1/2)) (roots : ZeroIndex → ℝ)
    (h : labelsSignedZeros f.val roots) (i : ZeroIndex) {c : ℂ} {r : ℝ}
    (hIn : (roots i : ℂ) ∈ ball c r)
    (hOut : ∀ j ≠ i, (roots j : ℂ) ∉ closedBall c r) :
    hpContourNormalization * (∮ z in C(c,r), z * logDeriv f.val.val z) = (roots i : ℂ) := by
  rw [circleIntegral_mul_logDeriv_of_simpleRoot f.val hIn
    ((h.2.2.2.2.1 _).mpr ⟨i,rfl⟩) (h.2.2.2.2.2 i)
    (hpFixedContour_otherZero h i hOut), ← mul_assoc, hpContourNormalization_mul, one_mul]

/-- The normalized differentiated logarithmic drift is the real zero drift
on a circle isolating one simple labelled zero. -/
theorem hpFixedContour_normalizedRootDrift (s : ℂ) (f : LP (1/2)) (roots : ZeroIndex → ℝ)
    (h : labelsSignedZeros f.val roots) (i : ZeroIndex) {c : ℂ} {r : ℝ}
    (hIn : (roots i : ℂ) ∈ ball c r)
    (hOut : ∀ j ≠ i, (roots j : ℂ) ∉ closedBall c r) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ z in C(c,r), z * deriv (hpLogarithmicDrift s f.val) z) =
      (hpFixedContourRootDrift s f.val (roots i) : ℂ) := by
  change hpContourNormalization * _ = _
  rw [circleIntegral_hpLogarithmicDriftDerivative_of_simpleRoot s f.val hIn
    ((h.2.2.2.2.1 _).mpr ⟨i,rfl⟩) (h.2.2.2.2.2 i)
    (hpFixedContour_otherZero h i hOut), ← mul_assoc, hpContourNormalization_mul, one_mul]
  unfold hpFixedContourRootDrift
  push_cast
  rw [hpFixedContour_regularLogDerivative_isReal h i]

/-- The increment of the differentiated logarithm after subtracting (68)'s
drift. The mask permits a fixed circle selected on a past event. -/
def hpFixedContourLogResidual {Ω : Type*} (s : ℂ) (X : Ω → Path (LP (1/2)))
    (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) (z : ℂ) : ℂ :=
  E.indicator (fun ω => logDeriv (X ω (b t ω)).val.val z - logDeriv (X ω (a ω)).val.val z -
    ∫ q in (a ω : ℝ)..(b t ω : ℝ), deriv (hpLogarithmicDrift s (X ω q.toNNReal).val) z) ω

/-- The bilinear bracket compensator of the increment on the same window. -/
def hpFixedContourLogCompensator {Ω : Type*} (X : Ω → Path (LP (1/2)))
    (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) (z w : ℂ) : ℂ :=
  E.indicator (fun ω => ∫ q in (a ω : ℝ)..(b t ω : ℝ),
    hpLogarithmicNoiseBracketDensity (X ω q.toNNReal) z w) ω

/-- The real zero residual on the chosen window. -/
def hpFixedContourRootResidual {Ω : Type*} (s : ℂ) (X : Ω → Path (LP (1/2)))
    (roots : Ω → Time → ZeroIndex → ℝ) (i : ZeroIndex) (a : Ω → Time)
    (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) : ℝ :=
  E.indicator (fun ω => roots ω (b t ω) i - roots ω (a ω) i -
    ∫ q in (a ω : ℝ)..(b t ω : ℝ),
      hpFixedContourRootDrift s (X ω q.toNNReal).val (roots ω q.toNNReal i)) ω

/-- The real diagonal bracket of the isolated zeros. -/
def hpFixedContourRootCompensator {Ω : Type*}
    (roots : Ω → Time → ZeroIndex → ℝ) (i j : ZeroIndex) (a : Ω → Time)
    (b : Time → Ω → Time) (E : Set Ω) (t : Time) (ω : Ω) : ℝ :=
  E.indicator (fun ω =>
    if i = j then ∫ q in (a ω : ℝ)..(b t ω : ℝ), 2 * (roots ω q.toNNReal i)^2 else 0) ω

/-- At a fixed time the disk isolates the chosen zero and excludes all other
signed labels from its closure. -/
def hpFixedContourIsolates (roots : ZeroIndex → ℝ) (i : ZeroIndex) (c : ℂ) (r : ℝ) : Prop :=
  (roots i : ℂ) ∈ ball c r ∧ ∀ k ≠ i, (roots k : ℂ) ∉ closedBall c r

set_option maxHeartbeats 600000 in
private theorem hpFixedContour_extract_root (s : ℂ) (p : Path (LP (1/2)))
    (roots : Time → ZeroIndex → ℝ) (i : ZeroIndex)
    {a b : Time} (hab : a ≤ b) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hLabel : ∀ q ∈ Icc a b, labelsSignedZeros (p q).val (roots q))
    (hIso : ∀ q ∈ Icc a b, hpFixedContourIsolates (roots q) i c r) :
    hpContourNormalization * (∮ z in C(c,r),
      z * (logDeriv (p b).val.val z - logDeriv (p a).val.val z -
        ∫ q in (a : ℝ)..(b : ℝ), deriv (hpLogarithmicDrift s (p q.toNNReal).val) z)) =
      ((roots b i - roots a i -
        ∫ q in (a : ℝ)..(b : ℝ),
          hpFixedContourRootDrift s (p q.toNNReal).val (roots q.toNNReal i) : ℝ) : ℂ) := by
  let D (q : ℝ) (z : ℂ) := deriv (hpLogarithmicDrift s (p q.toNNReal).val) z
  let K := Icc (a : ℝ) (b : ℝ)
  let S := sphere c r
  have hAB : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hF (q : Time) (hq : q ∈ Icc a b) (z : ℂ) (hz : z ∈ S) : (p q).val.val z ≠ 0 :=
    hpFixedContour_nonzeroSphere (hLabel q hq) i (hIso q hq).1 (hIso q hq).2 z hz
  let J (q : ℝ × ℂ) : Entire × ℂ := ((p q.1.toNNReal).val, q.2)
  have hJ : Continuous J :=
    (continuous_subtype_val.comp (p.continuous.comp
      (continuous_real_toNNReal.comp continuous_fst))).prodMk continuous_snd
  have hD : ContinuousOn (Function.uncurry D) (K ×ˢ S) := by
    change ContinuousOn ((fun q : Entire × ℂ => deriv (hpLogarithmicDrift s q.1) q.2) ∘ J) _
    apply (continuousOn_hpLogarithmicDriftDerivative s).comp hJ.continuousOn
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
  have hI : hpContourNormalization * (∮ z in C(c,r), z * ∫ q in (a : ℝ)..(b : ℝ), D q z) =
      ((∫ q in (a : ℝ)..(b : ℝ),
        hpFixedContourRootDrift s (p q.toNNReal).val (roots q.toNNReal i) : ℝ) : ℂ) := by
    have hSwap :
        (∮ z in C(c,r), z * ∫ q in (a : ℝ)..(b : ℝ), D q z) =
          ∫ q in (a : ℝ)..(b : ℝ), ∮ z in C(c,r), z * D q z := by
      rw [← fixedCircleIntegral_timeIntegral hAB hr (D := fun q z => z * D q z) hW]
      exact circleIntegral.integral_congr hr (fun z _ =>
        (intervalIntegral.integral_const_mul z (fun q => D q z)).symm)
    rw [hSwap, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hAB] at hq
    have hqt := hpFixedContour_time_mem hq
    exact hpFixedContour_normalizedRootDrift s (p q.toNNReal) (roots q.toNNReal)
      (hLabel _ hqt) i (hIso _ hqt).1 (hIso _ hqt).2
  have hA : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hB : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hSplit : (∮ z in C(c,r), z * (logDeriv (p b).val.val z - logDeriv (p a).val.val z -
      ∫ q in (a : ℝ)..(b : ℝ), D q z)) =
      (∮ z in C(c,r), z * logDeriv (p b).val.val z) -
        (∮ z in C(c,r), z * logDeriv (p a).val.val z) -
        (∮ z in C(c,r), z * ∫ q in (a : ℝ)..(b : ℝ), D q z) := by
    rw [← circleIntegral.integral_sub (hL b hB) (hL a hA)]
    have hSub := circleIntegral.integral_sub ((hL b hB).sub (hL a hA)) hDT
    simp only [Pi.sub_apply] at hSub
    exact (circleIntegral.integral_congr hr (fun z _ => by ring)).trans hSub
  change hpContourNormalization * (∮ z in C(c,r), z * (logDeriv (p b).val.val z -
    logDeriv (p a).val.val z - ∫ q in (a : ℝ)..(b : ℝ), D q z)) = _
  rw [hSplit, mul_sub, mul_sub,
    hpFixedContour_normalizedRoot _ _ (hLabel _ hB) i (hIso _ hB).1 (hIso _ hB).2,
    hpFixedContour_normalizedRoot _ _ (hLabel _ hA) i (hIso _ hA).1 (hIso _ hA).2, hI,
    Complex.ofReal_sub, Complex.ofReal_sub]

set_option maxHeartbeats 600000 in
private theorem hpFixedContour_extract_bracket
    (hContinuous : ContinuousOn (fun q : LP (1/2) × (ℂ × ℂ) =>
      hpLogarithmicNoiseBracketDensity q.1 q.2.1 q.2.2)
      {q | q.1.val.val q.2.1 ≠ 0 ∧ q.1.val.val q.2.2 ≠ 0})
    (p : Path (LP (1/2))) (roots : Time → ZeroIndex → ℝ) (i j : ZeroIndex)
    {a b : Time} (hab : a ≤ b) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hLabel : ∀ q ∈ Icc a b, labelsSignedZeros (p q).val (roots q))
    (hIso₁ : ∀ q ∈ Icc a b, hpFixedContourIsolates (roots q) i c₁ r₁)
    (hIso₂ : ∀ q ∈ Icc a b, hpFixedContourIsolates (roots q) j c₂ r₂) :
    hpContourNormalization^2 * (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂),
      z * w * (∫ q in (a : ℝ)..(b : ℝ), hpLogarithmicNoiseBracketDensity (p q.toNNReal) z w)) =
      ((if i = j then ∫ q in (a : ℝ)..(b : ℝ), 2 * (roots q.toNNReal i)^2 else 0 : ℝ) : ℂ) := by
  let D (q : ℝ) (z w : ℂ) := hpLogarithmicNoiseBracketDensity (p q.toNNReal) z w
  have hAB : (a : ℝ) ≤ b := by exact_mod_cast hab
  let J (q : ℝ × (ℂ × ℂ)) : LP (1/2) × (ℂ × ℂ) := (p q.1.toNNReal, q.2)
  have hJ : Continuous J :=
    (p.continuous.comp (continuous_real_toNNReal.comp continuous_fst)).prodMk continuous_snd
  have hD : ContinuousOn (fun q : ℝ × (ℂ × ℂ) => D q.1 q.2.1 q.2.2)
      (Icc (a : ℝ) (b : ℝ) ×ˢ (sphere c₁ r₁ ×ˢ sphere c₂ r₂)) := by
    change ContinuousOn ((fun q : LP (1/2) × (ℂ × ℂ) =>
      hpLogarithmicNoiseBracketDensity q.1 q.2.1 q.2.2) ∘ J) _
    apply hContinuous.comp hJ.continuousOn
    intro q hq
    have hqt := hpFixedContour_time_mem hq.1
    change (p q.1.toNNReal).val.val q.2.1 ≠ 0 ∧ (p q.1.toNNReal).val.val q.2.2 ≠ 0
    exact ⟨hpFixedContour_nonzeroSphere (hLabel _ hqt) i (hIso₁ _ hqt).1
      (hIso₁ _ hqt).2 _ hq.2.1,
      hpFixedContour_nonzeroSphere (hLabel _ hqt) j (hIso₂ _ hqt).1
        (hIso₂ _ hqt).2 _ hq.2.2⟩
  have hW : ContinuousOn (fun q : ℝ × (ℂ × ℂ) => q.2.1 * q.2.2 * D q.1 q.2.1 q.2.2)
      (Icc (a : ℝ) (b : ℝ) ×ˢ (sphere c₁ r₁ ×ˢ sphere c₂ r₂)) :=
    (((continuous_fst.comp continuous_snd).mul
      (continuous_snd.comp continuous_snd)).continuousOn).mul hD
  have hR : (if i = j then ∫ q in (a : ℝ)..(b : ℝ), 2 * (roots q.toNNReal i)^2 else 0 : ℝ) =
      ∫ q in (a : ℝ)..(b : ℝ), if i = j then 2 * (roots q.toNNReal i)^2 else 0 := by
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
  change hpContourNormalization^2 * (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂),
    z * w * (∫ q in (a : ℝ)..(b : ℝ), D q z w)) = _
  rw [hSwap, ← intervalIntegral.integral_const_mul, hR, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le hAB] at hq
  have hqt := hpFixedContour_time_mem hq
  change (2 * (Real.pi : ℂ) * I)⁻¹ ^ 2 * (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂),
    z * w * hpLogarithmicNoiseBracketDensity (p q.toNNReal) z w) =
    ((if i = j then 2 * (roots q.toNNReal i)^2 else 0 : ℝ) : ℂ)
  rw [hpNormalizedDoubleCircleNoiseBracket (p q.toNNReal) (roots q.toNNReal)
    (hLabel _ hqt) i j (hIso₁ _ hqt).1 (hIso₂ _ hqt).1 (hIso₁ _ hqt).2 (hIso₂ _ hqt).2]
  by_cases hij : i = j <;> simp [hij]

section Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration Time mΩ}

set_option maxHeartbeats 1600000 in
/-- Bounded stopped pointwise tests for the differentiated logarithm and
its compensated product give the real root residuals and their bracket.
Both isolating disks use the same time window and event. The exact
formulas agree at all times on a single full-measure event. -/
theorem hpFixedContour_zeroStoppedTests
    (s : ℂ) (X : Ω → Path (LP (1/2))) (roots : Ω → Time → ZeroIndex → ℝ)
    (i j : ZeroIndex) (a : Ω → Time) (b : Time → Ω → Time) (E : Set Ω)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (H G : Time → Ω → ℂ → ℂ) (B : Time → Ω → ℂ → ℂ → ℂ)
    (hH : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hG : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => G t q.1 q.2))
    (hB : ∀ t, @Measurable (Ω × (ℂ × ℂ)) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => B t q.1 q.2.1 q.2.2))
    (hBoundH : ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ sphere c₁ |r₁| → ‖H t ω z‖ ≤ C)
    (hBoundG : ∀ t, ∃ C : ℝ, ∀ ω w, w ∈ sphere c₂ |r₂| → ‖G t ω w‖ ≤ C)
    (hBoundB : ∀ t, ∃ C : ℝ, ∀ ω z w, z ∈ sphere c₁ |r₁| → w ∈ sphere c₂ |r₂| →
      ‖B t ω z w‖ ≤ C)
    (hMH : ∀ z ∈ sphere c₁ |r₁|, Martingale (fun t ω => H t ω z) F P)
    (hMG : ∀ w ∈ sphere c₂ |r₂|, Martingale (fun t ω => G t ω w) F P)
    (hMB : ∀ z ∈ sphere c₁ |r₁|, ∀ w ∈ sphere c₂ |r₂|,
      Martingale (fun t ω => H t ω z * G t ω w - B t ω z w) F P)
    (hVersion : ∀ᵐ ω ∂P, ∀ t,
      EqOn (H t ω) (hpFixedContourLogResidual s X a b E t ω) (sphere c₁ r₁) ∧
      EqOn (G t ω) (hpFixedContourLogResidual s X a b E t ω) (sphere c₂ r₂) ∧
      ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂,
        B t ω z w = hpFixedContourLogCompensator X a b E t ω z w)
    (hIsolate : ∀ᵐ ω ∂P, ∀ t, ω ∈ E → a ω ≤ b t ω ∧
      ∀ q ∈ Icc (a ω) (b t ω), labelsSignedZeros (X ω q).val (roots ω q) ∧
        hpFixedContourIsolates (roots ω q) i c₁ r₁ ∧
        hpFixedContourIsolates (roots ω q) j c₂ r₂) :
    ∃ U V W : Time → Ω → ℝ, Martingale U F P ∧ Martingale V F P ∧ Martingale W F P ∧
      ∀ᵐ ω ∂P, ∀ t,
        U t ω = hpFixedContourRootResidual s X roots i a b E t ω ∧
        V t ω = hpFixedContourRootResidual s X roots j a b E t ω ∧
        W t ω = U t ω * V t ω - hpFixedContourRootCompensator roots i j a b E t ω := by
  apply exists_real_weightedContourMartingales hpContourNormalization H G B
    hH hG hB hBoundH hBoundG hBoundB hMH hMG hMB
    (hpFixedContourRootResidual s X roots i a b E)
    (hpFixedContourRootResidual s X roots j a b E)
    (hpFixedContourRootCompensator roots i j a b E)
  filter_upwards [hVersion, hIsolate] with ω hEq hGeo t
  have hU : (∮ z in C(c₁,r₁), z * H t ω z) =
      ∮ z in C(c₁,r₁), z * hpFixedContourLogResidual s X a b E t ω z :=
    circleIntegral.integral_congr hr₁ (fun z hz => congrArg (z * ·) ((hEq t).1 hz))
  have hV : (∮ w in C(c₂,r₂), w * G t ω w) =
      ∮ w in C(c₂,r₂), w * hpFixedContourLogResidual s X a b E t ω w :=
    circleIntegral.integral_congr hr₂ (fun w hw => congrArg (w * ·) ((hEq t).2.1 hw))
  have hC : (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂), z * w * B t ω z w) =
      ∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂), z * w * hpFixedContourLogCompensator X a b E t ω z w := by
    apply circleIntegral.integral_congr hr₁
    intro z hz
    exact circleIntegral.integral_congr hr₂ (fun w hw => congrArg (z * w * ·)
      ((hEq t).2.2 z hz w hw))
  rw [hU, hV, hC]
  by_cases hE : ω ∈ E
  · obtain ⟨hab, hWin⟩ := hGeo t hE
    have hLbl := fun q hq => (hWin q hq).1
    have hIso₁ := fun q hq => (hWin q hq).2.1
    have hIso₂ := fun q hq => (hWin q hq).2.2
    simp only [hpFixedContourLogResidual, hpFixedContourLogCompensator,
      hpFixedContourRootResidual, hpFixedContourRootCompensator, Set.indicator_of_mem hE]
    exact ⟨hpFixedContour_extract_root s (X ω) (roots ω) i hab hr₁ hLbl hIso₁,
      hpFixedContour_extract_root s (X ω) (roots ω) j hab hr₂ hLbl hIso₂,
      hpFixedContour_extract_bracket continuousOn_hpLogarithmicNoiseBracketDensity
        (X ω) (roots ω) i j hab hr₁ hr₂ hLbl hIso₁ hIso₂⟩
  · simp [hpFixedContourLogResidual, hpFixedContourLogCompensator,
      hpFixedContourRootResidual, hpFixedContourRootCompensator,
      Set.indicator_of_notMem hE, circleIntegral]

end Martingales
end GLNSpde
