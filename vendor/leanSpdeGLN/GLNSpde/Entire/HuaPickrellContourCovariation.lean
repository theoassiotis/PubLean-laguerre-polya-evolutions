import GLNSpde.Entire.GLLogarithmicCovariation
import GLNSpde.Entire.HuaPickrellLogDerivative

/-! The signed logarithmic bracket in (68) of arXiv:2605.06429v1.
The estimates hold on arbitrary compact spectral sets avoiding the zeros,
including circles crossing the real line. -/

noncomputable section

open Filter Set
open scoped Topology

namespace GLNSpde

open Draft

theorem hpSignedParticle_sq_summable (v : Upsilon) : Summable (fun i => (signedParticle v i)^2) := by
  have hn : Summable ((fun i => (signedParticle v i)^2) ∘ Sum.inl) := by
    simpa [Function.comp_def, signedParticle] using signedState_neg_sq_summable v
  exact Summable.sum (fun i => (signedParticle v i)^2) hn (signedState_pos_sq_summable v)

private theorem isCompact_insert_range_hpSignedParticle (v : Upsilon) :
    IsCompact (insert 0 (range (signedParticle v))) := by
  have h : Tendsto (signedParticle v) cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      (hpSignedParticle_sq_summable v).tendsto_cofinite_zero
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using h
  exact h.isCompact_insert_range_of_cofinite

/-- At a nonzero point of the signed entire function every canonical
particle factor is nonzero. -/
theorem hpSignedParticle_factor_ne_zero (f : LP (1/2)) {z : ℂ} (hz : f.val.val z ≠ 0)
    (i : ZeroIndex) :
    1 - z * (signedParticle (signedCanonicalHomeomorph.symm f) i : ℂ) ≠ 0 := by
  let v := signedCanonicalHomeomorph.symm f
  have he : OV.E (signedOVParameters v) z = f.val.val z := by
    rw [E_signedOVParameters, ← signedCanonicalHomeomorph_apply v z]
    exact congrArg (fun g : LP (1/2) => g.val.val z) (signedCanonicalHomeomorph.apply_symm_apply f)
  intro h
  apply hz
  rw [← he, OV.E_eq_zero_iff]
  have hm := (sub_eq_zero.mp h).symm
  cases i with
  | inl j =>
    right
    refine ⟨j, ?_⟩
    change z * ((-(signedOVParameters v).neg j : ℝ) : ℂ) = 1 at hm
    rw [Complex.ofReal_neg, mul_neg] at hm
    exact neg_eq_iff_eq_neg.mp hm
  | inr j => exact Or.inl ⟨j, hm⟩

theorem hasDerivAt_glLogNormalizedParticle_of_factor_ne_zero (a : ℝ) {z : ℂ}
    (hz : 1 - z * (a : ℂ) ≠ 0) :
    HasDerivAt (glLogNormalizedParticle a) (glLogParticleNoise a z) z := by
  have hn := (hasDerivAt_id z).neg.mul_const (a : ℂ)
  have hd := ((hasDerivAt_id z).mul_const (a : ℂ)).const_sub (1 : ℂ)
  convert hn.fun_div hd hz using 1
  · rfl
  · simp only [glLogParticleNoise, Pi.neg_apply, id_eq, one_mul]
    field_simp [hz]
    ring

/-- Both signed amplitudes have a uniform multiple of the particle
magnitude as a bound on any compact set missing all their poles. -/
theorem exists_hpLogParticle_bounds_on_compact (v : Upsilon) {K : Set ℂ} (hK : IsCompact K)
    (hN : ∀ z ∈ K, ∀ i, 1 - z * (signedParticle v i : ℂ) ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ K, ∀ i,
      ‖glLogNormalizedParticle (signedParticle v i) z‖ ≤ C * |signedParticle v i| ∧
      ‖glLogParticleNoise (signedParticle v i) z‖ ≤ C * |signedParticle v i| := by
  let A := insert 0 (range (signedParticle v))
  let G (q : ℂ × ℝ) := 1 - q.1 * (q.2 : ℂ)
  have hA : IsCompact A := isCompact_insert_range_hpSignedParticle v
  have hG : Continuous G := continuous_const.sub (continuous_fst.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hG₀ : ∀ q ∈ K ×ˢ A, G q ≠ 0 := by
    rintro ⟨z,a⟩ ⟨hz,ha⟩
    change z ∈ K at hz
    change a = 0 ∨ a ∈ range (signedParticle v) at ha
    change 1 - z * (a : ℂ) ≠ 0
    rcases ha with h | ⟨i, hi⟩
    · simp [h]
    · rw [← hi]
      exact hN z hz i
  obtain ⟨B, hB⟩ := (hK.prod hA).exists_bound_of_continuousOn (hG.continuousOn.inv₀ hG₀)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn
  let B' := max 0 B
  let D' := max 0 D
  have hB' : 0 ≤ B' := le_max_left _ _
  have hD' : 0 ≤ D' := le_max_left _ _
  refine ⟨D' * B' + B'^2, add_nonneg (mul_nonneg hD' hB') (sq_nonneg _), ?_⟩
  intro z hz i
  let a := signedParticle v i
  have hInv : ‖(1 - z * (a : ℂ))⁻¹‖ ≤ B' :=
    (hB (z,a) ⟨hz, mem_insert_of_mem _ (mem_range_self i)⟩).trans (le_max_right _ _)
  have hZ : ‖z‖ ≤ D' := (hD z hz).trans (le_max_right _ _)
  constructor
  · rw [glLogNormalizedParticle, div_eq_mul_inv, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ D' * |a| * B' :=
        mul_le_mul (mul_le_mul_of_nonneg_right hZ (abs_nonneg _)) hInv (norm_nonneg _) (mul_nonneg hD' (abs_nonneg _))
      _ = D' * B' * |a| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)
  · rw [glLogParticleNoise, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv, ← inv_pow, ← norm_inv]
    calc
      _ ≤ |a| * B'^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hInv 2) (abs_nonneg _)
      _ = B'^2 * |a| := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hD' hB')) (abs_nonneg _)

private theorem exists_hpLogParticle_bounds_on_ball (v : Upsilon) {z : ℂ}
    (hz : ∀ i, 1 - z * (signedParticle v i : ℂ) ≠ 0) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ w ∈ Metric.ball z r, ∀ i,
      1 - w * (signedParticle v i : ℂ) ≠ 0 ∧
        ‖glLogNormalizedParticle (signedParticle v i) w‖ ≤ C * |signedParticle v i| ∧
        ‖glLogParticleNoise (signedParticle v i) w‖ ≤ C * |signedParticle v i| := by
  let A := insert 0 (range (signedParticle v))
  let H : Set (ℂ × ℝ) := {q | (1 - q.1 * (q.2 : ℂ)) ≠ 0}
  have hH : IsOpen H := isOpen_ne_fun
    (continuous_const.sub (continuous_fst.mul (Complex.continuous_ofReal.comp continuous_snd))) continuous_const
  have hSub : {z} ×ˢ A ⊆ H := by
    rintro ⟨w,a⟩ ⟨hw,ha⟩
    have he : w = z := hw
    subst w
    change a = 0 ∨ a ∈ range (signedParticle v) at ha
    change 1 - z * (a : ℂ) ≠ 0
    rcases ha with h | ⟨i, hi⟩
    · simp [h]
    · rw [← hi]
      exact hz i
  obtain ⟨V, W, hV, _, hzV, hAW, hVW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_insert_range_hpSignedParticle v) hH hSub
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z (hzV (mem_singleton z))
  let R := r / 2
  have hRV : Metric.closedBall z R ⊆ V := fun w hw => hrV
    (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hr)))
  have hN : ∀ w ∈ Metric.closedBall z R, ∀ i, 1 - w * (signedParticle v i : ℂ) ≠ 0 :=
    fun w hw i => hVW (show (w,signedParticle v i) ∈ V ×ˢ W from
      ⟨hRV hw, hAW (mem_insert_of_mem _ (mem_range_self i))⟩)
  obtain ⟨C, hC, hBounds⟩ := exists_hpLogParticle_bounds_on_compact v (isCompact_closedBall z R) hN
  exact ⟨R, half_pos hr, C, hC, fun w hw i =>
    ⟨hN w (Metric.ball_subset_closedBall hw) i, hBounds w (Metric.ball_subset_closedBall hw) i⟩⟩

private theorem hpLogParticleProducts_summable (v : Upsilon) (c d : ZeroIndex → ℂ)
    {B C : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, ‖c i‖ ≤ B * |signedParticle v i|) (hd : ∀ i, ‖d i‖ ≤ C * |signedParticle v i|) :
    Summable (fun i => c i * d i) := by
  apply ((hpSignedParticle_sq_summable v).mul_left (B * C)).of_norm_bounded
  intro i
  rw [norm_mul, ← sq_abs (signedParticle v i)]
  exact (mul_le_mul (hc i) (hd i) (norm_nonneg _) (mul_nonneg hB (abs_nonneg _))).trans_eq (by ring)

private theorem hasDerivAt_hpLogParticle_tsum (v : Upsilon) (c : ZeroIndex → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i, ‖c i‖ ≤ B * |signedParticle v i|)
    {z : ℂ} (hz : ∀ i, 1 - z * (signedParticle v i : ℂ) ≠ 0) :
    HasDerivAt (fun w => ∑' i, c i * glLogNormalizedParticle (signedParticle v i) w)
      (∑' i, c i * glLogParticleNoise (signedParticle v i) z) z := by
  obtain ⟨r, hr, C, _, hBall⟩ := exists_hpLogParticle_bounds_on_ball v hz
  have hzB : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hS := (hpSignedParticle_sq_summable v).mul_left (B * C)
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun i w => c i * glLogNormalizedParticle (signedParticle v i) w)
    (g' := fun i w => c i * glLogParticleNoise (signedParticle v i) w)
    hS Metric.isOpen_ball (convex_ball z r).isPreconnected
    (fun i w hw => (hasDerivAt_glLogNormalizedParticle_of_factor_ne_zero _ (hBall w hw i).1).const_mul (c i))
    ?_ hzB (hpLogParticleProducts_summable v c _ hB hc (fun i => (hBall z hzB i).2.1)) hzB
  intro i w hw
  rw [norm_mul, ← sq_abs (signedParticle v i)]
  exact (mul_le_mul (hc i) (hBall w hw i).2.2 (norm_nonneg _) (mul_nonneg hB (abs_nonneg _))).trans_eq (by ring)

private theorem exists_hpLogParticle_point_bounds (f : LP (1/2)) {z : ℂ} (hz : f.val.val z ≠ 0) :
    let a := signedParticle (signedCanonicalHomeomorph.symm f)
    ∃ C ≥ (0 : ℝ), ∀ i,
      ‖glLogNormalizedParticle (a i) z‖ ≤ C * |a i| ∧ ‖glLogParticleNoise (a i) z‖ ≤ C * |a i| := by
  have h : ∀ w ∈ ({z} : Set ℂ), ∀ i,
      1 - w * (signedParticle (signedCanonicalHomeomorph.symm f) i : ℂ) ≠ 0 := by
    intro w hw i
    have he : w = z := hw
    subst w
    exact hpSignedParticle_factor_ne_zero f hz i
  obtain ⟨C, hC, hc⟩ := exists_hpLogParticle_bounds_on_compact (signedCanonicalHomeomorph.symm f)
    isCompact_singleton h
  exact ⟨C, hC, hc z (mem_singleton z)⟩

private theorem hpLogDerivative_signed (f : LP (1/2)) (z : ℂ) (hz : f.val.val z ≠ 0) :
    let v := signedCanonicalHomeomorph.symm f
    let a := signedParticle v
    entireLogDerivative f.val z = (∑' i, (a i : ℂ) * glLogNormalizedParticle (a i) z) -
      (gammaHP f.val : ℂ) - ((v.val.2.2.2 - sumSquares v.val : ℝ) : ℂ) * z := by
  let a := signedParticle (signedCanonicalHomeomorph.symm f)
  have h := huaPickrellEntire_logDerivative f z hz
  have hPart (i : ZeroIndex) :
      (a i : ℂ) - (a i : ℂ) / (1 - z * (a i : ℂ)) = (a i : ℂ) * glLogNormalizedParticle (a i) z := by
    have hd : 1 - z * (a i : ℂ) ≠ 0 := hpSignedParticle_factor_ne_zero f hz i
    unfold glLogNormalizedParticle
    calc
      _ = ((a i : ℂ) * (1 - z * (a i : ℂ)) - (a i : ℂ)) / (1 - z * (a i : ℂ)) := by
        rw [sub_div, mul_div_cancel_right₀ _ hd]
      _ = _ := by rw [← mul_div_assoc]; congr 1; ring
  change entireLogDerivative f.val z =
    (∑' i, ((a i : ℂ) - (a i : ℂ) / (1 - z * (a i : ℂ)))) - (gammaHP f.val : ℂ) - _ at h
  simpa only [hPart] using h

private theorem logarithmicCovariationKernel_signed_offDiagonal (f : LP (1/2)) {z w : ℂ}
    (hz : f.val.val z ≠ 0) (hw : f.val.val w ≠ 0) (hzw : z ≠ w) :
    let v := signedCanonicalHomeomorph.symm f
    let a := signedParticle v
    let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
    logarithmicCovariationKernel f.val z w = e * z * w +
      ∑' i, glLogNormalizedParticle (a i) z * glLogNormalizedParticle (a i) w := by
  let v := signedCanonicalHomeomorph.symm f
  let a := signedParticle v
  let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
  let L (u : ℂ) (i : ZeroIndex) := (a i : ℂ) * glLogNormalizedParticle (a i) u
  have hL (u : ℂ) (hu : f.val.val u ≠ 0) : Summable (L u) := by
    obtain ⟨C, _, hC⟩ := exists_hpLogParticle_point_bounds f hu
    exact hpLogParticleProducts_summable v (fun i => (a i : ℂ)) _ zero_le_one
      (fun i => by simp [Complex.norm_real, Real.norm_eq_abs, a]) (fun i => (hC i).1)
  have hψ : entireLogDerivative f.val z - entireLogDerivative f.val w =
      ((∑' i, L z i) - (∑' i, L w i)) - e * (z - w) := by
    rw [hpLogDerivative_signed f z hz, hpLogDerivative_signed f w hw]
    dsimp [L, e, a, v]
    ring
  change logarithmicCovariationKernel f.val z w = _
  rw [logarithmicCovariationKernel_offDiagonal f.val hz hw hzw, hψ,
    ← (hL z hz).tsum_sub (hL w hw)]
  have hA (i : ZeroIndex) : -z * w * (L z i - L w i) / (z - w) =
      glLogNormalizedParticle (a i) z * glLogNormalizedParticle (a i) w := by
    let b : ℂ := a i
    have hZ : 1 - z * b ≠ 0 := hpSignedParticle_factor_ne_zero f hz i
    have hW : 1 - w * b ≠ 0 := hpSignedParticle_factor_ne_zero f hw i
    change -z * w * (b * (-z * b / (1 - z * b)) - b * (-w * b / (1 - w * b))) / (z - w) =
      (-z * b / (1 - z * b)) * (-w * b / (1 - w * b))
    field_simp [hZ, hW, sub_ne_zero.mpr hzw]
    ring
  calc
    _ = e * z * w + (-z * w * (∑' i, (L z i - L w i))) / (z - w) := by
      field_simp [sub_ne_zero.mpr hzw]
      ring
    _ = _ := by
      rw [← tsum_mul_left, ← tsum_div_const]
      exact congrArg (fun b : ℂ => e * z * w + b) (tsum_congr hA)

private theorem eventually_hpNonzero (f : LP (1/2)) {z : ℂ} (hz : f.val.val z ≠ 0) :
    ∀ᶠ w in 𝓝 z, f.val.val w ≠ 0 :=
  (isOpen_ne_fun f.val.val.continuous continuous_const).mem_nhds hz

/-- The normalized signed kernel, with its actual diagonal extension.
The excess square mass contributes a separate bilinear term. -/
theorem logarithmicCovariationKernel_signed (f : LP (1/2)) {z w : ℂ}
    (hz : f.val.val z ≠ 0) (hw : f.val.val w ≠ 0) :
    let v := signedCanonicalHomeomorph.symm f
    let a := signedParticle v
    let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
    logarithmicCovariationKernel f.val z w = e * z * w +
      ∑' i, glLogNormalizedParticle (a i) z * glLogNormalizedParticle (a i) w := by
  by_cases hzw : z = w
  · subst w
    let v := signedCanonicalHomeomorph.symm f
    let a := signedParticle v
    let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
    let K (u : ℂ) := logarithmicCovariationKernel f.val z u
    let S (u : ℂ) := e * z * u + ∑' i, glLogNormalizedParticle (a i) z * glLogNormalizedParticle (a i) u
    have hK : ContinuousAt K z := by
      have hOpen : IsOpen {q : ℂ × ℂ | f.val.val q.1 ≠ 0 ∧ f.val.val q.2 ≠ 0} :=
        (isOpen_ne_fun (f.val.val.continuous.comp continuous_fst) continuous_const).inter
          (isOpen_ne_fun (f.val.val.continuous.comp continuous_snd) continuous_const)
      have h := (continuousOn_logarithmicCovariationKernel f.val).continuousAt
        (hOpen.mem_nhds (show (z, z) ∈ {q : ℂ × ℂ | f.val.val q.1 ≠ 0 ∧ f.val.val q.2 ≠ 0} from ⟨hz, hz⟩))
      exact h.comp (continuous_const.prodMk continuous_id).continuousAt
    obtain ⟨C, hC, hBounds⟩ := exists_hpLogParticle_point_bounds f hz
    have hS : ContinuousAt S z := (continuous_id.const_mul (e * z)).continuousAt.add
      (hasDerivAt_hpLogParticle_tsum v (fun i => glLogNormalizedParticle (a i) z)
        hC (fun i => (hBounds i).1) (hpSignedParticle_factor_ne_zero f hz)).continuousAt
    have he : K =ᶠ[𝓝[≠] z] S := by
      filter_upwards [self_mem_nhdsWithin, (eventually_hpNonzero f hz).filter_mono nhdsWithin_le_nhds] with u hne hu
      exact logarithmicCovariationKernel_signed_offDiagonal f hz hu (Ne.symm hne)
    exact tendsto_nhds_unique_of_eventuallyEq hK.continuousWithinAt hS.continuousWithinAt he
  · exact logarithmicCovariationKernel_signed_offDiagonal f hz hw hzw

/-- The scale-two kernel in (68), including both coincident and distinct
spectral arguments off the zero set. -/
theorem hpNormalizedLogCovariation_signed (f : LP (1/2)) {z w : ℂ}
    (hz : f.val.val z ≠ 0) (hw : f.val.val w ≠ 0) :
    let v := signedCanonicalHomeomorph.symm f
    let a := signedParticle v
    let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
    2 * logarithmicCovariationKernel f.val z w = 2 * e * z * w +
      2 * ∑' i, glLogNormalizedParticle (a i) z * glLogNormalizedParticle (a i) w := by
  dsimp only
  rw [logarithmicCovariationKernel_signed f hz hw]
  ring

private theorem hasDerivAt_logarithmicCovariationKernel_signed_right (f : LP (1/2)) {z w : ℂ}
    (hz : f.val.val z ≠ 0) (hw : f.val.val w ≠ 0) :
    let v := signedCanonicalHomeomorph.symm f
    let a := signedParticle v
    let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
    HasDerivAt (logarithmicCovariationKernel f.val z)
      (e * z + ∑' i, glLogNormalizedParticle (a i) z * glLogParticleNoise (a i) w) w := by
  let v := signedCanonicalHomeomorph.symm f
  let a := signedParticle v
  let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
  obtain ⟨C, hC, hBounds⟩ := exists_hpLogParticle_point_bounds f hz
  have hA := hasDerivAt_hpLogParticle_tsum v (fun i => glLogNormalizedParticle (a i) z)
    hC (fun i => (hBounds i).1) (hpSignedParticle_factor_ne_zero f hw)
  have hLin : HasDerivAt (fun b : ℂ => e * z * b) (e * z) w := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id w).const_mul (e * z)
  have he : logarithmicCovariationKernel f.val z =ᶠ[𝓝 w]
      fun b => e * z * b + ∑' i, glLogNormalizedParticle (a i) z * glLogNormalizedParticle (a i) b := by
    filter_upwards [eventually_hpNonzero f hw] with b hb
    exact logarithmicCovariationKernel_signed f hz hb
  exact (hLin.fun_add hA).congr_of_eventuallyEq he

/-- The mixed derivative of the exact scale-two signed kernel in (68).
The signed square-mass excess gives the constant term in the bracket. -/
theorem mixed_deriv_hpNormalizedLogCovariation (f : LP (1/2)) {z w : ℂ}
    (hz : f.val.val z ≠ 0) (hw : f.val.val w ≠ 0) :
    let v := signedCanonicalHomeomorph.symm f
    let a := signedParticle v
    let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
    deriv (fun a => deriv (fun b => 2 * logarithmicCovariationKernel f.val a b) w) z =
      2 * e + 2 * ∑' i, glLogParticleNoise (a i) z * glLogParticleNoise (a i) w := by
  let v := signedCanonicalHomeomorph.symm f
  let a := signedParticle v
  let e : ℂ := (v.val.2.2.2 - sumSquares v.val : ℝ)
  obtain ⟨C, hC, hBounds⟩ := exists_hpLogParticle_point_bounds f hw
  have hA := hasDerivAt_hpLogParticle_tsum v (fun i => glLogParticleNoise (a i) w)
    hC (fun i => (hBounds i).2) (hpSignedParticle_factor_ne_zero f hz)
  have hLin : HasDerivAt (fun b : ℂ => e * b) e z := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id z).const_mul e
  have he : (fun u => deriv (fun b => 2 * logarithmicCovariationKernel f.val u b) w) =ᶠ[𝓝 z]
      fun u => 2 * (e * u + ∑' i, glLogParticleNoise (a i) w * glLogNormalizedParticle (a i) u) := by
    filter_upwards [eventually_hpNonzero f hz] with u hu
    rw [((hasDerivAt_logarithmicCovariationKernel_signed_right f hu hw).const_mul 2).deriv]
    congr 2
    exact tsum_congr fun _ => mul_comm _ _
  rw [he.deriv_eq, ((hLin.fun_add hA).const_mul 2).deriv, mul_add]
  congr 2
  exact tsum_congr fun _ => mul_comm _ _

end GLNSpde
