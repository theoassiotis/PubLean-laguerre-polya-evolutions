import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scalar Fourier estimates in §2.6 of arXiv:2408.00717v2. These are
the two scaled regimes of the factor in (70) and Lemma 2.42. -/

open Filter MeasureTheory Set
open scoped Topology FourierTransform

namespace ISDE.Approximation

private theorem tendsto_of_sq {u : ℕ → ℝ} (hu : Tendsto (fun n => u n ^ 2) atTop (𝓝 0))
    (hnonneg : ∀ n, 0 ≤ u n) : Tendsto u atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hu
  rw [Real.sqrt_zero] at h
  exact h.congr fun n => Real.sqrt_sq (hnonneg n)

/-- The Fourier factor for the gamma-weighted spline in (70). -/
noncomputable def splineFourierFactor (N : ℕ) (z w : ℝ) : ℂ :=
  ((1 - ((z * w / N : ℝ) : ℂ) * Complex.I) ^ N)⁻¹

/-- The Fourier factor for the undilated spline, with the sign in (70). -/
noncomputable def splineFourierPhase (z w : ℝ) : ℂ :=
  Complex.exp ((z * w : ℝ) * Complex.I)

private theorem sq_norm_one_sub_mul_I (a : ℝ) :
    ‖(1 : ℂ) - a * Complex.I‖ ^ 2 = 1 + a ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

theorem sq_norm_splineFourierFactor (N : ℕ) (z w : ℝ) :
    ‖splineFourierFactor N z w‖ ^ 2 = ((1 + (z * w / N) ^ 2) ^ N)⁻¹ := by
  rw [splineFourierFactor, norm_inv, norm_pow, inv_pow, ← pow_mul, mul_comm N 2, pow_mul,
    sq_norm_one_sub_mul_I]

theorem norm_splineFourierFactor_le_one (N : ℕ) (z w : ℝ) :
    ‖splineFourierFactor N z w‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq_norm_splineFourierFactor, one_pow, inv_le_one₀ (by positivity)]
  exact one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))

/-- At diverging squared scale (w^2/N), the factors decay at every
nonzero Fourier variable, as in the infinite-scale case of Lemma 2.42. -/
theorem tendsto_splineFourierFactor_of_scale_atTop {N : ℕ → ℕ} {w : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (hscale : Tendsto (fun n => w n ^ 2 / (N n : ℝ)) atTop atTop)
    {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun n => splineFourierFactor (N n) z (w n)) atTop (𝓝 0) := by
  have hN₀ : ∀ᶠ n in atTop, 0 < N n := hN.eventually_gt_atTop 0
  have hbound (n : ℕ) (hn : 0 < N n) :
      ‖splineFourierFactor (N n) z (w n)‖ ^ 2 ≤
        (1 + z ^ 2 * (w n ^ 2 / (N n : ℝ)))⁻¹ := by
    rw [sq_norm_splineFourierFactor]
    apply inv_anti₀ (by positivity)
    have heq : z ^ 2 * (w n ^ 2 / (N n : ℝ)) = (N n : ℝ) * (z * w n / (N n : ℝ)) ^ 2 := by
      field_simp
    rw [heq]
    exact one_add_mul_le_pow (by linarith [sq_nonneg (z * w n / (N n : ℝ))]) (N n)
  have hlarge : Tendsto (fun n => (1 : ℝ) + z ^ 2 * (w n ^ 2 / (N n : ℝ))) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (hscale.const_mul_atTop (sq_pos_of_ne_zero hz))
  have hsmall : Tendsto (fun n => (1 + z ^ 2 * (w n ^ 2 / (N n : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlarge
  have hsq : Tendsto (fun n => ‖splineFourierFactor (N n) z (w n)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) (hN₀.mono hbound) hsmall
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_sq hsq fun _ => norm_nonneg _

@[simp]
theorem norm_splineFourierPhase (z w : ℝ) : ‖splineFourierPhase z w‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- On the second-order scale (b=w^2/N), the limiting damping in the
Taylor expansion of the gamma factor. -/
noncomputable def splineFourierDamping (z b : ℝ) : ℂ :=
  Complex.exp (((-(z ^ 2 * b / 2) : ℝ) : ℂ))

theorem norm_splineFourierDamping_le_one (z : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ‖splineFourierDamping z b‖ ≤ 1 := by
  rw [splineFourierDamping, Complex.norm_exp_ofReal, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

private theorem logTaylor_three (x : ℂ) : Complex.logTaylor 3 x = x - x ^ 2 / 2 := by
  norm_num [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply]
  ring

private theorem splineFourier_exponent (N : ℕ) (z w : ℝ)
    (x : ℂ) (hx : x = -(↑(z * w / (N : ℝ)) * Complex.I))
    (hN : 0 < N) :
    -(N : ℂ) * Complex.log (1 + x) - ((z * w : ℝ) : ℂ) * Complex.I =
      (-(z ^ 2 * (w ^ 2 / (N : ℝ)) / 2) : ℝ) -
        (N : ℂ) * (Complex.log (1 + x) - Complex.logTaylor 3 x) := by
  rw [logTaylor_three, hx]
  push_cast
  have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp <;> ring_nf <;> simp [Complex.I_sq]

/-- After removing the oscillatory phase, the scalar gamma factor tends
to its second-order damping at each Fourier variable. -/
theorem tendsto_splineFourierFactor_sub_dampedPhase {N : ℕ → ℕ} {w : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) {b : ℝ}
    (hscale : Tendsto (fun n => w n ^ 2 / (N n : ℝ)) atTop (𝓝 b)) (z : ℝ) :
    Tendsto (fun n => splineFourierFactor (N n) z (w n) -
      splineFourierPhase z (w n) * splineFourierDamping z b) atTop (𝓝 0) := by
  let x (n : ℕ) : ℂ := -(↑(z * w n / (N n : ℝ)) * Complex.I)
  have hN₀ : ∀ᶠ n in atTop, 0 < N n := hN.eventually_gt_atTop 0
  have hscale' : Tendsto (fun n => z ^ 2 * (w n ^ 2 / (N n : ℝ))) atTop (𝓝 (z ^ 2 * b)) :=
    tendsto_const_nhds.mul hscale
  have hNinv : Tendsto (fun n => ((N n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hnorm (n : ℕ) : ‖x n‖ = |z * w n / (N n : ℝ)| := by
    simp [x, Complex.norm_real, abs_div, abs_mul]
  have hnorm_sq (n : ℕ) : ‖x n‖ ^ 2 =
      z ^ 2 * (w n ^ 2 / (N n : ℝ)) * ((N n : ℝ))⁻¹ := by
    rw [hnorm, sq_abs, div_pow, mul_pow, div_eq_mul_inv, div_eq_mul_inv,
      ← inv_pow, pow_two ((N n : ℝ)⁻¹)]
    ring
  have hnorm₀ : Tendsto (fun n => ‖x n‖) atTop (𝓝 0) := by
    have hsq := hscale'.mul hNinv
    rw [mul_zero] at hsq
    simp only [← hnorm_sq] at hsq
    exact tendsto_of_sq hsq fun _ => norm_nonneg _
  have hxsmall : ∀ᶠ n in atTop, ‖x n‖ < 1 / 2 :=
    hnorm₀.eventually (gt_mem_nhds (by norm_num))
  let R (n : ℕ) : ℂ := (N n : ℂ) * (Complex.log (1 + x n) - Complex.logTaylor 3 (x n))
  have hR : Tendsto R atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hvanish := hscale'.mul hnorm₀
    rw [mul_zero] at hvanish
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hvanish
    filter_upwards [hxsmall, hN₀] with n hhalf hpos
    have hNne : (N n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hinv : (1 - ‖x n‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have hcancel : (N n : ℝ) * ‖x n‖ ^ 2 * ‖x n‖ =
        z ^ 2 * (w n ^ 2 / (N n : ℝ)) * ‖x n‖ := by
      rw [hnorm_sq]
      field_simp
    calc
      ‖R n‖ ≤ (N n : ℝ) * (‖x n‖ ^ 3 * (1 - ‖x n‖)⁻¹ / 3) := by
        rw [show ‖R n‖ = (N n : ℝ) * ‖Complex.log (1 + x n) - Complex.logTaylor 3 (x n)‖ by
          simp [R]]
        gcongr
        have hsmall : ‖x n‖ < 1 := by linarith
        norm_num at *
        exact Complex.norm_log_sub_logTaylor_le 2 hsmall |>.trans (by norm_num)
      _ ≤ (N n : ℝ) * ‖x n‖ ^ 2 * ‖x n‖ := by
        have h := mul_le_mul_of_nonneg_left hinv (pow_nonneg (norm_nonneg (x n)) 3)
        have h₀ := pow_nonneg (norm_nonneg (x n)) 3
        have h₁ : ‖x n‖ ^ 3 * (1 - ‖x n‖)⁻¹ / 3 ≤ ‖x n‖ ^ 3 := by linarith
        calc
          _ ≤ (N n : ℝ) * ‖x n‖ ^ 3 := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
          _ = _ := by ring
      _ = _ := hcancel
  let amp (n : ℕ) : ℂ := Complex.exp (-(N n : ℂ) * Complex.log (1 + x n) -
    ((z * w n : ℝ) : ℂ) * Complex.I)
  have hamp : Tendsto amp atTop (𝓝 (splineFourierDamping z b)) := by
    have hreal := (hscale'.div_const 2).neg
    have hcomplex := (Complex.continuous_ofReal.tendsto _).comp hreal
    have hadd := hcomplex.sub hR
    rw [sub_zero] at hadd
    apply (Complex.continuous_exp.tendsto _).comp hadd |>.congr'
    filter_upwards [hN₀] with n hn
    exact congrArg Complex.exp (splineFourier_exponent (N n) z (w n) (x n) rfl hn).symm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hnormAmp := (hamp.sub_const (splineFourierDamping z b)).norm
  simp only [sub_self, norm_zero] at hnormAmp
  apply hnormAmp.congr'
  filter_upwards [hxsmall] with n hn
  have hne : 1 + x n ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (by linarith))
  have heq : Complex.exp (-(N n : ℂ) * Complex.log (1 + x n)) =
      splineFourierFactor (N n) z (w n) := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hne, splineFourierFactor]
    simp only [x, sub_eq_add_neg]
  have hprod : amp n * splineFourierPhase z (w n) = splineFourierFactor (N n) z (w n) := by
    dsimp only [amp, splineFourierPhase]
    rw [← Complex.exp_add, sub_add_cancel, heq]
  rw [← hprod]
  change ‖amp n - splineFourierDamping z b‖ =
    ‖amp n * splineFourierPhase z (w n) -
      splineFourierPhase z (w n) * splineFourierDamping z b‖
  rw [mul_comm (amp n), ← mul_sub, norm_mul, norm_splineFourierPhase, one_mul]

private theorem measurable_splineFourierFactor (N : ℕ) (w : ℝ) :
    Measurable (fun z => splineFourierFactor N z w) := by
  unfold splineFourierFactor
  fun_prop

private theorem continuous_splineFourierPhase (w : ℝ) :
    Continuous (fun z => splineFourierPhase z w) := by
  unfold splineFourierPhase
  fun_prop

private theorem continuous_splineFourierDamping (b : ℝ) :
    Continuous (fun z => splineFourierDamping z b) := by
  unfold splineFourierDamping
  fun_prop

/-- The infinite-scale contribution in Lemma 2.42 vanishes by dominated
convergence. The exception at frequency zero has Lebesgue measure zero. -/
theorem tendsto_integral_splineFourierFactor_of_scale_atTop {N : ℕ → ℕ} {w : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (hscale : Tendsto (fun n => w n ^ 2 / (N n : ℝ)) atTop atTop)
    {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun n => ∫ z, splineFourierFactor (N n) z (w n) * g z) atTop (𝓝 0) := by
  have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 0 := by simp [ae_iff]
  have h :=
    tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
      (F := fun n z => splineFourierFactor (N n) z (w n) * g z) (f := fun _ => (0 : ℂ))
      (fun n => (measurable_splineFourierFactor (N n) (w n)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) hg.norm
      (fun n => Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_splineFourierFactor_le_one _ _ _))
      (hne.mono fun z hz => by
        simpa only [zero_mul] using
          (tendsto_splineFourierFactor_of_scale_atTop hN hscale hz).mul_const (g z))
  simpa only [integral_zero] using h

private theorem tendsto_integral_phase_of_abs_atTop {I : Type*} {l : Filter I} {w : I → ℝ}
    (hw : Tendsto (fun n => |w n|) l atTop) (g : ℝ → ℂ) :
    Tendsto (fun n => ∫ z, splineFourierPhase z (w n) * g z) l (𝓝 0) := by
  let v (n : I) : ℝ := -(w n) / (2 * Real.pi)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hv : Tendsto v l (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop]
    refine tendsto_comap_iff.mpr ?_
    have h := hw.const_mul_atTop (inv_pos.mpr hπ)
    refine h.congr fun n => ?_
    simp [v, div_eq_mul_inv, mul_comm]
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp hv).congr fun n => ?_
  simp only [Function.comp_apply]
  congr with z
  change (↑(𝐞 (-(z * v n))) : ℂ) * g z = _
  rw [Real.fourierChar_apply, splineFourierPhase]
  congr 3
  dsimp only [v]
  field_simp

/-- For a finite squared scale, replace the factor by its oscillatory phase
times one fixed damping function. The replacement error tends to zero in
the tested Fourier integral. -/
theorem tendsto_integral_sub_dampedPhase {N : ℕ → ℕ} {w : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) {b : ℝ}
    (hscale : Tendsto (fun n => w n ^ 2 / (N n : ℝ)) atTop (𝓝 b))
    {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun n =>
        ∫ z, (splineFourierFactor (N n) z (w n) -
          splineFourierPhase z (w n) * splineFourierDamping z b) * g z) atTop (𝓝 0) := by
  have hb : 0 ≤ b := le_of_tendsto_of_tendsto' tendsto_const_nhds hscale
    (fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have h :=
    tendsto_integral_of_dominated_convergence (fun z => 2 * ‖g z‖)
      (F := fun n z => (splineFourierFactor (N n) z (w n) -
        splineFourierPhase z (w n) * splineFourierDamping z b) * g z)
      (f := fun _ => (0 : ℂ))
      (fun n => ((measurable_splineFourierFactor (N n) (w n)).sub
        (((continuous_splineFourierPhase (w n)).mul (continuous_splineFourierDamping b)).measurable)
        ).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (hg.norm.const_mul 2)
      (fun n => Eventually.of_forall fun z => by
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_splineFourierPhase, one_mul, show (2 : ℝ) = 1 + 1 by norm_num]
        exact add_le_add (norm_splineFourierFactor_le_one _ _ _) (norm_splineFourierDamping_le_one z hb))
      (Eventually.of_forall fun z => by
        simpa only [zero_mul] using
          (tendsto_splineFourierFactor_sub_dampedPhase hN hscale z).mul_const (g z))
  simpa only [integral_zero] using h

/-- The difference of the two scalar Fourier integrals in (70), before the
common factor (1/(2\pi)). -/
noncomputable def splineFourierError (g : ℝ → ℂ) (N : ℕ) (w : ℝ) : ℂ :=
  ∫ z, (splineFourierFactor N z w - splineFourierPhase z w) * g z

private theorem tendsto_splineFourierError_of_scale_zero {N : ℕ → ℕ} {w : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (hscale : Tendsto (fun n => w n ^ 2 / (N n : ℝ)) atTop (𝓝 0))
    {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun n => splineFourierError g (N n) (w n)) atTop (𝓝 0) := by
  simpa [splineFourierError, splineFourierDamping] using
    tendsto_integral_sub_dampedPhase hN hscale hg

private theorem integrable_factor_mul {g : ℝ → ℂ} (hg : Integrable g) (N : ℕ) (w : ℝ) :
    Integrable (fun z => splineFourierFactor N z w * g z) :=
  hg.bdd_mul (measurable_splineFourierFactor N w).aestronglyMeasurable
    (Eventually.of_forall fun z => norm_splineFourierFactor_le_one N z w)

private theorem integrable_phase_mul {g : ℝ → ℂ} (hg : Integrable g) (w : ℝ) :
    Integrable (fun z => splineFourierPhase z w * g z) :=
  hg.bdd_mul (continuous_splineFourierPhase w).measurable.aestronglyMeasurable
    (Eventually.of_forall fun z => (norm_splineFourierPhase z w).le)

private theorem tendsto_splineFourierError_of_scale_atTop {N : ℕ → ℕ} {w : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hw : Tendsto (fun n => |w n|) atTop atTop)
    (hscale : Tendsto (fun n => w n ^ 2 / (N n : ℝ)) atTop atTop)
    {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun n => splineFourierError g (N n) (w n)) atTop (𝓝 0) := by
  have h := (tendsto_integral_splineFourierFactor_of_scale_atTop hN hscale hg).sub
    (tendsto_integral_phase_of_abs_atTop hw g)
  rw [sub_zero] at h
  exact h.congr fun n => by
    simp only [splineFourierError, sub_mul]
    exact (integral_sub (integrable_factor_mul hg _ _) (integrable_phase_mul hg _)).symm

private theorem tendsto_splineFourierError_of_scale_finite {N : ℕ → ℕ} {w : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hw : Tendsto (fun n => |w n|) atTop atTop)
    {b : ℝ} (hscale : Tendsto (fun n => w n ^ 2 / (N n : ℝ)) atTop (𝓝 b))
    {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun n => splineFourierError g (N n) (w n)) atTop (𝓝 0) := by
  have hb : 0 ≤ b := le_of_tendsto_of_tendsto' tendsto_const_nhds hscale
    (fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  let test (z : ℝ) : ℂ := splineFourierDamping z b * g z
  have htest : Integrable test := hg.bdd_mul
    (continuous_splineFourierDamping b).measurable.aestronglyMeasurable
    (Eventually.of_forall fun z => norm_splineFourierDamping_le_one z hb)
  have hsmall := tendsto_integral_sub_dampedPhase hN hscale hg
  have hosc := (tendsto_integral_phase_of_abs_atTop hw test).sub
    (tendsto_integral_phase_of_abs_atTop hw g)
  have h := hsmall.add hosc
  rw [sub_zero, add_zero] at h
  refine h.congr fun n => ?_
  simp only [splineFourierError, sub_mul, mul_assoc, test]
  rw [integral_sub (integrable_factor_mul hg _ _) (integrable_phase_mul htest _),
    integral_sub (integrable_factor_mul hg _ _) (integrable_phase_mul hg _)]
  abel

private theorem exists_subseq_tendsto_atTop_of_not_bddAbove {u : ℕ → ℝ}
    (h : ¬ BddAbove (range u)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (u ∘ φ) atTop atTop := by
  have hchoose (n : ℕ) : ∃ k : ℕ,
      (n : ℝ) + ∑ j ∈ Finset.range (n + 1), |u j| < u k := by
    obtain ⟨a, ⟨k, rfl⟩, hka⟩ := not_bddAbove_iff.mp h
      ((n : ℝ) + ∑ j ∈ Finset.range (n + 1), |u j|)
    exact ⟨k, hka⟩
  choose φ hφ using hchoose
  have hnonneg (n : ℕ) : 0 ≤ ∑ j ∈ Finset.range (n + 1), |u j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hindex (n : ℕ) : n ≤ φ n := by
    by_contra! hn
    have hle : u (φ n) ≤ ∑ j ∈ Finset.range (n + 1), |u j| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |u k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))
    linarith [hφ n, Nat.cast_nonneg (α := ℝ) n]
  exact ⟨φ, tendsto_atTop_mono hindex tendsto_id,
    tendsto_atTop_mono (fun n => by
      change (n : ℝ) ≤ u (φ n)
      linarith [hφ n, hnonneg n]) tendsto_natCast_atTop_atTop⟩




theorem eventually_uniform_splineFourierError {g : ℝ → ℂ} (hg : Integrable g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ w : ℝ, ‖splineFourierError g N w‖ < ε := by
  by_contra h
  have hbad (n : ℕ) : ∃ N ≥ n, ∃ w : ℝ, ε ≤ ‖splineFourierError g N w‖ := by
    have hfreq : ∃ᶠ N in atTop, ¬ ∀ w : ℝ, ‖splineFourierError g N w‖ < ε :=
      not_eventually.mp h
    obtain ⟨N, hn, hN⟩ := frequently_atTop.mp hfreq n
    push Not at hN
    exact ⟨N, hn, hN⟩
  choose N hN w hbad using hbad
  have hNtop : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have contradiction_of_subseq (φ : ℕ → ℕ)
      (hlim : Tendsto (fun n => splineFourierError g (N (φ n)) (w (φ n))) atTop (𝓝 0)) : False := by
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
    exact (not_lt_of_ge (hbad (φ n))) (by simpa only [dist_zero_right] using hn)
  by_cases hbounded : BddAbove (range (fun n => |w n|))
  · obtain ⟨M, hM⟩ := hbounded
    have hbound (n : ℕ) : |w n| ≤ M := hM (mem_range_self n)
    have hM₀ : 0 ≤ M := (abs_nonneg (w 0)).trans (hbound 0)
    have hscale : Tendsto (fun n => w n ^ 2 / (N n : ℝ)) atTop (𝓝 0) := by
      have hlarge : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hNtop
      have hsmall := (tendsto_inv_atTop_zero.comp hlarge).const_mul (M ^ 2)
      rw [mul_zero] at hsmall
      refine squeeze_zero (fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_) hsmall
      change w n ^ 2 / (N n : ℝ) ≤ M ^ 2 * ((N n : ℝ))⁻¹
      rw [div_eq_mul_inv, ← sq_abs (w n)]
      exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hM₀).mpr (hbound n))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact contradiction_of_subseq id (tendsto_splineFourierError_of_scale_zero hNtop hscale hg)
  obtain ⟨φ, hφ, hwφ⟩ := exists_subseq_tendsto_atTop_of_not_bddAbove hbounded
  let b (n : ℕ) : ℝ := (w (φ n)) ^ 2 / (N (φ n) : ℝ)
  by_cases hbdd : BddAbove (range b)
  · obtain ⟨M, hM⟩ := hbdd
    have hmem (n : ℕ) : b n ∈ Icc (0 : ℝ) M :=
      ⟨div_nonneg (sq_nonneg _) (Nat.cast_nonneg _), hM (mem_range_self n)⟩
    obtain ⟨l, _, ψ, hψ, hl⟩ := isCompact_Icc.tendsto_subseq hmem
    exact contradiction_of_subseq (φ ∘ ψ)
      (tendsto_splineFourierError_of_scale_finite
        (hNtop.comp (hφ.comp hψ.tendsto_atTop)) (hwφ.comp hψ.tendsto_atTop) hl hg)
  obtain ⟨ψ, hψ, hb⟩ := exists_subseq_tendsto_atTop_of_not_bddAbove hbdd
  exact contradiction_of_subseq (φ ∘ ψ)
    (tendsto_splineFourierError_of_scale_atTop
      (hNtop.comp (hφ.comp hψ)) (hwφ.comp hψ) hb hg)

private theorem continuous_phase_integral {g : ℝ → ℂ} (hg : Integrable g) :
    Continuous (fun w => ∫ z, splineFourierPhase z w * g z) := by
  rw [continuous_iff_continuousAt]
  intro w
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun u => (continuous_splineFourierPhase u).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · exact Eventually.of_forall fun u => Eventually.of_forall fun z => by
      simp only [norm_mul, norm_splineFourierPhase, one_mul, le_rfl]
  · apply Eventually.of_forall
    intro z
    exact ((show Continuous (fun u => splineFourierPhase z u) by
      unfold splineFourierPhase
      fun_prop).tendsto w).mul_const (g z)

private theorem tendsto_phase_integral_cocompact (g : ℝ → ℂ) :
    Tendsto (fun w => ∫ z, splineFourierPhase z w * g z) (cocompact ℝ) (𝓝 0) := by
  apply tendsto_integral_phase_of_abs_atTop (w := id) _ g
  change Tendsto (abs : ℝ → ℝ) (cocompact ℝ) atTop
  have h : Tendsto (id : ℝ → ℝ) (cocompact ℝ) (comap (abs : ℝ → ℝ) atTop) := by
    rw [comap_abs_atTop, ← cocompact_eq_atBot_atTop]
    exact tendsto_id
  exact tendsto_comap_iff.mp h

/-- A continuous test that vanishes at infinity changes uniformly little
under dilations approaching the identity. -/
private theorem eventually_uniform_sub_dilation {H : ℝ → ℂ}
    (hc : Continuous H) (hZ : Tendsto H (cocompact ℝ) (𝓝 0))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : ℝ, ‖H w - H (a n * w)‖ < ε := by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_tendsto_cocompact hZ) ε hε
  have ht : {w : ℝ | ‖H w‖ < ε / 3} ∈ cocompact ℝ := by
    have hb : H ⁻¹' Metric.ball (0 : ℂ) (ε / 3) ∈ cocompact ℝ :=
      hZ (Metric.ball_mem_nhds (0 : ℂ) (show 0 < ε / 3 by positivity))
    simpa only [Metric.ball, Set.preimage_setOf_eq, dist_zero_right] using hb
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact ht 0
  let M := max R 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall (w : ℝ) (hw : M < |w|) : ‖H w‖ < ε / 3 := by
    apply hR
    simpa only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le]
      using (le_max_left R 1).trans_lt hw
  have hRad : 0 < min (1 / 2 : ℝ) (δ / (2 * M)) := by positivity
  filter_upwards [ha.eventually (Metric.ball_mem_nhds (1 : ℝ) hRad)] with n hn
  have hn' : |a n - 1| < min (1 / 2 : ℝ) (δ / (2 * M)) := hn
  intro w
  by_cases hw : |w| ≤ 2 * M
  · rw [← dist_eq_norm]
    apply huc
    rw [Real.dist_eq, show w - a n * w = (1 - a n) * w by ring, abs_mul, abs_sub_comm]
    have h := (lt_min_iff.mp hn').2
    calc
      |a n - 1| * |w| ≤ |a n - 1| * (2 * M) := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      _ < δ := by rwa [← lt_div_iff₀ (by positivity)]
  · have hapos : 1 / 2 < a n := by linarith [(abs_lt.mp (lt_min_iff.mp hn').1).1]
    have hlarge : M < |a n * w| := by
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [mul_pos (show 0 < a n - 1 / 2 by linarith)
        (show 0 < |w| by linarith [lt_of_not_ge hw])]
    have hW := hsmall w (by linarith [lt_of_not_ge hw])
    exact (norm_sub_le _ _).trans_lt (by linarith [hsmall (a n * w) hlarge])

/-- The tested gamma factors at ranks (r_n), with dilations converging
to one, are uniformly close over the scalar knot variable. This is the
one-coordinate comparison in Proposition 2.43. -/
theorem eventually_uniform_splineFourier_dilation {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) {g : ℝ → ℂ} (hg : Integrable g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : ℝ,
      ‖∫ z, (splineFourierFactor (r n) z w - splineFourierFactor (r n) z (a n * w)) * g z‖ < ε := by
  have h3 : 0 < ε / 3 := by positivity
  have herror := (eventually_uniform_splineFourierError hg h3).filter_mono hr
  have hphase := eventually_uniform_sub_dilation (continuous_phase_integral hg)
    (tendsto_phase_integral_cocompact g) ha h3
  filter_upwards [herror, hphase] with n hn hnp
  intro w
  let F (u : ℝ) : ℂ := ∫ z, splineFourierFactor (r n) z u * g z
  let H (u : ℝ) : ℂ := ∫ z, splineFourierPhase z u * g z
  have e (u : ℝ) : splineFourierError g (r n) u = F u - H u := by
    simp only [splineFourierError, sub_mul, F, H]
    exact integral_sub (integrable_factor_mul hg _ _) (integrable_phase_mul hg _)
  simp only [sub_mul]
  rw [integral_sub (integrable_factor_mul hg _ _) (integrable_factor_mul hg _ _)]
  change ‖F w - F (a n * w)‖ < ε
  have h₁ := hn w
  have h₂ := hn (a n * w)
  rw [e] at h₁ h₂
  have hp : ‖H w - H (a n * w)‖ < ε / 3 := hnp w
  rw [show F w - F (a n * w) =
    ((F w - H w) + (H w - H (a n * w))) - (F (a n * w) - H (a n * w)) by abel]
  exact (norm_sub_le _ _).trans_lt (by
    have h := norm_add_le (F w - H w) (H w - H (a n * w))
    linarith)

end ISDE.Approximation
