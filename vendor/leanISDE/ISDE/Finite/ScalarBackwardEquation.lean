import ISDE.Finite.ScalarAffineDynkin
import ISDE.Finite.ScalarAffineTestOrbit
import ISDE.Finite.ScalarBackwardUniqueness

/-! The backward-equation proof of (103) against smooth terminal data.
The derivatives refer to the actual real affine scalar transition law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (n := ∞) (show ContDiff ℝ (∞ + 1) f from hf)

private theorem contDiff_scalarAffineGenerator {f : ℝ → ℝ} (b : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scalarAffineGenerator b f) := by
  unfold scalarAffineGenerator
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (((contDiff_id.pow 2).div_const 2).mul (contDiff_deriv_infty (contDiff_deriv_infty hf))).add
    (((contDiff_const.mul contDiff_id).add contDiff_const).mul (contDiff_deriv_infty hf))

private theorem hasCompactSupport_scalarAffineGenerator {f : ℝ → ℝ} (b : ℝ)
    (hf : HasCompactSupport (deriv f)) : HasCompactSupport (scalarAffineGenerator b f) := by
  unfold scalarAffineGenerator
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hf.deriv.mul_left (f := fun x : ℝ => x^2/2)).add
    (hf.mul_left (f := fun x : ℝ => b*x+1/2))

private theorem compactSmooth_bounded {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∀ n, ∃ C, ∀ x, ‖iteratedDeriv n f x‖ ≤ C :=
  bounded_iteratedDeriv_of_compact_deriv hf (hf.continuous.bounded_above_of_compact_support hc) hc.deriv

private theorem scalarAffineOrbit_generator_bounds (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t : ℝ≥0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (deriv f)) :
    ∃ C₀ C₁ C₂ : ℝ≥0,
      (∀ x, ‖scalarAffineTestOrbit D b f t x‖ ≤ C₀) ∧
      (∀ x, ‖x * deriv (scalarAffineTestOrbit D b f t) x‖ ≤ C₁) ∧
      ∀ x, ‖scalarAffineGenerator b (scalarAffineTestOrbit D b f t) x‖ ≤ C₂ := by
  let g := scalarAffineTestOrbit D b f t
  have hbd := bounded_iteratedDeriv_of_compact_deriv hf h0 hc
  obtain ⟨C₀, hC₀⟩ := h0
  obtain ⟨C₁, hC₁⟩ := hbd 1
  obtain ⟨B₁, hB₁⟩ := weighted_iteratedDeriv_scalarAffineTestOrbit_bounded D b t hf ⟨C₀,hC₀⟩ hc
    (n := 1) (by decide) (by decide)
  obtain ⟨B₂, hB₂⟩ := weighted_iteratedDeriv_scalarAffineTestOrbit_bounded D b t hf ⟨C₀,hC₀⟩ hc
    (n := 2) (by decide) (by decide)
  let C := B₂/2+‖b‖*B₁+C₁ * Real.exp (b*(t : ℝ))/2
  refine ⟨C₀.toNNReal, B₁.toNNReal, C.toNNReal, ?_, ?_, ?_⟩
  · intro x
    have hg₀ : ‖g x‖ ≤ C₀ := by
      have h := norm_iteratedDeriv_scalarAffineTestOrbit_le D b t hf hbd 0 x C₀ (by simpa using hC₀)
      simpa [g] using h
    exact hg₀.trans (Real.le_coe_toNNReal _)
  · intro x
    have hx : ‖x * deriv g x‖ ≤ B₁ := by simpa [g, iteratedDeriv_one] using hB₁ x
    exact hx.trans (Real.le_coe_toNNReal _)
  · intro x
    apply le_trans _ (Real.le_coe_toNNReal C)
    have hg₁ : ‖deriv g x‖ ≤ C₁ * Real.exp (b*(t : ℝ)) := by
      convert norm_iteratedDeriv_scalarAffineTestOrbit_le D b t hf hbd 1 x C₁ hC₁ using 1
      · simp [g, iteratedDeriv_one]
      · congr 2 <;> push_cast <;> ring
    have hB₁' : ‖x*deriv g x‖ ≤ B₁ := by simpa [g, iteratedDeriv_one] using hB₁ x
    have hB₂' : ‖x^2*iteratedDeriv 2 g x‖ ≤ B₂ := hB₂ x
    have hex : scalarAffineGenerator b g x =
        (x^2*iteratedDeriv 2 g x)/2 + b*(x*deriv g x) + (deriv g x)/2 := by
      unfold scalarAffineGenerator
      ring
    rw [hex]
    apply (norm_add_le _ _).trans
    apply le_trans (add_le_add_left (norm_add_le _ _) _)
    simp only [norm_div, norm_mul b, Real.norm_eq_abs (2:ℝ), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    dsimp [C]
    gcongr <;> first | exact hB₂' | exact hB₁' | exact hg₁

private theorem scalarAffineTestOrbit_zero (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (f : ℝ → ℝ) : scalarAffineTestOrbit D b f 0 = f := by
  funext x
  simp [scalarAffineTestOrbit, Kernel.id_apply]

private theorem affineOrbit_dynkin_within (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (C₀ C₁ C₂ : ℝ≥0)
    (h₀ : ∀ x, ‖f x‖ ≤ C₀) (h₁ : ∀ x, ‖x * deriv f x‖ ≤ C₁)
    (h₂ : ∀ x, ‖scalarAffineGenerator b f x‖ ≤ C₂) (x t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => scalarAffineTestOrbit D b f s.toNNReal x)
      (scalarAffineTestOrbit D b (scalarAffineGenerator b f) t.toNNReal x) (Ici 0) t := by
  let g (s : ℝ) := scalarAffineTestOrbit D b (scalarAffineGenerator b f) s.toNNReal x
  have hc : Continuous (scalarAffineGenerator b f) := continuous_scalarAffineGenerator b hf
  have hg : Continuous g := (continuous_scalarAffineTestOrbit D b hc C₂ h₂).comp
    (continuous_real_toNNReal.prodMk continuous_const)
  have h := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add (f x)
  have hd (s : ℝ) (hs : 0 ≤ s) : scalarAffineTestOrbit D b f s.toNNReal x = f x + ∫ r in 0..s, g r := by
    rw [intervalIntegral.integral_of_le hs]
    have h' := scalarAffineTransitionKernel_dynkin D b x s.toNNReal hf C₀ C₁ C₂ h₀ h₁ h₂
    simpa only [scalarAffineTestOrbit, Real.coe_toNNReal _ hs, g] using h'
  exact h.hasDerivWithinAt.congr (fun s hs => hd s hs) (hd t ht)

private theorem testOrbit_bounds_original (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (deriv f)) :
    ∃ C₀ C₁ C₂ : ℝ≥0, (∀ x, ‖f x‖ ≤ C₀) ∧
      (∀ x, ‖x*deriv f x‖ ≤ C₁) ∧ ∀ x, ‖scalarAffineGenerator b f x‖ ≤ C₂ := by
  simpa only [scalarAffineTestOrbit_zero] using scalarAffineOrbit_generator_bounds D b 0 hf h0 hc

/-- The forward time derivative of the actual transition expectation, on
smooth bounded data with compactly supported derivative. -/
theorem hasDerivAt_scalarAffineTestOrbit_forward (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (deriv f)) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => scalarAffineTestOrbit D b f s.toNNReal x)
      (scalarAffineTestOrbit D b (scalarAffineGenerator b f) t.toNNReal x) t := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂⟩ := testOrbit_bounds_original D b hf h0 hc
  exact (affineOrbit_dynkin_within D b (hf.of_le (by simp)) C₀ C₁ C₂ h₀ h₁ h₂ x t ht.le).hasDerivAt
    (Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self)

set_option maxHeartbeats 1000000 in
/-- The backward equation with generator (77). Move a short increment
through the checked time-homogeneous semigroup and apply Dynkin's
formula to the fixed-time orbit. -/
theorem hasDerivAt_scalarAffineTestOrbit_backward (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (deriv f)) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => scalarAffineTestOrbit D b f s.toNNReal x)
      (scalarAffineGenerator b (scalarAffineTestOrbit D b f t.toNNReal) x) t := by
  let g := scalarAffineTestOrbit D b f t.toNNReal
  have hg := contDiff_scalarAffineTestOrbit D b t.toNNReal hf (bounded_iteratedDeriv_of_compact_deriv hf h0 hc)
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂⟩ := scalarAffineOrbit_generator_bounds D b t.toNNReal hf h0 hc
  have hD := affineOrbit_dynkin_within D b (hg.of_le (by simp)) C₀ C₁ C₂ h₀ h₁ h₂ x 0 le_rfl
  rw [Real.toNNReal_zero, scalarAffineTestOrbit_zero] at hD
  have hs : HasDerivAt (fun r : ℝ => r+t) 1 0 := (hasDerivAt_id' (0:ℝ)).add_const t
  have hF₀ : HasDerivAt (fun s => scalarAffineTestOrbit D b f s.toNNReal x)
      (scalarAffineTestOrbit D b (scalarAffineGenerator b f) t.toNNReal x) ((fun r : ℝ => r+t) 0) := by
    simpa only [zero_add] using hasDerivAt_scalarAffineTestOrbit_forward D b hf h0 hc x ht
  have hF := hF₀.comp 0 hs
  have hF' : HasDerivWithinAt (fun r : ℝ => scalarAffineTestOrbit D b f (r+t).toNNReal x)
      (scalarAffineTestOrbit D b (scalarAffineGenerator b f) t.toNNReal x) (Ici 0) 0 := by
    simpa only [zero_add, id_eq, Function.comp_def, mul_one] using hF.hasDerivWithinAt (s := Ici 0)
  have hEq (r : ℝ) (hr : r ∈ Ici 0) :
      scalarAffineTestOrbit D b g r.toNNReal x = scalarAffineTestOrbit D b f (r+t).toNNReal x := by
    rw [Real.toNNReal_add hr ht.le]
    obtain ⟨C,hC⟩ := h0
    have hint : Integrable f (scalarAffineTransitionKernel D b (r.toNNReal+t.toNNReal) x) :=
      (integrable_const C).mono' hf.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    exact (integral_scalarAffineTransitionKernel_add D b x r.toNNReal t.toNNReal hint).symm
  have hF'' := hF'.congr hEq (hEq 0 (by simp))
  have he := (hF''.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hD.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact (hasDerivAt_scalarAffineTestOrbit_forward D b hf h0 hc x ht).congr_deriv he

set_option maxHeartbeats 1200000 in
private theorem deriv_scalarAffineTestOrbit_dynkin (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (deriv f)) (x t : ℝ) (ht : 0 ≤ t) :
    deriv (scalarAffineTestOrbit D b f t.toNNReal) x = deriv f x +
      ∫ r in 0..t, deriv (scalarAffineTestOrbit D b (scalarAffineGenerator b f) r.toNNReal) x := by
  let L := scalarAffineGenerator b f
  let G (r : ℝ) := scalarAffineTestOrbit D b L r.toNNReal
  have hL : ContDiff ℝ ∞ L := contDiff_scalarAffineGenerator b hf
  have hLc : HasCompactSupport L := hasCompactSupport_scalarAffineGenerator b hc
  have hLB := compactSmooth_bounded hL hLc
  obtain ⟨B,hB⟩ := hLB 1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let K := B * Real.exp (|b| * t)
  have hg (r : ℝ) : ContDiff ℝ ∞ (G r) := contDiff_scalarAffineTestOrbit D b _ hL hLB
  have hm (n : ℕ) (y : ℝ) : Continuous (fun r : ℝ => iteratedDeriv n (G r) y) :=
    (continuous_iteratedDeriv_scalarAffineTestOrbit D b hL hLB n).comp
      (continuous_real_toNNReal.prodMk continuous_const)
  have hb (r : ℝ) (hr : r ∈ Ioc 0 t) (y : ℝ) : ‖deriv (G r) y‖ ≤ K := by
    have h : ‖deriv (G r) y‖ ≤ B * Real.exp (b*r) := by
      convert norm_iteratedDeriv_scalarAffineTestOrbit_le D b r.toNNReal hL hLB 1 y B hB using 1
      · simp [G, iteratedDeriv_one]
      · rw [Real.coe_toNNReal _ hr.1.le]
        congr 2 <;> push_cast <;> ring
    apply h.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB0
    exact (mul_le_mul_of_nonneg_right (le_abs_self b) hr.1.le).trans
      (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _))
  have hm0 (y : ℝ) : Continuous (fun r : ℝ => G r y) := by simpa using hm 0 y
  have hm1 (y : ℝ) : Continuous (fun r : ℝ => deriv (G r) y) := by
    simpa only [iteratedDeriv_one] using hm 1 y
  let μ := volume.restrict (Ioc 0 t)
  have hd : HasDerivAt (fun y => ∫ r, G r y ∂μ) (∫ r, deriv (G r) x ∂μ) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun _ => K)
      (F' := fun y r => deriv (G r) y) univ_mem
      (Eventually.of_forall fun y => (hm0 y).aestronglyMeasurable)
      (((hm0 x).integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self)
      (hm1 x).aestronglyMeasurable ?_ (integrable_const K) ?_).2
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with r hr
      exact fun y _ => hb r hr y
    · exact Eventually.of_forall fun r y _ => ((hg r).differentiable (by simp) y).hasDerivAt
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂⟩ := testOrbit_bounds_original D b hf h0 hc
  have hEq : scalarAffineTestOrbit D b f t.toNNReal = (fun y => f y + ∫ r, G r y ∂μ) := by
    funext y
    have h' := scalarAffineTransitionKernel_dynkin D b y t.toNNReal (hf.of_le (by simp))
      C₀ C₁ C₂ h₀ h₁ h₂
    simpa only [scalarAffineTestOrbit, Real.coe_toNNReal _ ht, μ, G, L] using h'
  rw [hEq, intervalIntegral.integral_of_le ht]
  exact (((hf.differentiable (by simp)) x).hasDerivAt.add hd).deriv

/-- The two derivatives in the differentiated backward equation are
justified by differentiating the actual Dynkin identity in the start. -/
theorem hasDerivAt_deriv_scalarAffineTestOrbit (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (deriv f)) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => deriv (scalarAffineTestOrbit D b f s.toNNReal) x)
      (deriv (scalarAffineTestOrbit D b (scalarAffineGenerator b f) t.toNNReal) x) t := by
  let L := scalarAffineGenerator b f
  let G (r : ℝ) := deriv (scalarAffineTestOrbit D b L r.toNNReal) x
  have hG : Continuous G := by
    simpa only [iteratedDeriv_one, G, L, Function.comp_def] using
      (continuous_iteratedDeriv_scalarAffineTestOrbit D b (contDiff_scalarAffineGenerator b hf)
        (compactSmooth_bounded (contDiff_scalarAffineGenerator b hf) (hasCompactSupport_scalarAffineGenerator b hc))
        1).comp (continuous_real_toNNReal.prodMk (continuous_const (y := x)))
  refine ((intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
    hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt).const_add (deriv f x)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact deriv_scalarAffineTestOrbit_dynkin D b hf h0 hc x s hs.le

set_option maxHeartbeats 1500000 in
/-- Equation (103) against smooth terminal data. The rescaled derivative
of the upper scalar orbit is the lower scalar orbit of the derivative,
by the differentiated backward equation and its bounded uniqueness. -/
theorem scalarAffine_derivative_intertwining_on_smooth_tests (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (deriv f)) (t : ℝ≥0) (x : ℝ) :
    scalarAffineTestOrbit D (1-η/2-(N : ℝ)) (deriv f) t x =
      Real.exp ((η/2+(N : ℝ))*(t : ℝ)) *
        deriv (scalarAffineTestOrbit D (1-η/2-((N+1 : ℕ) : ℝ)) f t) x := by
  let bU : ℝ := 1-η/2-((N+1 : ℕ) : ℝ)
  let bL : ℝ := 1-η/2-(N : ℝ)
  let α : ℝ := η/2+(N : ℝ)
  let u (s : ℝ) := scalarAffineTestOrbit D bU f s.toNNReal
  let v (s y : ℝ) := scalarAffineTestOrbit D bL (deriv f) s.toNNReal y
  let w (s y : ℝ) := Real.exp (α*s)*deriv (u s) y
  have hfb := bounded_iteratedDeriv_of_compact_deriv hf h0 hc
  have hdf := contDiff_deriv_infty hf
  have hdb := compactSmooth_bounded hdf hc
  obtain ⟨C,hC⟩ := hdb 0
  have hC' : ∀ y, ‖deriv f y‖ ≤ C := by simpa using hC
  have hC1 : ∀ y, ‖iteratedDeriv 1 f y‖ ≤ C := by simpa only [iteratedDeriv_one] using hC'
  have hu (r : ℝ) : ContDiff ℝ ∞ (u r) := contDiff_scalarAffineTestOrbit D bU _ hf hfb
  have hvc : Continuous (Function.uncurry v) :=
    (continuous_scalarAffineTestOrbit D bL hdf.continuous C hC').comp
      ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)
  have hwc : Continuous (Function.uncurry w) := by
    have hu' : Continuous (fun p : ℝ × ℝ => deriv (u p.1) p.2) := by
      simpa only [iteratedDeriv_one, u, Function.comp_def] using
        (continuous_iteratedDeriv_scalarAffineTestOrbit D bU hf hfb 1).comp
          ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul hu'
  have hvs (s : ℝ) : ContDiff ℝ 2 (v s) :=
    (contDiff_scalarAffineTestOrbit D bL _ hdf hdb).of_le (by simp)
  have hws (s : ℝ) : ContDiff ℝ 2 (w s) :=
    (contDiff_const.mul (contDiff_deriv_infty (hu s))).of_le (by simp)
  have hvt (s : ℝ) (hs : 0 < s) (y : ℝ) :
      HasDerivAt (fun r => v r y) (scalarGenerator η N (v s) y) s := by
    simpa only [bL, scalarAffineGenerator_paper] using
      hasDerivAt_scalarAffineTestOrbit_backward D bL hdf ⟨C,hC'⟩ hc.deriv y hs
  have hwt (s : ℝ) (hs : 0 < s) (y : ℝ) :
      HasDerivAt (fun r => w r y) (scalarGenerator η N (w s) y) s := by
    have hfwd : (fun z => deriv (fun r => u r z) s) =
        scalarAffineTestOrbit D bU (scalarAffineGenerator bU f) s.toNNReal := by
      funext z
      exact (hasDerivAt_scalarAffineTestOrbit_forward D bU hf h0 hc z hs).deriv
    have hback : (fun z => deriv (fun r => u r z) s) = scalarGenerator η (N+1) (u s) := by
      funext z
      simpa only [bU, scalarAffineGenerator_paper] using
        (hasDerivAt_scalarAffineTestOrbit_backward D bU hf h0 hc z hs).deriv
    have hmixed := hasDerivAt_deriv_scalarAffineTestOrbit D bU hf h0 hc y hs
    rw [← hfwd] at hmixed
    exact hasDerivAt_lowerBackwardCandidate η N s y ((hu s).contDiffAt.of_le (by simp))
      hmixed (hback.eventuallyEq)
  have hbound : ∀ s, 0 ≤ s → ∀ y, |v s y-w s y| ≤ 2*C := by
    intro s hs y
    have hv : ‖v s y‖ ≤ C := by
      simpa [v] using norm_iteratedDeriv_scalarAffineTestOrbit_le D bL s.toNNReal hdf hdb 0 y C hC
    have hu' : ‖deriv (u s) y‖ ≤ C*Real.exp (bU*s) := by
      convert norm_iteratedDeriv_scalarAffineTestOrbit_le D bU s.toNNReal hf hfb 1 y C hC1 using 1
      · simp [u, iteratedDeriv_one]
      · rw [Real.coe_toNNReal _ hs]
        congr 2 <;> push_cast <;> ring
    have hw : ‖w s y‖ ≤ C := by
      have hcancel : Real.exp (α*s)*(C*Real.exp (bU*s)) = C := by
        rw [mul_left_comm, ← Real.exp_add,
          show α*s+bU*s = 0 by dsimp [α,bU]; push_cast; ring, Real.exp_zero, mul_one]
      exact calc
        ‖w s y‖ = Real.exp (α*s)*‖deriv (u s) y‖ := by
          dsimp only [w]
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ Real.exp (α*s)*(C*Real.exp (bU*s)) :=
          mul_le_mul_of_nonneg_left hu' (Real.exp_pos _).le
        _ = C := hcancel
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (by linarith)
  have hstart (y : ℝ) : v 0 y = w 0 y := by
    simp [v,w,u,scalarAffineTestOrbit_zero]
  simpa only [v,w,u,bL,bU,α,Real.toNNReal_coe] using
    scalarBackward_unique_bounded η N v w hvc.continuousOn hwc.continuousOn
    (fun s _ => hvs s) (fun s _ => hws s) (fun s hs => hvt s hs.1) (fun s hs => hwt s hs.1)
    ⟨2*C, fun s hs y => hbound s hs.1 y⟩ hstart (t : ℝ) ⟨t.coe_nonneg,le_rfl⟩ x

/-- The integrated smooth-test form of (104), including the zero initial
endpoint. Here the lower orbit is evaluated on the derivative of the same
terminal function used by the upper orbit. -/
theorem scalarAffine_integrated_derivative_intertwining_on_smooth_tests
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) (N : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (hc : HasCompactSupport (deriv f)) (t : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    scalarAffineTestOrbit D (1-η/2-((N+1 : ℕ) : ℝ)) f t x -
      scalarAffineTestOrbit D (1-η/2-((N+1 : ℕ) : ℝ)) f t 0 =
      Real.exp ((-η/2-(N : ℝ))*(t : ℝ)) *
        ∫ a in 0..x, scalarAffineTestOrbit D (1-η/2-(N : ℝ)) (deriv f) t a := by
  let U := scalarAffineTestOrbit D (1-η/2-((N+1 : ℕ) : ℝ)) f t
  let L := scalarAffineTestOrbit D (1-η/2-(N : ℝ)) (deriv f) t
  let c := Real.exp ((-η/2-(N : ℝ))*(t : ℝ))
  have hU : ContDiff ℝ ∞ U := contDiff_scalarAffineTestOrbit D _ t hf
    (bounded_iteratedDeriv_of_compact_deriv hf h0 hc)
  have hL : Continuous L :=
    (contDiff_scalarAffineTestOrbit D _ t (contDiff_deriv_infty hf)
      (compactSmooth_bounded (contDiff_deriv_infty hf) hc)).continuous
  have hcancel : c * Real.exp ((η/2+(N : ℝ))*(t : ℝ)) = 1 := by
    dsimp [c]
    rw [← Real.exp_add,
      show (-η/2-(N : ℝ))*(t : ℝ)+(η/2+(N : ℝ))*(t : ℝ)=0 by ring, Real.exp_zero]
  have hD (y : ℝ) : HasDerivAt U (c * L y) y := by
    refine ((hU.differentiable (by simp) y).hasDerivAt).congr_deriv ?_
    change deriv U y = c*L y
    rw [show L y = Real.exp ((η/2+(N : ℝ))*(t : ℝ)) * deriv U y from
      scalarAffine_derivative_intertwining_on_smooth_tests D η N hf h0 hc t y,
      ← mul_assoc, hcancel, one_mul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hU.continuous.continuousOn
    (fun y _ => hD y) ((hL.intervalIntegrable 0 x).const_mul c)
  rw [intervalIntegral.integral_const_mul] at h
  exact h.symm

end ISDE.Finite
