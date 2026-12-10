import ISDE.Finite.IntertwiningIntegral
import ISDE.Finite.ScalarBackwardEquation
import ISDE.Finite.ScalarDensityContinuity
import ISDE.Finite.ScalarTailTests

/-! Equations (101), (103), and (104) of arXiv:2408.00717v2 for the
actual scalar transition densities of (77). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open InterlacingDiffusions (determinantKernel)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The scalar transition density in rank `N`, on nonnegative starts.
The real argument is clipped at zero to use it in real interval integrals. -/
noncomputable def scalarRankTransitionDensity (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) (x z : ℝ) : ℝ :=
  scalarAffineTransitionDensity D (1-η/2-(N : ℝ)) t ht x.toNNReal z

private theorem continuousOn_scalarAffineDensity_positive (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ContinuousOn (fun p : ℝ≥0 × ℝ => scalarAffineTransitionDensity D b t ht p.1 p.2)
      (univ ×ˢ Ioi 0) := by
  apply continuousOn_iff_continuous_restrict.mpr
  let Q := (univ : Set ℝ≥0) ×ˢ Ioi (0:ℝ)
  let g (p : Q) : ℝ≥0 × Ioi (0:ℝ) := (p.val.1, ⟨p.val.2, p.property.2⟩)
  have hg : Continuous g := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.property.2)
  exact (continuous_scalarAffineTransitionDensity_positive D b t ht).comp hg

/-- At each positive terminal value, the rank density is continuous in the start,
including zero. -/
theorem continuous_scalarRankTransitionDensity_start (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) {z : ℝ} (hz : 0 < z) :
    Continuous fun x => scalarRankTransitionDensity D η N t ht x z :=
  (continuous_scalarAffineTransitionDensity_positive D (1-η/2-(N : ℝ)) t ht).comp
    (continuous_real_toNNReal.prodMk (continuous_const : Continuous fun _ : ℝ =>
      (⟨z, hz⟩ : Ioi (0:ℝ))))

/-- The exact integrated tail relation from the backward equation. -/
theorem scalarRankTransitionTail_sub (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    (∫ y in Ioi z, scalarRankTransitionDensity D η (N+1) t ht x y) -
      (∫ y in Ioi z, scalarRankTransitionDensity D η (N+1) t ht 0 y) =
      Real.exp ((-η/2-(N : ℝ))*(t : ℝ)) *
        ∫ a in 0..x, scalarRankTransitionDensity D η N t ht a z := by
  let bU := 1-η/2-((N+1 : ℕ) : ℝ)
  let bL := 1-η/2-(N : ℝ)
  let c := Real.exp ((-η/2-(N : ℝ))*(t : ℝ))
  have h := scalarAffineTail_difference_eq_integral_density D bU bL t ht x.toNNReal c
    (continuousOn_scalarAffineDensity_positive D bL t ht) (fun f hf hc _ => ?_) z hz
  · simpa only [scalarRankTransitionDensity, ← scalarAffineTransitionTail_eq_density,
      Real.toNNReal_zero, NNReal.coe_zero, Real.coe_toNNReal _ hx, bU, bL, c] using h
  · have hi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hc
    have hderiv := deriv_tailTestPrimitive hf.continuous hi
    have hcompact : HasCompactSupport (deriv (tailTestPrimitive f)) := hderiv.symm ▸ hc
    have hbound : ∃ C, ∀ y, ‖tailTestPrimitive f y‖ ≤ C :=
      ⟨∫ y, ‖f y‖, norm_tailTestPrimitive_le hi⟩
    have he := scalarAffine_integrated_derivative_intertwining_on_smooth_tests D η N
      (contDiff_tailTestPrimitive hf hi) hbound hcompact t hx
    change _ = c * ∫ a in (0:ℝ)..(x.toNNReal : ℝ), _
    rw [Real.coe_toNNReal _ hx]
    rw [hderiv] at he
    simp only [scalarAffineTestOrbit, bU, bL, c, Real.coe_toNNReal _ hx] at he ⊢
    rw [he]
    congr 1
    apply intervalIntegral.integral_congr
    intro a ha
    have ha' : 0 ≤ a := ((uIcc_of_le hx) ▸ ha).1
    change (∫ y, f y ∂scalarAffineTransitionKernel D bL t a) =
      ∫ y, f y ∂scalarAffineTransitionKernel D bL t (a.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ ha']

/-- The pointwise scalar density identity (103) with the actual transition
kernel of (77). The derivative is in the upper starting point. -/
theorem hasDerivAt_scalarRankTransitionTail (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    HasDerivAt (fun a => ∫ y in Ioi z, scalarRankTransitionDensity D η (N+1) t ht a y)
      (Real.exp ((-η/2-(N : ℝ))*(t : ℝ))*scalarRankTransitionDensity D η N t ht x z) x := by
  let p := fun a => scalarRankTransitionDensity D η N t ht a z
  have hp : Continuous p := continuous_scalarRankTransitionDensity_start D η N t ht hz
  refine (((intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 x)
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).const_mul
      (Real.exp ((-η/2-(N : ℝ))*(t : ℝ)))).const_add
      (∫ y in Ioi z, scalarRankTransitionDensity D η (N+1) t ht 0 y)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with a ha
  exact sub_eq_iff_eq_add'.mp (scalarRankTransitionTail_sub D η N t ht ha.le hz)

/-- Equation (104), with its sign and both upper tails, including start zero. -/
theorem neg_integral_scalarRankTransitionDensity_eq_tail_sub (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    -(∫ a in 0..x, scalarRankTransitionDensity D η N t ht a z) =
      Real.exp ((η/2+(N : ℝ))*(t : ℝ)) *
        ((∫ y in Ioi z, scalarRankTransitionDensity D η (N+1) t ht 0 y) -
          ∫ y in Ioi z, scalarRankTransitionDensity D η (N+1) t ht x y) := by
  have h := scalarRankTransitionTail_sub D η N t ht hx hz
  rw [← neg_sub, h, mul_neg, ← mul_assoc, ← Real.exp_add,
    show (η/2+(N : ℝ))*(t : ℝ)+(-η/2-(N : ℝ))*(t : ℝ)=0 by ring, Real.exp_zero, one_mul]

private theorem continuousOn_scalarRankTransitionTail (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) {z : ℝ} (hz : 0 < z) :
    ContinuousOn (fun a => ∫ y in Ioi z, scalarRankTransitionDensity D η (N+1) t ht a y) (Ici 0) := by
  have h := continuous_scalarRankTransitionDensity_start D η N t ht hz
  have hprim : Continuous (fun a : ℝ => ∫ r in 0..a, scalarRankTransitionDensity D η N t ht r z) :=
    intervalIntegral.continuous_primitive h.intervalIntegrable 0
  have hcont : Continuous (fun a : ℝ =>
      (∫ y in Ioi z, scalarRankTransitionDensity D η (N+1) t ht 0 y) +
        Real.exp ((-η/2-(N : ℝ))*(t : ℝ)) *
          ∫ r in 0..a, scalarRankTransitionDensity D η N t ht r z) :=
    continuous_const.add (continuous_const.mul hprim)
  refine hcont.continuousOn.congr ?_
  intro a ha
  exact sub_eq_iff_eq_add'.mp (scalarRankTransitionTail_sub D η N t ht ha hz)

/-- The scalar rank density is integrable over the real line. -/
theorem integrable_scalarRankTransitionDensity (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) (x : ℝ) :
    Integrable (scalarRankTransitionDensity D η N t ht x) := by
  let p := scalarRankTransitionDensity D η N t ht x
  have hp : Measurable p := (measurable_scalarAffineTransitionDensity D (1-η/2-(N : ℝ)) t ht).comp
    (measurable_const.prodMk measurable_id)
  have hk := scalarAffineTransitionKernel_eq_withDensity D (1-η/2-(N : ℝ)) t ht x.toNNReal
  change _ = volume.withDensity (fun y => ENNReal.ofReal (p y)) at hk
  have hm := withDensity_apply (μ := volume) (fun y => ENNReal.ofReal (p y)) MeasurableSet.univ
  rw [Measure.restrict_univ, ← hk, measure_univ] at hm
  have hI : Integrable (fun y => (ENNReal.ofReal (p y)).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hp.ennreal_ofReal.aemeasurable (by
      rw [← hm]
      simp)
  refine hI.congr (Eventually.of_forall fun y => ?_)
  exact ENNReal.toReal_ofReal (scalarAffineTransitionDensity_nonneg D (1-η/2-(N : ℝ)) t ht x.toNNReal y)

/-- The positive-time scalar rank density has unit mass on the positive half-line. -/
theorem integral_scalarRankTransitionDensity_Ioi_zero (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (N : ℕ) (t : ℝ≥0) (ht : 0 < t) (x : ℝ) :
    (∫ y in Ioi (0:ℝ), scalarRankTransitionDensity D η N t ht x y) = 1 := by
  change (∫ y in Ioi (0:ℝ), scalarAffineTransitionDensity D (1-η/2-(N : ℝ)) t ht x.toNNReal y) = 1
  rw [← scalarAffineTransitionTail_eq_density]
  have h := (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp
    (ae_pos_scalarAffineTransitionKernel D (1-η/2-(N : ℝ)) (x := (x.toNNReal : ℝ)) x.toNNReal.coe_nonneg ht)
  rw [h]
  simp

/-- The determinant integral identity (101) for the actual scalar rank
transition densities. The lower row is positive. This is the analytic
identity used after inserting the finite Doob densities in (100). -/
theorem weighted_integral_scalarRank_interlacing_eq (D : SourceBrownianBasis 1 Ω P)
    {N : ℕ} (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : Fin (N+1) → ℝ) (z : Fin N → ℝ)
    (hx : Antitone x) (hz : Antitone z) (hx0 : ∀ i, 0 ≤ x i) (hz0 : ∀ j, 0 < z j) :
    (∫ y : Fin (N+1) → ℝ, Real.exp (-vandermondeEigenvalue η (N+1) * (t : ℝ)) *
      (determinantKernel (scalarRankTransitionDensity D η (N+1) t ht) x y *
        (if (∀ j : Fin N, y j.succ ≤ z j ∧ z j ≤ y j.castSucc) then 1 else 0))
      ∂positiveChamberLebesgue (N+1)) =
    (∫ y : Fin N → ℝ, Real.exp (-vandermondeEigenvalue η N * (t : ℝ)) *
      ((if (∀ j : Fin N, x j.succ ≤ y j ∧ y j ≤ x j.castSucc) then 1 else 0) *
        determinantKernel (scalarRankTransitionDensity D η N t ht) y z) ∂positiveChamberLebesgue N) := by
  apply weighted_integral_interlacing_eq_of_tailDerivative η (t : ℝ) _ _ x z hx hz hx0 (fun j => (hz0 j).le)
  · exact fun i => (integrable_scalarRankTransitionDensity D η (N+1) t ht (x i)).integrableOn
  · exact fun i => integral_scalarRankTransitionDensity_Ioi_zero D η (N+1) t ht (x i)
  · exact fun i j => (continuous_scalarRankTransitionDensity_start D η N t ht (hz0 j)).intervalIntegrable _ _
  · exact fun _ j => (continuousOn_scalarRankTransitionTail D η N t ht (hz0 j)).mono Icc_subset_Ici_self
  · exact fun _ j _ ha => hasDerivAt_scalarRankTransitionTail D η N t ht ha.1 (hz0 j)

end ISDE.Finite
