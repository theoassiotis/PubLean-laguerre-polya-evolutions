import GLNSpde.Stochastic.ComplexProjectionMartingales

/-! Recombine the real scalar time primitives in a bilinear complex
compensator and commute the observed real coordinates with integration. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Interval NNReal

namespace GLNSpde
open Draft

/-- The four real interval-integrable densities give an interval-integrable
complex bilinear density. -/
theorem intervalIntegrable_complexBilinearCompensator
    (C : Bool → Bool → ℝ → ℝ) {μ : Measure ℝ} {s t : ℝ}
    (hC : ∀ i j, IntervalIntegrable (C i j) μ s t) :
    IntervalIntegrable (fun r => complexBilinearCompensator (fun i j => C i j r)) μ s t := by
  let L := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hRe := (hC false false).sub (hC true true)
  have hIm := (hC false true).add (hC true false)
  exact ⟨L.integrable_comp (hRe.1.prodMk hIm.1), L.integrable_comp (hRe.2.prodMk hIm.2)⟩

/-- The complex bilinear reconstruction commutes with every ordinary
interval integral of its four real pair densities. -/
theorem complexBilinearCompensator_intervalIntegral
    (C : Bool → Bool → ℝ → ℝ) {μ : Measure ℝ} {s t : ℝ}
    (hC : ∀ i j, IntervalIntegrable (C i j) μ s t) :
    complexBilinearCompensator (fun i j => ∫ r in s..t, C i j r ∂μ) =
      ∫ r in s..t, complexBilinearCompensator (fun i j => C i j r) ∂μ := by
  have h := intervalIntegrable_complexBilinearCompensator C hC
  apply Complex.ext
  · change (∫ r in s..t, C false false r ∂μ) - (∫ r in s..t, C true true r ∂μ) =
      Complex.reCLM (∫ r in s..t, complexBilinearCompensator (fun i j => C i j r) ∂μ)
    rw [← Complex.reCLM.intervalIntegral_comp_comm h]
    exact (intervalIntegral.integral_sub (hC false false) (hC true true)).symm
  · change (∫ r in s..t, C false true r ∂μ) + (∫ r in s..t, C true false r ∂μ) =
      Complex.imCLM (∫ r in s..t, complexBilinearCompensator (fun i j => C i j r) ∂μ)
    rw [← Complex.imCLM.intervalIntegral_comp_comm h]
    exact (intervalIntegral.integral_add (hC false true) (hC true false)).symm

/-- A real coordinate of a complex integrated drift is the integral of
the same real coordinate of its density. -/
theorem complexProjection_intervalIntegral (i : Bool) (a : ℝ → ℂ) {μ : Measure ℝ} {s t : ℝ}
    (ha : IntervalIntegrable a μ s t) :
    complexProjection i (∫ r in s..t, a r ∂μ) = ∫ r in s..t, complexProjection i (a r) ∂μ :=
  ((complexProjection i).intervalIntegral_comp_comm ha).symm

/-- Projection commutes with the stopped complex observation increment
and its integrated drift. -/
theorem complexProjection_driftCompensatedIncrement (i : Bool) (u v : ℂ) (a : Time → ℂ)
    (t : Time) (ha : IntervalIntegrable (fun r : ℝ => a r.toNNReal) volume 0 (t : ℝ)) :
    complexProjection i (u - v - timeIntegral a t) =
      complexProjection i u - complexProjection i v - timeIntegral (fun r => complexProjection i (a r)) t := by
  simp only [map_sub, timeIntegral, complexProjection_intervalIntegral i _ ha]

/-- Contracting the four real projected pair terms against a common real
matrix gives the original complex bilinear contraction. -/
theorem complexBilinearCompensator_realContraction {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (c : ι → ι → ℝ) :
    complexBilinearCompensator (fun q r =>
      ∑ i, ∑ j, complexProjection q (a i) * complexProjection r (b j) * c i j) =
      ∑ i, ∑ j, a i * b j * (c i j : ℂ) := by
  apply Complex.ext
  · simp [complexBilinearCompensator, complexProjection, Complex.re_sum, Complex.mul_re,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [complexBilinearCompensator, complexProjection, Complex.im_sum, Complex.mul_im,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

end GLNSpde
