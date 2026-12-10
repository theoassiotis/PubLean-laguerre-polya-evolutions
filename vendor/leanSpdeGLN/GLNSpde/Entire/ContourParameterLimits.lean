import GLNSpde.Entire.ContourLocalMartingale
import ISDE.Probability.L2BoundedMartingaleLimit

/-! Bounded stopped martingale tests extend to spectral limit points.
The same lemma applies to one spectral parameter and to a pair. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology
open MatrixBougerol.CharacteristicIncrementLaw (martingale_continuousLinearMap)

namespace GLNSpde
open Draft

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration Time mΩ}

private theorem secondMoment_le_of_bound (M : Ω → ℝ) (hM : AEStronglyMeasurable M P)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ᵐ w ∂P, |M w| ≤ C) :
    Integrable (fun w => M w ^ 2) P ∧ (∫ w, M w ^ 2 ∂P) ≤ C^2 := by
  have hSq : ∀ᵐ w ∂P, M w ^ 2 ≤ C^2 := hBound.mono fun w hw =>
    sq_le_sq.mpr ((abs_of_nonneg hC).symm ▸ hw)
  have hA : AEStronglyMeasurable (fun w => M w ^ 2) P :=
    (continuous_pow 2).comp_aestronglyMeasurable hM
  have hi : Integrable (fun w => M w ^ 2) P :=
    (integrable_const (C^2)).mono' hA (hSq.mono fun w hw => by
      simpa only [Real.norm_of_nonneg (sq_nonneg (M w))] using hw)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _ : Ω, C^2 ∂P := integral_mono_ae hi (integrable_const _) hSq
    _ = _ := by simp

/-- Bounded complex martingales are closed under almost-everywhere
pointwise convergence to a strongly adapted process. -/
theorem martingale_complex_of_ae_tendsto_of_uniform_bound
    (Mn : ℕ → Time → Ω → ℂ) (M : Time → Ω → ℂ)
    (hMn : ∀ n, Martingale (Mn n) F P) (hM : StronglyAdapted F M)
    (hConv : ∀ t, ∀ᵐ w ∂P, Tendsto (fun n => Mn n t w) atTop (𝓝 (M t w)))
    (C : Time → ℝ) (hC : ∀ t, 0 ≤ C t)
    (hBound : ∀ n t, ∀ᵐ w ∂P, ‖Mn n t w‖ ≤ C t) : Martingale M F P := by
  have hReal (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖) :
      Martingale (fun t w => L (M t w)) F P := by
    let N (n : ℕ) (t : Time) (w : Ω) := L (Mn n t w)
    have hN (n : ℕ) : Martingale (N n) F P := martingale_continuousLinearMap F _ (hMn n) L
    have hAdapted : StronglyAdapted F (fun t w => L (M t w)) := fun t => L.continuous.comp_stronglyMeasurable (hM t)
    have hLConv (t : Time) : ∀ᵐ w ∂P, Tendsto (fun n => N n t w) atTop (𝓝 (L (M t w))) :=
      (hConv t).mono fun _ hw => L.continuous.continuousAt.tendsto.comp hw
    have hSecond (n : ℕ) (t : Time) : Integrable (fun w => N n t w ^ 2) P ∧
        (∫ w, N n t w ^ 2 ∂P) ≤ (C t)^2 := secondMoment_le_of_bound (N n t)
      ((hN n).integrable t).aestronglyMeasurable (hC t)
      ((hBound n t).mono fun w hw => (hL (Mn n t w)).trans hw)
    exact (ISDE.martingale_of_ae_tendsto_of_uniform_secondMoment F N (fun t w => L (M t w)) hN
      hAdapted hLConv (fun t => (C t)^2) hSecond).1
  exact martingale_complex_of_re_im (hReal Complex.reCLM Complex.abs_re_le_norm)
    (hReal Complex.imCLM Complex.abs_im_le_norm)

/-- Extend a bounded complex martingale family to a spectral parameter
in the closure of the available pointwise tests. The target process
retains its exact pointwise definition and its own past measurability. -/
theorem martingale_of_closure_parameters {E : Type*} [TopologicalSpace E] [FrechetUrysohnSpace E]
    (H : E → Time → Ω → ℂ) {S : Set E} {z : E} (hz : z ∈ closure S)
    (hM : ∀ w ∈ S, Martingale (H w) F P) (hA : StronglyAdapted F (H z))
    (hCont : ∀ t, ∀ᵐ w ∂P, ContinuousWithinAt (fun u => H u t w) S z)
    (C : Time → ℝ) (hC : ∀ t, 0 ≤ C t)
    (hBound : ∀ u ∈ S, ∀ t, ∀ᵐ w ∂P, ‖H u t w‖ ≤ C t) : Martingale (H z) F P := by
  obtain ⟨a, ha, haLim⟩ := mem_closure_iff_seq_limit.mp hz
  have hWithin : Tendsto a atTop (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨haLim, Filter.Eventually.of_forall ha⟩
  exact martingale_complex_of_ae_tendsto_of_uniform_bound (fun n => H (a n)) (H z)
    (fun n => hM (a n) (ha n)) hA
    (fun t => (hCont t).mono fun _ hw => hw.tendsto.comp hWithin) C hC
    (fun n => hBound (a n) (ha n))

/-- The nonreal spectral points are dense, including in every open
spectral neighborhood of a real point. -/
theorem dense_nonrealSpectralPoints : Dense {z : ℂ | z.im ≠ 0} := by
  intro z
  by_cases hz : z.im = 0
  · let ε (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
    let a (n : ℕ) : ℂ := z + (ε n : ℂ) * Complex.I
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hLim : Tendsto a atTop (𝓝 z) := by
      have hz₀ : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
      have h := hz₀.add (((Complex.continuous_ofReal.tendsto 0).comp hε).mul_const Complex.I)
      simpa [a, Function.comp_def] using h
    refine mem_closure_iff_seq_limit.mpr ⟨a, fun n => ?_, hLim⟩
    have hp : 0 < ε n := by dsimp [ε]; positivity
    simpa [a, hz, Complex.add_im, Complex.mul_im] using hp.ne'
  · exact subset_closure hz

/-- On an open common spectral window, bounded nonreal stopped tests
extend to the real boundary points that lie in the same window. -/
theorem martingale_of_nonreal_on_open_spectralWindow {U : Set ℂ} (hU : IsOpen U)
    (H : ℂ → Time → Ω → ℂ) {z : ℂ} (hz : z ∈ U)
    (hM : ∀ w ∈ U, w.im ≠ 0 → Martingale (H w) F P) (hA : StronglyAdapted F (H z))
    (hCont : ∀ t, ∀ᵐ w ∂P, ContinuousWithinAt (fun u => H u t w) U z)
    (C : Time → ℝ) (hC : ∀ t, 0 ≤ C t)
    (hBound : ∀ u ∈ U, ∀ t, ∀ᵐ w ∂P, ‖H u t w‖ ≤ C t) : Martingale (H z) F P := by
  let S := U ∩ {w : ℂ | w.im ≠ 0}
  exact martingale_of_closure_parameters H (S := S)
    (dense_nonrealSpectralPoints.open_subset_closure_inter hU hz) (fun w hw => hM w hw.1 hw.2) hA
    (fun t => (hCont t).mono fun _ hw => hw.mono inter_subset_left) C hC
    (fun u hu => hBound u hu.1)

/-- The same extension applies to the bilinear compensated test with
both spectral variables nonreal on its originally checked domain. -/
theorem martingale_of_nonrealPairs_on_open_spectralWindow {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (H : (ℂ × ℂ) → Time → Ω → ℂ) {z : ℂ × ℂ} (hz : z ∈ U)
    (hM : ∀ w ∈ U, w.1.im ≠ 0 → w.2.im ≠ 0 → Martingale (H w) F P) (hA : StronglyAdapted F (H z))
    (hCont : ∀ t, ∀ᵐ w ∂P, ContinuousWithinAt (fun u => H u t w) U z)
    (C : Time → ℝ) (hC : ∀ t, 0 ≤ C t)
    (hBound : ∀ u ∈ U, ∀ t, ∀ᵐ w ∂P, ‖H u t w‖ ≤ C t) : Martingale (H z) F P := by
  let S := U ∩ ({w : ℂ | w.im ≠ 0} ×ˢ {w : ℂ | w.im ≠ 0})
  exact martingale_of_closure_parameters H (S := S)
    ((dense_nonrealSpectralPoints.prod dense_nonrealSpectralPoints).open_subset_closure_inter hU hz)
    (fun w hw => hM w hw.1 hw.2.1 hw.2.2) hA
    (fun t => (hCont t).mono fun _ hw => hw.mono inter_subset_left) C hC
    (fun u hu => hBound u hu.1)

end GLNSpde
