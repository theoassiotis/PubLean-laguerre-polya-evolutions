import ISDE.Finite.MatrixZeroReversal
import MatrixBougerol.MultiplicativeRowEnergySource
import MatrixBougerol.RowNormDecayIntegrability
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exponential decay and convergence of the Gram integrals of the matrix
process in (86) of arXiv:2408.00717v2. -/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Matrix.Norms.L2Operator

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private def rationalTime (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

private theorem denseRange_rationalTime : DenseRange rationalTime :=
  (show Function.Surjective Real.toNNReal from fun t =>
    ⟨(t : ℝ), Real.toNNReal_coe⟩).denseRange.comp Rat.denseRange_cast continuous_real_toNNReal

/-- The countable formulation used to transport the tail bound by path law. -/
private def exponentialTailPaths (N : ℕ) : Set (ℝ≥0 → ComplexMatrix N) :=
  {p | ∃ c : {q : ℚ // 0 < q}, ∃ n : ℕ, ∀ q : ℚ,
    ‖p (max (rationalTime q) (n : ℝ≥0))‖ ≤
      Real.exp (-(c.val : ℝ) * ((max (rationalTime q) (n : ℝ≥0)) : ℝ))}

private theorem measurableSet_exponentialTailPaths : MeasurableSet (exponentialTailPaths N) := by
  unfold exponentialTailPaths
  simp only [ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
    measurableSet_le ((measurable_pi_apply (max (rationalTime q) (n : ℝ≥0))).norm) measurable_const

private theorem mem_exponentialTailPaths_of_bound {p : ℝ≥0 → ComplexMatrix N} {c : ℝ}
    (hc : 0 < c) (h : ∀ᶠ t : ℝ≥0 in atTop, ‖p t‖ ≤ Real.exp (-c * (t : ℝ))) :
    p ∈ exponentialTailPaths N := by
  obtain ⟨r, hr₀, hr⟩ := exists_rat_btwn hc
  obtain ⟨s, hs⟩ := eventually_atTop.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (s : ℝ)
  have hsn : s ≤ (n : ℝ≥0) := by exact_mod_cast hn.le
  refine ⟨⟨r, by exact_mod_cast hr₀⟩, n, fun q => ?_⟩
  let t := max (rationalTime q) (n : ℝ≥0)
  apply (hs t (hsn.trans (le_max_right _ _))).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hr.le) t.coe_nonneg

private theorem bound_of_mem_exponentialTailPaths {p : ℝ≥0 → ComplexMatrix N}
    (hp : Continuous p) (h : p ∈ exponentialTailPaths N) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop, ‖p t‖ ≤ Real.exp (-c * (t : ℝ)) := by
  obtain ⟨c, n, hn⟩ := h
  have hc : 0 < (c.val : ℝ) := by exact_mod_cast c.property
  refine ⟨c.val, hc, eventually_atTop.mpr ⟨(n : ℝ≥0), fun t ht => ?_⟩⟩
  let m (s : ℝ≥0) := max s (n : ℝ≥0)
  have hm : Continuous m := continuous_id.max continuous_const
  have hClosed : IsClosed {s : ℝ≥0 | ‖p (m s)‖ ≤ Real.exp (-(c.val : ℝ) * (m s : ℝ))} :=
    isClosed_le (hp.comp hm).norm
      (Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp hm)))
  have hT : ‖p (m t)‖ ≤ Real.exp (-(c.val : ℝ) * (m t : ℝ)) :=
    denseRange_rationalTime.induction_on t hClosed hn
  simpa [m, max_eq_left ht] using hT

/-- For `η > -1`, the process `Q` of (86) decays exponentially in its
original time, with right noise coefficient `1/2` and drift `-(η + N)/4`. -/
theorem MatrixMultiplicativeHalfSolution.ae_eventual_exponential_decay
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ}
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a ω t => D.B a t ω) P) (hN : 0 < N) (hη : -1 < η) :
    ∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ‖Q.forward t ω‖ ≤ Real.exp (-c * (t : ℝ)) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let W (u : MatrixDriver N) := D.B ((matrixDriver N).symm u)
  have hW (u : MatrixDriver N) : IsBrownianReal (W u) P := D.brownian ((matrixDriver N).symm u)
  have mW (u : MatrixDriver N) (t : ℝ≥0) : Measurable (W u t) :=
    ((D.adapted ((matrixDriver N).symm u) t).mono (D.filtration.le t)).measurable
  have hWPath : iIndepFun (fun u ω t => W u t ω) P :=
    iIndepFun.precomp (matrixDriver N).symm.injective hD
  let ν := (η + (N : ℝ)) / 2
  obtain ⟨M, _K, hMa, _hKa, hMc, _hKc, hInit, _hInv, hMI, _hKI, _hKadjI⟩ :=
    MatrixBougerol.WNaturalVariationConstructionMatrices.exists_W_natural_source_matrices
      W hW mW hWPath (-ν)
  have hM0 := hInit.mono fun _ h => h.1
  have hν : ((Fintype.card (Fin N) : ℝ) - 1) / 2 < ν := by
    simp only [Fintype.card_fin, ν]
    linarith
  have hNative := MatrixBougerol.MultiplicativeRowEnergy.natural_multiplicative_eventual_exponential_decay
    W hW mW hWPath ν M hMa hMc hM0 hMI hν
  let S := forwardSolutionOfNative W hW mW hWPath (-ν) M hMa hMc hM0 hMI
  have hWIdx : iIndepFun (fun u ω t => (indexedNativeBasis W hW mW hWPath).B u t ω) P :=
    iIndepFun.precomp (matrixDriver N).injective hWPath
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hscale : MatrixBougerol.InverseAlgebra.noiseScale / Real.sqrt 2 = 1 / 2 := by
    unfold MatrixBougerol.InverseAlgebra.noiseScale
    rw [div_div, Real.mul_self_sqrt (by norm_num)]
  have hPath : IdentDistrib (fun ω t => M (t / 2) ω) (fun ω t => Q.forward t ω) P P :=
    forwardPath_identDistrib_of_coefficients (S.halfClock _ hsqrt) Q.asForwardSolution
      hscale (by dsimp [ν]; ring) (halfClockSourceBrownianBasis_pathIndependent _ _ _ hWIdx) hD
  have hHalf : ∀ᵐ ω ∂P, (fun t => M (t / 2) ω) ∈ exponentialTailPaths N := by
    filter_upwards [hNative] with ω hω
    obtain ⟨c, hc, hDecay⟩ := hω
    obtain ⟨s, hs⟩ := eventually_atTop.mp hDecay
    refine mem_exponentialTailPaths_of_bound (half_pos hc) (eventually_atTop.mpr ⟨s * 2, ?_⟩)
    intro t ht
    have hst : s ≤ t / 2 := (le_div_iff₀ (by norm_num)).mpr ht
    convert hs (t / 2) hst using 2
    push_cast
    ring
  have hQ : ∀ᵐ ω ∂P, (fun t => Q.forward t ω) ∈ exponentialTailPaths N := by
    apply (ae_map_iff hPath.aemeasurable_snd (measurableSet_exponentialTailPaths (N := N))).mp
    rw [← hPath.map_eq]
    exact (ae_map_iff hPath.aemeasurable_fst (measurableSet_exponentialTailPaths (N := N))).mpr hHalf
  filter_upwards [Q.forward_continuous, hQ] with ω hω hTail
  exact bound_of_mem_exponentialTailPaths hω hTail

/-- The finite Gram integrals in (88) converge to the infinite Gram integral
on a conull set. The matrix integrand is Bochner integrable on `[0,∞)`. -/
theorem MatrixMultiplicativeHalfSolution.ae_halfGram_converges
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ}
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a ω t => D.B a t ω) P) (hN : 0 < N) (hη : -1 < η) :
    ∀ᵐ ω ∂P,
      IntegrableOn (fun r : ℝ => Q.forward r.toNNReal ω * (Q.forward r.toNNReal ω)ᴴ)
        (Ici (0 : ℝ)) volume ∧
      Tendsto (fun t : ℝ≥0 => (1 / 2 : ℝ) • ∫ r in Ioc (0 : ℝ) (t : ℝ),
        Q.forward r.toNNReal ω * (Q.forward r.toNNReal ω)ᴴ) atTop
        (𝓝 ((1 / 2 : ℝ) • ∫ r in Ici (0 : ℝ),
          Q.forward r.toNNReal ω * (Q.forward r.toNNReal ω)ᴴ)) := by
  filter_upwards [Q.forward_continuous, Q.ae_eventual_exponential_decay hD hN hη] with ω hω hDecay
  obtain ⟨c, hc, hDecay⟩ := hDecay
  have hi := MatrixBougerol.RowNormDecayIntegrability.integrableOn_mul_conjTranspose_of_exponential_decay
    (fun t => Q.forward t ω) hω c hc hDecay
  refine ⟨hi, ?_⟩
  have hTop : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hInt := intervalIntegral_tendsto_integral_Ioi 0 (hi.mono_set Ioi_subset_Ici_self) hTop
  rw [integral_Ici_eq_integral_Ioi]
  have hScaled := hInt.const_smul (1 / 2 : ℝ)
  exact hScaled.congr fun t => congrArg ((1 / 2 : ℝ) • ·)
    (intervalIntegral.integral_of_le t.coe_nonneg)

end ISDE.Finite
