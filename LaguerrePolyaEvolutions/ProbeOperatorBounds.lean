module

public import LaguerrePolyaEvolutions.ProductGenerator
public import GLNSpde.Entire.Calculus
public import LaguerrePolyaEvolutions.PositiveLaplace
public import LaguerrePolyaEvolutions.LaplaceDerivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Uniform chamber bounds for the product generator actions in (46)–(47). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open GLNSpde GLNSpde.Draft
open scoped BigOperators ProbabilityTheory Topology

namespace LaguerrePolyaEvolutions

/-- The signed generator-plus-potential applied to the separated product probe. -/
def signedProbeOperator {n : ℕ} (a b : ℝ) (g : E) (u : Fin n → ℝ) : ℂ :=
  signedDualGenerator a u (productFirst (signedProbe g) u) (productSecond (signedProbe g) u) +
    signedDualPotential b u * signedProductProbe g u

/-- A state-independent envelope for the signed generator coefficients. -/
def signedCoefficientEnvelope {n : ℕ} (a b : ℝ) (u : Fin n → ℝ) : ℝ :=
  (∑ i, ((u i) ^ 2 + |signedDualDrift a u i|)) + ‖signedDualPotential b u‖

lemma signedCoefficientEnvelope_nonneg {n : ℕ} (a b : ℝ) (u : Fin n → ℝ) :
    0 ≤ signedCoefficientEnvelope a b u :=
  add_nonneg (Finset.sum_nonneg fun _i _ => add_nonneg (sq_nonneg _) (abs_nonneg _)) (norm_nonneg _)

private lemma norm_productOperator_le {n : ℕ} (d c : Fin n → ℂ) (V f : ℂ)
    (first second : Fin n → ℂ) :
    ‖(∑ i, (d i * second i + c i * first i)) + V * f‖ ≤
      (∑ i, (‖d i‖ * ‖second i‖ + ‖c i‖ * ‖first i‖)) + ‖V‖ * ‖f‖ := by
  calc
    _ ≤ ‖∑ i, (d i * second i + c i * first i)‖ + ‖V * f‖ := norm_add_le _ _
    _ ≤ (∑ i, ‖d i * second i + c i * first i‖) + ‖V * f‖ :=
      add_le_add (norm_sum_le _ _) le_rfl
    _ ≤ _ := by
      rw [norm_mul]
      apply add_le_add _ le_rfl
      apply Finset.sum_le_sum
      intro i _
      simpa only [norm_mul] using norm_add_le (d i * second i) (c i * first i)

/-- The precise linear-in-size bound used in (47), before restricting to a compact chamber. -/
theorem norm_signedProbeOperator_le {n : ℕ} (a b : ℝ) (g : E) (u : Fin n → ℝ) :
    ‖signedProbeOperator a b g u‖ ≤ signedCoefficientEnvelope a b u * (1 + signedSize g) := by
  have hR : 0 ≤ signedSize g := signedSize_nonneg g
  have hsqrt : Real.sqrt (signedSize g) ≤ 1 + signedSize g := by
    nlinarith [Real.sq_sqrt hR, Real.sqrt_nonneg (signedSize g),
      sq_nonneg (Real.sqrt (signedSize g) - 1)]
  have hfirst (i : Fin n) : ‖productFirst (signedProbe g) u i‖ ≤ 1 + signedSize g :=
    (norm_productFirst_signed_le g u i).trans hsqrt
  have hsecond (i : Fin n) : ‖productSecond (signedProbe g) u i‖ ≤ 1 + signedSize g :=
    (norm_productSecond_signed_le g u i).trans (by linarith)
  have hvalue : ‖signedProductProbe g u‖ ≤ 1 + signedSize g :=
    (norm_signedProductProbe_le_one g u).trans (by linarith)
  calc
    _ ≤ (∑ i, (‖(((u i) ^ 2 : ℝ) : ℂ)‖ * ‖productSecond (signedProbe g) u i‖ +
        ‖(signedDualDrift a u i : ℂ)‖ * ‖productFirst (signedProbe g) u i‖)) +
        ‖signedDualPotential b u‖ * ‖signedProductProbe g u‖ :=
      norm_productOperator_le _ _ _ _ _ _
    _ ≤ (∑ i, (((u i) ^ 2 + |signedDualDrift a u i|) * (1 + signedSize g))) +
        ‖signedDualPotential b u‖ * (1 + signedSize g) := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
          Real.norm_eq_abs, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hsecond i) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (hfirst i) (abs_nonneg _))
      · exact mul_le_mul_of_nonneg_left hvalue (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← add_mul]; rfl

/-- The rational interaction coefficients are continuous on every collision-free set. -/
lemma continuousOn_interactionSum {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : ∀ u ∈ D, Function.Injective u) (i : Fin n) :
    ContinuousOn (fun u => ∑ j ∈ Finset.univ.erase i, u i * u j / (u i - u j)) D := by
  apply continuousOn_finsetSum
  intro j hj
  exact ((continuous_apply i).continuousOn.mul (continuous_apply j).continuousOn).div
    ((continuous_apply i).continuousOn.sub (continuous_apply j).continuousOn)
    (fun u hu => sub_ne_zero.mpr ((hD u hu).ne (Finset.ne_of_mem_erase hj).symm))

lemma continuousOn_signedDualDrift {n : ℕ} (a : ℝ) {D : Set (Fin n → ℝ)}
    (hD : ∀ u ∈ D, Function.Injective u) (i : Fin n) :
    ContinuousOn (fun u => signedDualDrift a u i) D := by
  unfold signedDualDrift
  exact ((continuous_apply i).continuousOn.const_mul _).add
    ((continuousOn_interactionSum hD i).const_mul 2)

lemma continuousOn_glFiniteDrift {n : ℕ} (θ : ℝ) {D : Set (Fin n → ℝ)}
    (hD : ∀ u ∈ D, Function.Injective u) (i : Fin n) :
    ContinuousOn (fun u => glFiniteDrift θ u i) D := by
  simp only [positiveDual_drift_eq]
  exact ((continuous_apply i).continuousOn.const_mul _).add (continuousOn_interactionSum hD i)

lemma continuousOn_signedCoefficientEnvelope {n : ℕ} (a b : ℝ) {D : Set (Fin n → ℝ)}
    (hD : ∀ u ∈ D, Function.Injective u) : ContinuousOn (signedCoefficientEnvelope a b) D := by
  apply ContinuousOn.add
  · apply continuousOn_finsetSum
    intro i _
    exact ((continuous_apply i).continuousOn.pow 2).add (continuousOn_signedDualDrift a hD i).abs
  · exact (continuous_signedDualPotential b).norm.continuousOn

/-- On a compact collision-free argument set, the signed product operator is bounded by a
constant times `1 + γ² + δ`, uniformly over all entire-function states. -/
theorem exists_bound_signedProbeOperator {n : ℕ} (a b : ℝ) {D : Set (Fin n → ℝ)}
    (hcompact : IsCompact D) (hD : ∀ u ∈ D, Function.Injective u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E) (u : Fin n → ℝ), u ∈ D →
      ‖signedProbeOperator a b g u‖ ≤ C * (1 + signedSize g) := by
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image (continuousOn_signedCoefficientEnvelope a b hD)
  refine ⟨max 0 C, le_max_left _ _, fun g u hu => ?_⟩
  exact (norm_signedProbeOperator_le a b g u).trans
    (mul_le_mul_of_nonneg_right ((hC ⟨u, hu, rfl⟩).trans (le_max_right _ _))
      (by linarith [signedSize_nonneg g]))

/-- The signed-chamber formulation of (47). -/
theorem exists_bound_signedProbeOperator_chamber {n : ℕ} (a b : ℝ) (ℓ : Fin (n + 1))
    {D : Set (Fin n → ℝ)} (hcompact : IsCompact D) (hD : D ⊆ signedDualChamber ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E) (u : Fin n → ℝ), u ∈ D →
      ‖signedProbeOperator a b g u‖ ≤ C * (1 + signedSize g) :=
  exists_bound_signedProbeOperator a b hcompact (fun _u hu => (hD hu).1.injective)

lemma differentiableAt_iteratedDeriv_positiveProbe (g : EPlus) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (iteratedDeriv k (positiveProbe g)) s := by
  obtain ⟨ν, hν, hpos, _, hLaplace⟩ := exists_positiveProbe_laplace g
  let : IsProbabilityMeasure ν := hν
  have heq : positiveProbe g =ᶠ[𝓝 s] nonnegLaplace ν := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact hLaplace r hr.le
  have h := ProbabilityTheory.differentiableAt_iteratedDeriv_mgf
    (nonnegLaplace_mem_interior ν hpos hs) k
  rw [← nonnegLaplace_eq_mgf ν] at h
  exact h.congr_of_eventuallyEq (heq.iteratedDeriv k)

/-- The positive scalar probe embedded in the complex field used by the generator. -/
def positiveComplexProbe (g : EPlus) (s : ℝ) : ℂ := positiveProbe g s

lemma deriv_positiveComplexProbe_eq (g : EPlus) {s : ℝ} (hs : 0 < s) :
    deriv (positiveComplexProbe g) s = ((deriv (positiveProbe g) s : ℝ) : ℂ) := by
  have h : DifferentiableAt ℝ (positiveProbe g) s := by
    simpa only [iteratedDeriv_zero] using differentiableAt_iteratedDeriv_positiveProbe g 0 hs
  exact h.hasDerivAt.ofReal_comp.deriv

lemma deriv₂_positiveComplexProbe_eq (g : EPlus) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (positiveComplexProbe g)) s = ((deriv (deriv (positiveProbe g)) s : ℝ) : ℂ) := by
  have heq : deriv (positiveComplexProbe g) =ᶠ[𝓝 s]
      (fun r => ((deriv (positiveProbe g) r : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact deriv_positiveComplexProbe_eq g hr
  rw [heq.deriv_eq]
  have h : DifferentiableAt ℝ (deriv (positiveProbe g)) s := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      differentiableAt_iteratedDeriv_positiveProbe g 1 hs
  exact h.hasDerivAt.ofReal_comp.deriv

lemma norm_deriv_positiveComplexProbe_le (g : EPlus) {s : ℝ} (hs : 0 < s) :
    ‖deriv (positiveComplexProbe g) s‖ ≤ 1 / (Real.exp 1 * s) := by
  rw [deriv_positiveComplexProbe_eq g hs, Complex.norm_real, Real.norm_eq_abs]
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_one, pow_one] using
    norm_iteratedDeriv_positiveProbe_le g 1 hs

lemma norm_deriv₂_positiveComplexProbe_le (g : EPlus) {s : ℝ} (hs : 0 < s) :
    ‖deriv (deriv (positiveComplexProbe g)) s‖ ≤ (2 / (Real.exp 1 * s)) ^ 2 := by
  rw [deriv₂_positiveComplexProbe_eq g hs, Complex.norm_real, Real.norm_eq_abs]
  simpa [iteratedDeriv_succ] using norm_iteratedDeriv_positiveProbe_le g 2 hs

lemma norm_positiveComplexProbe_le_one (g : EPlus) {s : ℝ} (hs : 0 ≤ s) :
    ‖positiveComplexProbe g s‖ ≤ 1 := by
  rw [positiveComplexProbe, Complex.norm_real, Real.norm_of_nonneg (positiveProbe_pos g s hs).le]
  exact positiveProbe_le_one g s hs

lemma norm_productFirst_positive_le {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (i : Fin n) :
    ‖productFirst (positiveComplexProbe g) s i‖ ≤ 1 / (Real.exp 1 * s i) := by
  rw [productFirst, norm_mul, norm_prod]
  exact (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_positiveComplexProbe_le_one g (hs j).le)
      (norm_nonneg _)).trans (by simpa using norm_deriv_positiveComplexProbe_le g (hs i))

lemma norm_productSecond_positive_le {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (i : Fin n) :
    ‖productSecond (positiveComplexProbe g) s i‖ ≤ (2 / (Real.exp 1 * s i)) ^ 2 := by
  rw [productSecond, norm_mul, norm_prod]
  exact (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_positiveComplexProbe_le_one g (hs j).le)
      (norm_nonneg _)).trans (by simpa using norm_deriv₂_positiveComplexProbe_le g (hs i))

/-- The positive generator-plus-potential applied to the product probe. -/
def positiveProbeOperator {n : ℕ} (θ κ : ℝ) (g : EPlus) (s : Fin n → ℝ) : ℂ :=
  positiveDualFeynmanKacOperator θ κ s (positiveProductProbe g s : ℂ)
    (productFirst (positiveComplexProbe g) s) (productSecond (positiveComplexProbe g) s)

/-- The state-independent envelope obtained from the sharp first and second bounds (30). -/
def positiveCoefficientEnvelope {n : ℕ} (θ κ : ℝ) (s : Fin n → ℝ) : ℝ :=
  (∑ i, ((s i) ^ 2 / 2 * (2 / (Real.exp 1 * s i)) ^ 2 +
    |glFiniteDrift θ s i| * (1 / (Real.exp 1 * s i)))) + |positiveDualPotential κ s|

/-- The positive product operator has a state-independent bound on the positive chamber. -/
theorem norm_positiveProbeOperator_le {n : ℕ} (θ κ : ℝ) (g : EPlus) (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) : ‖positiveProbeOperator θ κ g s‖ ≤ positiveCoefficientEnvelope θ κ s := by
  calc
    _ ≤ (∑ i, (‖(((s i) ^ 2 / 2 : ℝ) : ℂ)‖ * ‖productSecond (positiveComplexProbe g) s i‖ +
        ‖(glFiniteDrift θ s i : ℂ)‖ * ‖productFirst (positiveComplexProbe g) s i‖)) +
        ‖(positiveDualPotential κ s : ℂ)‖ * ‖(positiveProductProbe g s : ℂ)‖ :=
      norm_productOperator_le _ _ _ _ _ _
    _ ≤ positiveCoefficientEnvelope θ κ s := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num)),
          Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_productSecond_positive_le g s hs i)
          (div_nonneg (sq_nonneg _) (by norm_num)))
          (mul_le_mul_of_nonneg_left (norm_productFirst_positive_le g s hs i) (abs_nonneg _))
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hnorm : ‖(positiveProductProbe g s : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (positiveProductProbe_nonneg g s (fun i => (hs i).le))]
          exact positiveProductProbe_le_one g s (fun i => (hs i).le)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm (abs_nonneg (positiveDualPotential κ s))

lemma continuousOn_positiveCoefficientEnvelope {n : ℕ} (θ κ : ℝ) {D : Set (Fin n → ℝ)}
    (hD : ∀ s ∈ D, Function.Injective s) (hpos : ∀ s ∈ D, ∀ i, 0 < s i) :
    ContinuousOn (positiveCoefficientEnvelope θ κ) D := by
  have hinv (c : ℝ) (i : Fin n) : ContinuousOn (fun s => c / (Real.exp 1 * s i)) D :=
    continuousOn_const.div (continuousOn_const.mul (continuous_apply i).continuousOn)
      (fun s hs => mul_ne_zero (Real.exp_ne_zero _) (hpos s hs i).ne')
  apply ContinuousOn.add
  · apply continuousOn_finsetSum
    intro i _
    exact (((continuous_apply i).continuousOn.pow 2).div_const 2 |>.mul ((hinv 2 i).pow 2)).add
      ((continuousOn_glFiniteDrift θ hD i).abs.mul (hinv 1 i))
  · exact (continuous_positiveDualPotential κ).continuousOn.abs

/-- The positive bound immediately preceding (47): on every compact positive collision-free
argument set the operator is bounded uniformly over all states `g`. -/
theorem exists_bound_positiveProbeOperator {n : ℕ} (θ κ : ℝ) {D : Set (Fin n → ℝ)}
    (hcompact : IsCompact D) (hD : ∀ s ∈ D, Function.Injective s)
    (hpos : ∀ s ∈ D, ∀ i, 0 < s i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : EPlus) (s : Fin n → ℝ), s ∈ D →
      ‖positiveProbeOperator θ κ g s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image (continuousOn_positiveCoefficientEnvelope θ κ hD hpos)
  refine ⟨max 0 C, le_max_left _ _, fun g s hs => ?_⟩
  exact (norm_positiveProbeOperator_le θ κ g s (hpos s hs)).trans
    ((hC ⟨s, hs, rfl⟩).trans (le_max_right _ _))

/-- The open nonvanishing locus for joint entire-function/spectral-point evaluation. -/
abbrev NonzeroEntirePair := {p : Entire × ℂ // p.1.1 p.2 ≠ 0}

lemma continuous_reciprocal_value_joint :
    Continuous (fun p : NonzeroEntirePair => reciprocal p.1.1 p.1.2) :=
  (continuous_entire_eval.comp continuous_subtype_val).inv₀ (fun p => p.2)

lemma continuous_reciprocal_first_joint :
    Continuous (fun p : NonzeroEntirePair => deriv (reciprocal p.1.1) p.1.2) := by
  have hf : Continuous (fun p : NonzeroEntirePair => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hz : Continuous (fun p : NonzeroEntirePair => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have h0 := continuous_entire_eval.comp (hf.prodMk hz)
  have h1 := continuous_entire_eval.comp ((continuous_entireDeriv.comp hf).prodMk hz)
  have hc := h1.neg.div (h0.pow 2) (fun p => pow_ne_zero 2 p.2)
  convert hc using 1
  funext p
  exact (hasDerivAt_reciprocal p.1.1 p.2).deriv

lemma continuous_reciprocal_second_joint :
    Continuous (fun p : NonzeroEntirePair => deriv (deriv (reciprocal p.1.1)) p.1.2) := by
  have hf : Continuous (fun p : NonzeroEntirePair => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hz : Continuous (fun p : NonzeroEntirePair => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have h0 := continuous_entire_eval.comp (hf.prodMk hz)
  have h1 := continuous_entire_eval.comp ((continuous_entireDeriv.comp hf).prodMk hz)
  have h2 := continuous_entire_eval.comp
    (((continuous_entireDeriv.comp continuous_entireDeriv).comp hf).prodMk hz)
  have hc := (((h1.pow 2).const_mul 2).div (h0.pow 3) (fun p => pow_ne_zero 3 p.2)).sub
    (h2.div (h0.pow 2) (fun p => pow_ne_zero 2 p.2))
  convert hc using 1
  funext p
  exact (hasDerivAt_deriv_reciprocal p.1.1 p.2).deriv

def signedNonzeroEvaluation (p : E × ℝ) : NonzeroEntirePair :=
  ⟨(p.1.1, Complex.I * (p.2 : ℂ)), signed_eval_imaginary_ne_zero p.1 p.2⟩

lemma continuous_signedNonzeroEvaluation : Continuous signedNonzeroEvaluation :=
  ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).subtype_mk _

lemma continuous_signedProbe_joint : Continuous (fun p : E × ℝ => signedProbe p.1 p.2) :=
  continuous_reciprocal_value_joint.comp continuous_signedNonzeroEvaluation

lemma continuous_signedProbe_first_joint :
    Continuous (fun p : E × ℝ => deriv (signedProbe p.1) p.2) := by
  have hc := (continuous_reciprocal_first_joint.comp continuous_signedNonzeroEvaluation).const_mul Complex.I
  convert hc using 1
  funext p
  exact signedProbe_first_axis_deriv p.1 p.2

lemma continuous_signedProbe_second_joint :
    Continuous (fun p : E × ℝ => deriv (deriv (signedProbe p.1)) p.2) := by
  have hc := (continuous_reciprocal_second_joint.comp continuous_signedNonzeroEvaluation).neg
  convert hc using 1
  funext p
  exact signedProbe_second_axis_deriv p.1 p.2

lemma continuous_productFirst_signed_joint {n : ℕ} (i : Fin n) :
    Continuous (fun p : E × (Fin n → ℝ) => productFirst (signedProbe p.1) p.2 i) := by
  apply Continuous.mul
  · exact continuous_signedProbe_first_joint.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  · apply continuous_finsetProd
    intro j _
    exact continuous_signedProbe_joint.comp
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))

lemma continuous_productSecond_signed_joint {n : ℕ} (i : Fin n) :
    Continuous (fun p : E × (Fin n → ℝ) => productSecond (signedProbe p.1) p.2 i) := by
  apply Continuous.mul
  · exact continuous_signedProbe_second_joint.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  · apply continuous_finsetProd
    intro j _
    exact continuous_signedProbe_joint.comp
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))

lemma continuous_signedProductProbe_joint {n : ℕ} :
    Continuous (fun p : E × (Fin n → ℝ) => signedProductProbe p.1 p.2) := by
  apply continuous_finsetProd
  intro i _
  exact continuous_signedProbe_joint.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

/-- Joint continuity of the signed generator action on a collision-free argument set. -/
theorem continuous_signedProbeOperator_joint {n : ℕ} (a b : ℝ) {D : Set (Fin n → ℝ)}
    (hD : ∀ u ∈ D, Function.Injective u) :
    Continuous (fun p : E × D => signedProbeOperator a b p.1 p.2.1) := by
  have hv : Continuous (fun p : E × D => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    apply Continuous.add
    · exact ((Complex.continuous_ofReal.comp
        (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).pow 2)).mul
        ((continuous_productSecond_signed_joint i).comp hv))
    · exact ((Complex.continuous_ofReal.comp
        ((continuousOn_signedDualDrift a hD i).domRestrict.comp continuous_snd)).mul
        ((continuous_productFirst_signed_joint i).comp hv))
  · exact ((continuous_signedDualPotential b).comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_signedProductProbe_joint.comp hv)

def positiveNonzeroEvaluation (p : EPlus × Ioi (0 : ℝ)) : NonzeroEntirePair :=
  ⟨(p.1.1, -(p.2.1 : ℂ)), positive_eval_neg_ne_zero p.1 p.2.2.le⟩

lemma continuous_positiveNonzeroEvaluation : Continuous positiveNonzeroEvaluation :=
  ((continuous_subtype_val.comp continuous_fst).prodMk
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).neg).subtype_mk _

lemma continuous_positiveComplexProbe_joint :
    Continuous (fun p : EPlus × Ioi (0 : ℝ) => positiveComplexProbe p.1 p.2.1) := by
  have hc := continuous_reciprocal_value_joint.comp continuous_positiveNonzeroEvaluation
  convert hc using 1
  funext p
  exact positiveProbe_complex p.1 p.2.1

lemma continuous_positiveComplexProbe_first_joint :
    Continuous (fun p : EPlus × Ioi (0 : ℝ) => deriv (positiveComplexProbe p.1) p.2.1) := by
  have hc := (continuous_reciprocal_first_joint.comp continuous_positiveNonzeroEvaluation).neg
  convert hc using 1
  funext p
  rw [deriv_positiveComplexProbe_eq p.1 p.2.2]
  exact positiveProbe_first_axis_deriv p.1 p.2.2

lemma continuous_positiveComplexProbe_second_joint :
    Continuous (fun p : EPlus × Ioi (0 : ℝ) => deriv (deriv (positiveComplexProbe p.1)) p.2.1) := by
  have hc := continuous_reciprocal_second_joint.comp continuous_positiveNonzeroEvaluation
  convert hc using 1
  funext p
  rw [deriv₂_positiveComplexProbe_eq p.1 p.2.2]
  exact positiveProbe_second_axis_deriv p.1 p.2.2

private lemma continuous_positiveArgumentPair {n : ℕ} {D : Set (Fin n → ℝ)}
    (hpos : ∀ s ∈ D, ∀ i, 0 < s i) (i : Fin n) :
    Continuous (fun p : EPlus × D =>
      (p.1, (⟨p.2.1 i, hpos p.2.1 p.2.2 i⟩ : Ioi (0 : ℝ)))) :=
  continuous_fst.prodMk
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

lemma continuous_productFirst_positive_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hpos : ∀ s ∈ D, ∀ i, 0 < s i) (i : Fin n) :
    Continuous (fun p : EPlus × D => productFirst (positiveComplexProbe p.1) p.2.1 i) := by
  apply Continuous.mul
  · exact continuous_positiveComplexProbe_first_joint.comp (continuous_positiveArgumentPair hpos i)
  · apply continuous_finsetProd
    intro j _
    exact continuous_positiveComplexProbe_joint.comp (continuous_positiveArgumentPair hpos j)

lemma continuous_productSecond_positive_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hpos : ∀ s ∈ D, ∀ i, 0 < s i) (i : Fin n) :
    Continuous (fun p : EPlus × D => productSecond (positiveComplexProbe p.1) p.2.1 i) := by
  apply Continuous.mul
  · exact continuous_positiveComplexProbe_second_joint.comp (continuous_positiveArgumentPair hpos i)
  · apply continuous_finsetProd
    intro j _
    exact continuous_positiveComplexProbe_joint.comp (continuous_positiveArgumentPair hpos j)

lemma continuous_positiveProductProbe_complex_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hpos : ∀ s ∈ D, ∀ i, 0 < s i) :
    Continuous (fun p : EPlus × D => (positiveProductProbe p.1 p.2.1 : ℂ)) := by
  have hc : Continuous (fun p : EPlus × D => ∏ i, positiveComplexProbe p.1 (p.2.1 i)) := by
    apply continuous_finsetProd
    intro i _
    exact continuous_positiveComplexProbe_joint.comp (continuous_positiveArgumentPair hpos i)
  simpa only [positiveComplexProbe, positiveProductProbe, Complex.ofReal_prod] using hc

/-- Joint continuity of the positive generator action on a positive collision-free argument set. -/
theorem continuous_positiveProbeOperator_joint {n : ℕ} (θ κ : ℝ) {D : Set (Fin n → ℝ)}
    (hD : ∀ s ∈ D, Function.Injective s) (hpos : ∀ s ∈ D, ∀ i, 0 < s i) :
    Continuous (fun p : EPlus × D => positiveProbeOperator θ κ p.1 p.2.1) := by
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    apply Continuous.add
    · exact ((Complex.continuous_ofReal.comp
        ((((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).pow 2).div_const 2)).mul
        (continuous_productSecond_positive_joint hpos i))
    · exact ((Complex.continuous_ofReal.comp
        ((continuousOn_glFiniteDrift θ hD i).domRestrict.comp continuous_snd)).mul
        (continuous_productFirst_positive_joint hpos i))
  · exact (Complex.continuous_ofReal.comp
      ((continuous_positiveDualPotential κ).comp (continuous_subtype_val.comp continuous_snd))).mul
      (continuous_positiveProductProbe_complex_joint hpos)

end LaguerrePolyaEvolutions
