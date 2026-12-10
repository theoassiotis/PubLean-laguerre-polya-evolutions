module

public import HuaPickrell.FiniteInvariant
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Determinant-side prerequisites for the finite Feller proof.

The normalization below records the factorial correction to the fully confluent
formula on p. 19 of arXiv:1703.01813v3. Analytic convergence of general higher
divided differences and the required uniform integral bounds remain separate inputs.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology BoundedContinuousFunction ZeroAtInfty

namespace HuaPickrell

set_option backward.isDefEq.respectTransparency false

lemma det_vandermonde_eq (n : ℕ) (x : Fin n → ℝ) :
    (Matrix.vandermonde x).det = vandermonde x := by
  rw [Matrix.det_vandermonde]
  unfold vandermonde
  congr 1
  ext i
  congr 1
  ext j
  simp

/-- Newton basis ordered in the same ascending row convention as the paper. -/
noncomputable def newtonBasis {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (u : ℝ) : ℝ :=
  ∏ l ∈ Finset.univ.filter (· < k), (u - x l)

noncomputable def newtonEvaluation {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => newtonBasis x k (x i)

lemma newtonEvaluation_isLowerTriangular {n : ℕ} (x : Fin n → ℝ) :
    (newtonEvaluation x).IsLowerTriangular := by
  intro i j hij
  apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)
  exact sub_self _

/-- The Newton evaluation determinant is exactly the ascending Vandermonde. -/
theorem det_newtonEvaluation {n : ℕ} (x : Fin n → ℝ) :
    (newtonEvaluation x).det = vandermonde x := by
  rw [Matrix.det_of_isLowerTriangular _ (newtonEvaluation_isLowerTriangular x)]
  unfold newtonEvaluation newtonBasis vandermonde
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]

/-- Any Newton interpolation coefficients divide out the Vandermonde exactly.
For scalar transition rows these coefficients are the corresponding divided differences. -/
theorem normalized_det_eq_newton_coefficients {n : ℕ} (x : Fin n → ℝ)
    (F C : Matrix (Fin n) (Fin n) ℝ) (hx : vandermonde x ≠ 0)
    (hinterpolate : F = newtonEvaluation x * C) : F.det / vandermonde x = C.det := by
  rw [hinterpolate, Matrix.det_mul, det_newtonEvaluation]
  field_simp

/-- Rows of derivatives with the factorial required by Taylor expansion. -/
noncomputable def confluentTaylorMatrix {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (i.val.factorial : ℝ)⁻¹ * D i j

/-- The fully confluent determinant has one inverse factorial for every derivative row. -/
theorem det_confluentTaylorMatrix {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    (confluentTaylorMatrix D).det =
      (∏ i : Fin n, (i.val.factorial : ℝ)⁻¹) * D.det :=
  Matrix.det_mul_column _ _

/-- Evaluation of the exact degree-(n-1) Taylor polynomial at all row coordinates. -/
noncomputable def taylorEvaluation {n : ℕ} (z : ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin n, (x i - z) ^ k.val * ((k.val.factorial : ℝ)⁻¹ * D k j)

lemma taylorEvaluation_eq_mul {n : ℕ} (z : ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    taylorEvaluation z D x = Matrix.vandermonde (fun i => x i - z) * confluentTaylorMatrix D := by
  ext i j
  rfl

/-- Exact confluence formula for Taylor-polynomial rows, in every dimension.
The inverse-factorial product cannot be dropped from the displayed determinant. -/
theorem normalized_det_taylorEvaluation {n : ℕ} (z : ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hx : vandermonde x ≠ 0) :
    (taylorEvaluation z D x).det / vandermonde x =
      (∏ i : Fin n, (i.val.factorial : ℝ)⁻¹) * D.det := by
  rw [taylorEvaluation_eq_mul, Matrix.det_mul, Matrix.det_vandermonde_sub,
    det_vandermonde_eq, det_confluentTaylorMatrix]
  field_simp

/-- Subtract a coincident row and divide its difference by the coordinate gap. -/
lemma det_updateRow_slope {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → Fin n → ℝ) (u v : ℝ) (r q : Fin n) (hrq : r ≠ q)
    (hrow : M r = f u) :
    (M.updateRow q (slope f u v)).det = (M.updateRow q (f v)).det / (v - u) := by
  have hzero : (M.updateRow q (f u)).det = 0 := by
    rw [← hrow]
    exact Matrix.det_updateRow_eq_zero hrq
  rw [slope_def_module, Matrix.det_updateRow_smul]
  have hsub : (M.updateRow q (f v - f u)).det = (M.updateRow q (f v)).det := by
    have hneg : -(f u) = (-1 : ℝ) • f u := by simp
    rw [sub_eq_add_neg, hneg, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hzero]
    ring
  rw [hsub]
  ring

/-- Analytic confluence of a single colliding pair in arbitrary dimension.
The other rows stay fixed. Only the actual derivative of the scalar row is assumed. -/
theorem tendsto_det_div_gap_of_hasDerivAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → Fin n → ℝ) (f' : Fin n → ℝ) (u : ℝ)
    (r q : Fin n) (hrq : r ≠ q) (hrow : M r = f u) (hf : HasDerivAt f f' u) :
    Tendsto (fun v => (M.updateRow q (f v)).det / (v - u)) (𝓝[≠] u)
      (𝓝 ((M.updateRow q f').det)) := by
  have hcont : Continuous (fun row : Fin n → ℝ => (M.updateRow q row).det) :=
    (continuous_const.matrix_updateRow q continuous_id).matrix_det
  have ht := (hcont.tendsto f').comp hf.tendsto_slope
  simpa only [Function.comp_def, det_updateRow_slope M f u _ r q hrq hrow] using ht

/-- A matrix of the actual successive scalar derivatives at the confluent start. -/
noncomputable def confluentDerivativeMatrix {n : ℕ} (f : Fin n → ℝ → ℝ) (z : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => iteratedDeriv i.val (f j) z

/-- The all-row confluence conclusion after the analytic divided-difference limits
have been established. The interpolation and limit hypotheses are explicit; the
factorial correction is supplied by the checked determinant algebra above. -/
theorem tendsto_normalized_det_of_newton_limits {n : ℕ} {A : Type*} (L : Filter A)
    (x : A → Fin n → ℝ) (F C : A → Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hx : ∀ᶠ a in L, vandermonde (x a) ≠ 0)
    (hinterpolate : ∀ᶠ a in L, F a = newtonEvaluation (x a) * C a)
    (hlimit : ∀ i j, Tendsto (fun a => C a i j) L
      (𝓝 ((i.val.factorial : ℝ)⁻¹ * D i j))) :
    Tendsto (fun a => (F a).det / vandermonde (x a)) L
      (𝓝 ((∏ i : Fin n, (i.val.factorial : ℝ)⁻¹) * D.det)) := by
  have hc : Tendsto C L (𝓝 (confluentTaylorMatrix D)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hlimit i j
  have hdet : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) :=
    continuous_id.matrix_det
  have ht := (hdet.tendsto (confluentTaylorMatrix D)).comp hc
  rw [det_confluentTaylorMatrix] at ht
  apply ht.congr'
  filter_upwards [hx, hinterpolate] with a hxa hia
  exact (normalized_det_eq_newton_coefficients (x a) (F a) (C a) hxa hia).symm

/-- Scheffé's argument: nonnegative densities converging pointwise and in mass
converge in L¹. Thus a separate domination bound is unnecessary for fixed-time
continuity once the determinant density has a continuous normalized extension. -/
theorem tendsto_integral_abs_sub_of_nonnegative_densities
    {X A : Type*} [MeasurableSpace X] (ν : Measure X)
    (L : Filter A) [L.IsCountablyGenerated] (F : A → X → ℝ) (f : X → ℝ)
    (hF : ∀ a, Integrable (F a) ν) (hf : Integrable f ν)
    (hFpos : ∀ a, ∀ᵐ x ∂ν, 0 ≤ F a x) (hfpos : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hpoint : ∀ᵐ x ∂ν, Tendsto (fun a => F a x) L (𝓝 (f x)))
    (hmass : Tendsto (fun a => ∫ x, F a x ∂ν) L (𝓝 (∫ x, f x ∂ν))) :
    Tendsto (fun a => ∫ x, |F a x - f x| ∂ν) L (𝓝 0) := by
  have hmin_int (a : A) : Integrable (fun x => min (F a x) (f x)) ν := by
    apply hf.mono' (((hF a).aestronglyMeasurable.aemeasurable.min hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
    filter_upwards [hFpos a, hfpos] with x hFx hfx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hFx hfx)]
    exact min_le_right _ _
  have hmin : Tendsto (fun a => ∫ x, min (F a x) (f x) ∂ν) L (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (Filter.Eventually.of_forall fun a => (hmin_int a).aestronglyMeasurable) ?_ hf ?_
    · filter_upwards [] with a
      filter_upwards [hFpos a, hfpos] with x hFx hfx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hFx hfx)]
      exact min_le_right _ _
    · filter_upwards [hpoint] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := f x))
  have hid (a : A) : (∫ x, |F a x - f x| ∂ν) =
      (∫ x, F a x ∂ν) + (∫ x, f x ∂ν) - 2 * (∫ x, min (F a x) (f x) ∂ν) := by
    have hfun : (fun x => |F a x - f x|) =
        (fun x => F a x + f x - 2 * min (F a x) (f x)) := by
      funext x
      rcases le_total (F a x) (f x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    rw [hfun]
    have hsum : Integrable (fun x => F a x + f x) ν := (hF a).add hf
    rw [integral_sub hsum ((hmin_int a).const_mul 2),
      integral_add (hF a) hf, integral_const_mul]
  have ht := (hmass.add (tendsto_const_nhds (x := ∫ x, f x ∂ν))).sub (hmin.const_mul 2)
  simp only [show (∫ x, f x ∂ν) + (∫ x, f x ∂ν) - 2 * (∫ x, f x ∂ν) = 0 by ring] at ht
  simpa only [← hid] using ht

/-- Convergence of densities in L¹ gives convergence against every bounded
measurable real test, including the C₀ tests used by the finite Feller property. -/
theorem tendsto_integral_bounded_mul_of_L1
    {X A : Type*} [MeasurableSpace X] (ν : Measure X) (L : Filter A)
    (F : A → X → ℝ) (f g : X → ℝ) (C : ℝ)
    (hF : ∀ a, Integrable (F a) ν) (hf : Integrable f ν)
    (hg : AEStronglyMeasurable g ν) (hgb : ∀ᵐ x ∂ν, ‖g x‖ ≤ C)
    (hL1 : Tendsto (fun a => ∫ x, |F a x - f x| ∂ν) L (𝓝 0)) :
    Tendsto (fun a => ∫ x, g x * F a x ∂ν) L (𝓝 (∫ x, g x * f x ∂ν)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun a => C * (∫ x, |F a x - f x| ∂ν)) L (𝓝 0) := by
    simpa using hL1.const_mul C
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro a
  rw [← integral_sub ((hF a).bdd_mul hg hgb) (hf.bdd_mul hg hgb)]
  have hbound : ∀ᵐ x ∂ν, ‖g x * F a x - g x * f x‖ ≤ C * |F a x - f x| := by
    filter_upwards [hgb] with x hx
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (F a x - f x)]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  exact (norm_integral_le_of_norm_le (((hF a).sub hf).abs.const_mul C) hbound).trans_eq
    (integral_const_mul C _)

/-- In particular, pointwise convergence of probability densities suffices for
bounded-test convergence, by Scheffé's argument. -/
theorem tendsto_integral_bounded_mul_of_density_convergence
    {X A : Type*} [MeasurableSpace X] (ν : Measure X)
    (L : Filter A) [L.IsCountablyGenerated] (F : A → X → ℝ) (f g : X → ℝ) (C : ℝ)
    (hF : ∀ a, Integrable (F a) ν) (hf : Integrable f ν)
    (hFpos : ∀ a, ∀ᵐ x ∂ν, 0 ≤ F a x) (hfpos : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hpoint : ∀ᵐ x ∂ν, Tendsto (fun a => F a x) L (𝓝 (f x)))
    (hmass : Tendsto (fun a => ∫ x, F a x ∂ν) L (𝓝 (∫ x, f x ∂ν)))
    (hg : AEStronglyMeasurable g ν) (hgb : ∀ᵐ x ∂ν, ‖g x‖ ≤ C) :
    Tendsto (fun a => ∫ x, g x * F a x ∂ν) L (𝓝 (∫ x, g x * f x ∂ν)) :=
  tendsto_integral_bounded_mul_of_L1 ν L F f g C hF hf hg hgb
    (tendsto_integral_abs_sub_of_nonnegative_densities ν L F f hF hf hFpos hfpos hpoint hmass)

lemma integrable_and_integral_one_of_probability_density
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (d : Y → ℝ)
    (hd : Measurable d) (hdpos : ∀ y, 0 ≤ d y)
    [IsProbabilityMeasure (ν.withDensity (fun y => ENNReal.ofReal (d y)))] :
    Integrable d ν ∧ (∫ y, d y ∂ν) = 1 := by
  have hm : (∫⁻ y, ENNReal.ofReal (d y) ∂ν) = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      (measure_univ : (ν.withDensity (fun y => ENNReal.ofReal (d y))) univ = 1)
  have hpos : ∀ᵐ y ∂ν, 0 ≤ d y := Filter.Eventually.of_forall hdpos
  have hi : Integrable d ν := ⟨hd.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hpos).mpr (by rw [hm]; exact ENNReal.one_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpos hi.aestronglyMeasurable, hm]
  simp

/-- Fixed-time continuity of a Markov density representation follows from scalar
pointwise continuity and normalization alone. This is the Scheffé step in the
paper's determinant route and applies equally to a normalized confluent extension. -/
theorem continuous_kernelAction_of_continuous_density
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (κ : Kernel X Y) [IsMarkovKernel κ]
    (d : X → Y → ℝ) (hd : ∀ x, Measurable (d x)) (hdpos : ∀ x y, 0 ≤ d x y)
    (hκ : ∀ x, κ x = ν.withDensity (fun y => ENNReal.ofReal (d x y)))
    (hcont : ∀ y, Continuous (fun x => d x y))
    (g : Y → ℝ) (C : ℝ) (hg : AEStronglyMeasurable g ν)
    (hgb : ∀ᵐ y ∂ν, ‖g y‖ ≤ C) : Continuous (kernelAction κ g) := by
  have hmass (x : X) : Integrable (d x) ν ∧ (∫ y, d x y ∂ν) = 1 := by
    let : IsProbabilityMeasure (ν.withDensity (fun y => ENNReal.ofReal (d x y))) := by
      rw [← hκ x]
      infer_instance
    exact integrable_and_integral_one_of_probability_density ν (d x) (hd x) (hdpos x)
  have haction (x : X) : kernelAction κ g x = ∫ y, g y * d x y ∂ν := by
    unfold kernelAction
    rw [hκ x, integral_withDensity_eq_integral_toReal_smul
      (hd x).ennreal_ofReal (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top) g]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [ENNReal.toReal_ofReal (hdpos x y), smul_eq_mul, mul_comm]
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun z => kernelAction κ g z) (𝓝 x) (𝓝 (kernelAction κ g x))
  simp_rw [haction]
  apply tendsto_integral_bounded_mul_of_density_convergence ν (𝓝 x) d (d x) g C
    (fun z => (hmass z).1) (hmass x).1
    (fun z => Filter.Eventually.of_forall (hdpos z)) (Filter.Eventually.of_forall (hdpos x))
    (Filter.Eventually.of_forall fun y => (hcont y).tendsto x) _ hg hgb
  have heq : (fun z => ∫ y, d z y ∂ν) = (fun _ : X => (1 : ℝ)) :=
    funext fun z => (hmass z).2
  rw [heq, (hmass x).2]
  exact tendsto_const_nhds

 
abbrev StrictChamber (n : ℕ) := {x : Chamber n // Strict x}

lemma continuous_karlinMcGregor_of_scalar {n : ℕ} (p : TransitionDensity) (t : Time)
    (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2)) :
    Continuous (fun z : Chamber n × Chamber n => karlinMcGregor p t z.1 z.2) := by
  unfold karlinMcGregor
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hv : Continuous (Subtype.val : Chamber n → Fin n → ℝ) := continuous_subtype_val
  have hx : Continuous (fun z : Chamber n × Chamber n => z.1.val i) :=
    (continuous_apply i).comp (hv.comp continuous_fst)
  have hy : Continuous (fun z : Chamber n × Chamber n => z.2.val j) :=
    (continuous_apply j).comp (hv.comp continuous_snd)
  exact hp.comp (hx.prodMk hy)

lemma continuous_hpDensity_strict_start_of_scalar {n : ℕ} (s : ℂ)
    (p : TransitionDensity) (t : Time)
    (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2)) (y : Chamber n) :
    Continuous (fun x : StrictChamber n => hpDensity s p t x.val y) := by
  unfold hpDensity
  apply Continuous.mul
  · apply Continuous.mul continuous_const
    apply Continuous.div continuous_const
    · exact (continuous_vandermonde n).comp (continuous_subtype_val.comp continuous_subtype_val)
    · intro x
      exact (vandermonde_pos_of_strict x.val x.property).ne'
  · exact (continuous_karlinMcGregor_of_scalar p t hp).comp
      (continuous_subtype_val.prodMk continuous_const)

lemma continuous_hpDensity_target_of_scalar {n : ℕ} (s : ℂ)
    (p : TransitionDensity) (t : Time)
    (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2)) (x : Chamber n) :
    Continuous (fun y : Chamber n => hpDensity s p t x y) := by
  unfold hpDensity
  apply Continuous.mul
  · exact continuous_const.mul
      (((continuous_vandermonde n).comp continuous_subtype_val).div_const _)
  · exact (continuous_karlinMcGregor_of_scalar p t hp).comp
      (continuous_const.prodMk continuous_id)

/-- Fixed positive-time continuity at strict starts follows directly from continuous
scalar densities and the exact determinant transition representation. The passage to
closed starts still needs the normalized confluent determinant extension. -/
theorem continuous_kernelAction_strict_starts_of_scalar
    {n : ℕ} (s : ℂ) (p : TransitionDensity) (P : MarkovSemigroup (Chamber n))
    (hP : HasHPInteriorDensity s p P) (t : Time) (ht : 0 < t)
    (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2))
    (g : Chamber n →ᵇ ℝ) :
    Continuous (fun x : StrictChamber n => kernelAction (P.kernel t) g x.val) := by
  let : IsMarkovKernel (P.kernel t) := P.isMarkov t
  let K : Kernel (StrictChamber n) (Chamber n) :=
    (P.kernel t).comap Subtype.val measurable_subtype_coe
  change Continuous (kernelAction K g)
  refine continuous_kernelAction_of_continuous_density (chamberVolume n) K
    (fun x y => hpDensity s p t x.val y) ?_ ?_ ?_ ?_ g ‖g‖ ?_ ?_
  · intro x
    exact (continuous_hpDensity_target_of_scalar s p t hp x.val).measurable
  · intro x y
    exact (hP t ht x.val x.property).1 y
  · intro x
    exact (hP t ht x.val x.property).2
  · exact continuous_hpDensity_strict_start_of_scalar s p t hp
  · exact g.continuous.measurable.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => g.norm_coe_le_norm y

/-- Canonical Newton interpolation coefficients, constructed from the actual
lower triangular evaluation matrix. At distinct nodes these are not an assumed witness. -/
noncomputable def newtonCoefficients {n : ℕ} (x : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (newtonEvaluation x)⁻¹ * F

lemma newtonCoefficients_interpolate {n : ℕ} (x : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (hx : vandermonde x ≠ 0) :
    newtonEvaluation x * newtonCoefficients x F = F := by
  unfold newtonCoefficients
  apply Matrix.mul_nonsing_inv_cancel_left
  rw [det_newtonEvaluation]
  exact isUnit_iff_ne_zero.mpr hx

lemma normalized_det_eq_newtonCoefficients {n : ℕ} (x : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (hx : vandermonde x ≠ 0) :
    F.det / vandermonde x = (newtonCoefficients x F).det :=
  normalized_det_eq_newton_coefficients x F _ hx (newtonCoefficients_interpolate x F hx).symm

/-- Full confluence with canonical, rather than existential, interpolation coefficients.
The remaining analytic input is precisely their derivative/factorial limit. -/
theorem tendsto_normalized_det_of_newtonCoefficients_limits
    {n : ℕ} {A : Type*} (L : Filter A) (x : A → Fin n → ℝ)
    (F : A → Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hx : ∀ᶠ a in L, vandermonde (x a) ≠ 0)
    (hlimit : ∀ i j, Tendsto (fun a => newtonCoefficients (x a) (F a) i j) L
      (𝓝 ((i.val.factorial : ℝ)⁻¹ * D i j))) :
    Tendsto (fun a => (F a).det / vandermonde (x a)) L
      (𝓝 ((∏ i : Fin n, (i.val.factorial : ℝ)⁻¹) * D.det)) := by
  apply tendsto_normalized_det_of_newton_limits L x F
    (fun a => newtonCoefficients (x a) (F a)) D hx _ hlimit
  filter_upwards [hx] with a hxa
  exact (newtonCoefficients_interpolate (x a) (F a) hxa).symm

lemma confluentTaylorMatrix_factorial_diagonal (n : ℕ) :
    confluentTaylorMatrix (Matrix.diagonal (fun i : Fin n => (i.val.factorial : ℝ))) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [confluentTaylorMatrix, Nat.factorial_ne_zero]
  · simp [confluentTaylorMatrix, hij]

/-- The first nontrivial factorial correction is already visible in dimension three:
the derivative determinant of the monomial rows is two, while the normalized
evaluation determinant is one. -/
theorem factorial_correction_dimension_three :
    (Matrix.diagonal (fun i : Fin 3 => (i.val.factorial : ℝ))).det = 2 ∧
    (confluentTaylorMatrix (Matrix.diagonal (fun i : Fin 3 => (i.val.factorial : ℝ)))).det = 1 := by
  constructor
  · rw [Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ]
  · rw [confluentTaylorMatrix_factorial_diagonal, Matrix.det_one]

/-- The compact-return estimate in the paper is exactly what is needed for
preservation of vanishing at infinity. The hypothesis is stated in real masses,
which are finite because the kernel is Markov. -/
theorem kernelAction_zeroAtInfty_of_compact_escape
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (hescape : ∀ K : Set Y, IsCompact K →
      Tendsto (fun x => (κ x).real K) (cocompact X) (𝓝 0))
    (g : C₀(Y, ℝ)) : Tendsto (kernelAction κ g) (cocompact X) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hz : Tendsto (fun y => ‖g y‖) (cocompact Y) (𝓝 0) := by
    simpa only [norm_zero] using (zero_at_infty g).norm
  have hsmall : ∀ᶠ y in cocompact Y, ‖g y‖ < ε / 2 :=
    (tendsto_order.mp hz).2 _ hhalf
  obtain ⟨K, hK, hKg⟩ := mem_cocompact.mp hsmall
  have hmass : Tendsto (fun x => ‖g.toBCF‖ * (κ x).real K)
      (cocompact X) (𝓝 0) := by
    simpa only [mul_zero] using (hescape K hK).const_mul ‖g.toBCF‖
  filter_upwards [(tendsto_order.mp hmass).2 _ hhalf] with x hx
  have hi : Integrable g (κ x) := g.toBCF.integrable (κ x)
  have hinside : ‖∫ y in K, g y ∂κ x‖ ≤ ‖g.toBCF‖ * (κ x).real K :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun y _ => g.toBCF.norm_coe_le_norm y)
  have houtside : ‖∫ y in Kᶜ, g y ∂κ x‖ ≤ ε / 2 := by
    apply (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun y hy => (hKg hy).le)).trans
    exact (mul_le_mul_of_nonneg_left measureReal_le_one hhalf.le).trans_eq (mul_one _)
  rw [dist_zero_right]
  unfold kernelAction
  rw [← integral_add_compl hK.measurableSet hi]
  exact (norm_add_le _ _).trans (add_le_add hinside houtside) |>.trans_lt
    (by linarith)

/-- The two fixed-time Feller obligations: continuity of the action and compact escape. -/
theorem mapsC0_of_continuity_and_compact_escape
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (hcontinuous : ∀ g : C₀(Y, ℝ), Continuous (kernelAction κ g))
    (hescape : ∀ K : Set Y, IsCompact K →
      Tendsto (fun x => (κ x).real K) (cocompact X) (𝓝 0)) : MapsC0 κ := by
  intro g
  exact ⟨⟨⟨kernelAction κ g, hcontinuous g⟩,
    kernelAction_zeroAtInfty_of_compact_escape κ hescape g⟩, fun _ => rfl⟩

lemma norm_kernelAction_le_compact_mass_add
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    (g : Y →ᵇ ℝ) (K : Set Y) (hK : MeasurableSet K) (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : ∀ y ∉ K, ‖g y‖ ≤ ε) (x : X) :
    ‖kernelAction κ g x‖ ≤ ‖g‖ * (κ x).real K + ε := by
  have hinside : ‖∫ y in K, g y ∂κ x‖ ≤ ‖g‖ * (κ x).real K :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun y _ => g.norm_coe_le_norm y)
  have houtside : ‖∫ y in Kᶜ, g y ∂κ x‖ ≤ ε := by
    apply (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun y hy => hsmall y hy)).trans
    exact (mul_le_mul_of_nonneg_left measureReal_le_one hε).trans_eq (mul_one _)
  unfold kernelAction
  rw [← integral_add_compl hK (g.integrable (κ x))]
  exact (norm_add_le _ _).trans (add_le_add hinside houtside)

/-- Compact-uniform continuity at time zero and a compact-return estimate uniform
near zero give the sup-norm continuity required by Lemma 4.3. All analytic hypotheses
are exposed: no coupling estimate is substituted for the determinant argument. -/
theorem isFeller_of_compact_uniform_and_uniform_escape
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (P : MarkovSemigroup X) (hmaps : ∀ t, MapsC0 (P.kernel t))
    (hlocal : ∀ f : C₀(X, ℝ), ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝 (0 : Time), ∀ x ∈ K, ‖kernelAction (P.kernel t) f x - f x‖ < ε)
    (hescape : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ L : Set X, IsCompact L ∧
        ∀ᶠ t in 𝓝 (0 : Time), ∀ x ∉ L, (P.kernel t x).real K < ε) :
    IsFeller P := by
  intro f
  classical
  choose u hu using fun t => hmaps t f
  refine ⟨u, hu, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hquarter : 0 < ε / 4 := by positivity
  have hz : Tendsto (fun x => ‖f x‖) (cocompact X) (𝓝 0) := by
    simpa only [norm_zero] using (zero_at_infty f).norm
  obtain ⟨K, hK, hKf⟩ := mem_cocompact.mp ((tendsto_order.mp hz).2 _ hquarter)
  have hden : 0 < ‖f.toBCF‖ + 1 := by positivity
  have hη : 0 < ε / (4 * (‖f.toBCF‖ + 1)) := by positivity
  obtain ⟨L, hL, htail⟩ := hescape K hK _ hη
  filter_upwards [htail, hlocal f (L ∪ K) (hL.union hK) (ε / 2) (by positivity)] with t ht hcompact
  have hnorm : ‖u t - f‖ ≤ 3 * ε / 4 := by
    change ‖(u t - f).toBCF‖ ≤ 3 * ε / 4
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖u t x - f x‖ ≤ 3 * ε / 4
    rw [hu t x]
    by_cases hx : x ∈ L ∪ K
    · exact (hcompact x hx).le.trans (by linarith)
    · have hxL : x ∉ L := fun h => hx (Or.inl h)
      have hxK : x ∉ K := fun h => hx (Or.inr h)
      let : IsMarkovKernel (P.kernel t) := P.isMarkov t
      have hbound := norm_kernelAction_le_compact_mass_add (P.kernel t) f.toBCF K
        hK.measurableSet (ε / 4) hquarter.le (fun y hy => (hKf hy).le) x
      have hmul : ‖f.toBCF‖ * (P.kernel t x).real K ≤ ε / 4 := by
        have hlt := ht x hxL
        have hreal : 0 ≤ (P.kernel t x).real K := ENNReal.toReal_nonneg
        have hh : (P.kernel t x).real K * (4 * (‖f.toBCF‖ + 1)) < ε :=
          (lt_div_iff₀ (by positivity : 0 < 4 * (‖f.toBCF‖ + 1))).mp hlt
        nlinarith [norm_nonneg f.toBCF]
      exact (norm_sub_le _ _).trans (add_le_add hbound (hKf hxK).le) |>.trans
        (by linarith)
  rw [dist_eq_norm]
  exact hnorm.trans_lt (by linarith)

lemma compact_uniform_zero_of_joint_action_continuity
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : MarkovSemigroup X) (f : C₀(X, ℝ))
    (hjoint : ∀ x, ContinuousAt
      (fun z : Time × X => kernelAction (P.kernel z.1) f z.2) (0, x))
    (K : Set X) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ x ∈ K, ‖kernelAction (P.kernel t) f x - f x‖ < ε := by
  have hzero (x : X) : kernelAction (P.kernel 0) f x = f x := by
    unfold kernelAction
    rw [P.zero, Kernel.id_apply]
    exact integral_dirac' f x f.continuous.measurable.stronglyMeasurable
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  have hd : ContinuousAt
      (fun z : Time × X => ‖kernelAction (P.kernel z.1) f z.2 - f z.2‖) (0, x) :=
    ((hjoint x).sub (f.continuous.comp continuous_snd).continuousAt).norm
  have ht : Tendsto (fun z : Time × X => ‖kernelAction (P.kernel z.1) f z.2 - f z.2‖)
      (𝓝 (0, x)) (𝓝 0) := by
    simpa only [hzero, sub_self, norm_zero] using hd.tendsto
  exact (tendsto_order.mp ht).2 ε hε

/-- A joint extension of the determinant action at time zero, fixed-time `C₀`
preservation and the source's uniform compact-return estimate imply Lemma 4.3. -/
theorem isFeller_of_joint_zero_continuity_and_uniform_escape
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (P : MarkovSemigroup X) (hmaps : ∀ t, MapsC0 (P.kernel t))
    (hjoint : ∀ f : C₀(X, ℝ), ∀ x, ContinuousAt
      (fun z : Time × X => kernelAction (P.kernel z.1) f z.2) (0, x))
    (hescape : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ L : Set X, IsCompact L ∧
        ∀ᶠ t in 𝓝 (0 : Time), ∀ x ∉ L, (P.kernel t x).real K < ε) : IsFeller P :=
  isFeller_of_compact_uniform_and_uniform_escape P hmaps
    (fun f => compact_uniform_zero_of_joint_action_continuity P f (hjoint f)) hescape

/-- Strict differentiability gives the simultaneous two-node divided-difference limit.
This is stronger than holding one of the colliding coordinates fixed. -/
theorem tendsto_slope_pair_of_hasStrictDerivAt {n : ℕ}
    (f : ℝ → Fin n → ℝ) (f' : Fin n → ℝ) (u : ℝ) (hf : HasStrictDerivAt f f' u) :
    Tendsto (fun z : ℝ × ℝ => slope f z.1 z.2)
      (𝓝[{z : ℝ × ℝ | z.1 ≠ z.2}] (u, u)) (𝓝 f') := by
  have ho := (hasDerivAtFilter_iff_isLittleO.mp hf).tendsto_inv_smul_nhds_zero
  have ht := ho.mono_left (nhdsWithin_le_nhds :
    𝓝[{z : ℝ × ℝ | z.1 ≠ z.2}] (u, u) ≤ 𝓝 (u, u))
  have heq : (fun z : ℝ × ℝ => (z.1 - z.2)⁻¹ •
      (f z.1 - f z.2 - (z.1 - z.2) • f')) =ᶠ[𝓝[{z : ℝ × ℝ | z.1 ≠ z.2}] (u, u)]
        (fun z => slope f z.1 z.2 - f') := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [smul_sub, inv_smul_smul₀ (sub_ne_zero.mpr hz)]
    rw [← slope_def_module, slope_comm f z.2 z.1]
  exact tendsto_sub_nhds_zero_iff.mp (ht.congr' heq)

/-- The simultaneous simple-pair confluent determinant in arbitrary dimension.
The untouched rows are arbitrary; C¹ scalar rows supply the strict derivative input. -/
theorem tendsto_det_div_gap_of_hasStrictDerivAt {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → Fin n → ℝ)
    (f' : Fin n → ℝ) (u : ℝ) (r q : Fin n) (hrq : r ≠ q)
    (hf : HasStrictDerivAt f f' u) :
    Tendsto (fun z : ℝ × ℝ => ((M.updateRow r (f z.1)).updateRow q (f z.2)).det / (z.2 - z.1))
      (𝓝[{z : ℝ × ℝ | z.1 ≠ z.2}] (u, u))
      (𝓝 (((M.updateRow r (f u)).updateRow q f').det)) := by
  have hdet : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      ((M.updateRow r z.1).updateRow q z.2).det) :=
    ((continuous_const.matrix_updateRow r continuous_fst).matrix_updateRow q continuous_snd).matrix_det
  have hv : Tendsto (fun z : ℝ × ℝ => f z.1)
      (𝓝[{z : ℝ × ℝ | z.1 ≠ z.2}] (u, u)) (𝓝 (f u)) :=
    hf.hasDerivAt.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have ht := (hdet.tendsto (f u, f')).comp
    (hv.prodMk_nhds (tendsto_slope_pair_of_hasStrictDerivAt f f' u hf))
  apply ht.congr'
  filter_upwards [] with z
  exact det_updateRow_slope (M.updateRow r (f z.1)) f z.1 z.2 r q hrq (by simp)

/-- The Vandermonde with one specified collision factor removed. -/
noncomputable def pairReducedVandermonde {n : ℕ} (x : Fin n → ℝ) (r q : Fin n) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
    if i = r ∧ j = q then 1 else x j - x i

lemma vandermonde_eq_gap_mul_pairReduced {n : ℕ} (x : Fin n → ℝ)
    (r q : Fin n) (hrq : r < q) :
    vandermonde x = (x q - x r) * pairReducedVandermonde x r q := by
  classical
  have hs (i : Fin n) :
      (∏ j ∈ Finset.univ.filter (i < ·), if i = r ∧ j = q then x j - x i else 1) =
        if i = r then x q - x r else 1 := by
    by_cases hi : i = r
    · subst i
      simp [Finset.mem_filter, hrq]
    · simp [hi]
  have hf (i j : Fin n) :
      x j - x i = (if i = r ∧ j = q then x j - x i else 1) *
        (if i = r ∧ j = q then 1 else x j - x i) := by
    split_ifs <;> simp
  calc
    vandermonde x = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        (if i = r ∧ j = q then x j - x i else 1) *
          (if i = r ∧ j = q then 1 else x j - x i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact Finset.prod_congr rfl (fun j _ => hf i j)
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib]
      simp_rw [hs]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rfl

lemma continuous_pairReducedVandermonde {n : ℕ} (r q : Fin n) :
    Continuous (fun x : Fin n → ℝ => pairReducedVandermonde x r q) := by
  classical
  unfold pairReducedVandermonde
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  by_cases h : i = r ∧ j = q
  · simp only [h]
    exact continuous_const
  · simp only [h, ite_false]
    exact (continuous_apply j).sub (continuous_apply i)

noncomputable def pairNodes {n : ℕ} (x : Fin n → ℝ) (r q : Fin n) (u v : ℝ) : Fin n → ℝ :=
  Function.update (Function.update x r u) q v

noncomputable def scalarRowEvaluation {n : ℕ} (f : ℝ → Fin n → ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i => f (x i)

lemma scalarRowEvaluation_pairNodes {n : ℕ} (f : ℝ → Fin n → ℝ)
    (x : Fin n → ℝ) (r q : Fin n) (u v : ℝ) :
    scalarRowEvaluation f (pairNodes x r q u v) =
      ((scalarRowEvaluation f x).updateRow r (f u)).updateRow q (f v) := by
  classical
  ext i j
  by_cases hiq : i = q
  · subst i
    simp [scalarRowEvaluation, pairNodes]
  · by_cases hir : i = r
    · subst i
      simp [scalarRowEvaluation, pairNodes, hiq]
    · simp [scalarRowEvaluation, pairNodes, hiq, hir]

/-- The full Vandermonde quotient has the expected boundary limit at every simple
collision, in every level. The nonzero reduced Vandermonde excludes all other
collisions; both colliding coordinates move simultaneously. -/
theorem tendsto_normalized_det_simple_collision {n : ℕ}
    (f : ℝ → Fin n → ℝ) (f' : Fin n → ℝ) (x : Fin n → ℝ)
    (r q : Fin n) (hrq : r < q) (c : ℝ) (hxr : x r = c) (hxq : x q = c)
    (hred : pairReducedVandermonde x r q ≠ 0) (hf : HasStrictDerivAt f f' c) :
    Tendsto (fun z : ℝ × ℝ =>
      (scalarRowEvaluation f (pairNodes x r q z.1 z.2)).det /
        vandermonde (pairNodes x r q z.1 z.2))
      (𝓝[{z : ℝ × ℝ | z.1 ≠ z.2}] (c, c))
      (𝓝 (((scalarRowEvaluation f x).updateRow q f').det / pairReducedVandermonde x r q)) := by
  classical
  have hnodes : Continuous (fun z : ℝ × ℝ => pairNodes x r q z.1 z.2) := by
    unfold pairNodes
    exact ((continuous_const : Continuous (fun _ : ℝ × ℝ => x)).update r continuous_fst).update q continuous_snd
  have hbase : pairNodes x r q c c = x := by
    change Function.update (Function.update x r c) q c = x
    calc
      _ = Function.update (Function.update x r (x r)) q (x q) := by rw [hxr, hxq]
      _ = x := by simp
  have hrlim : Tendsto (fun z : ℝ × ℝ => pairReducedVandermonde (pairNodes x r q z.1 z.2) r q)
      (𝓝[{z : ℝ × ℝ | z.1 ≠ z.2}] (c, c)) (𝓝 (pairReducedVandermonde x r q)) := by
    have hcont := (continuous_pairReducedVandermonde r q).comp hnodes
    simpa only [Function.comp_def, hbase] using (hcont.tendsto (c, c)).mono_left nhdsWithin_le_nhds
  have hdlim := tendsto_det_div_gap_of_hasStrictDerivAt (scalarRowEvaluation f x)
    f f' c r q hrq.ne hf
  have hrow : (scalarRowEvaluation f x).updateRow r (f c) = scalarRowEvaluation f x := by
    rw [← hxr]
    exact Matrix.updateRow_eq_self _ _
  rw [hrow] at hdlim
  have ht := hdlim.div hrlim hred
  apply ht.congr'
  filter_upwards [] with z
  rw [scalarRowEvaluation_pairNodes, vandermonde_eq_gap_mul_pairReduced _ r q hrq]
  have hq : pairNodes x r q z.1 z.2 q = z.2 := by simp [pairNodes]
  have hr : pairNodes x r q z.1 z.2 r = z.1 := by simp [pairNodes, hrq.ne]
  rw [hq, hr, div_mul_eq_div_div]
  rfl

end HuaPickrell
