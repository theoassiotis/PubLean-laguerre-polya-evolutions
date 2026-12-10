import ISDE.Approximation.WeakDeterminant
import ISDE.Approximation.TensorIntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Identification of the weak determinant with its ordinary density
pairing in the smooth compactly supported case. This verifies the
permutation of derivative orders in the distributional expansion. -/

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal LineDeriv SchwartzMap Topology

namespace ISDE.Approximation

/-- The product of the scalar densities represents the finite product law. -/
theorem pi_withDensity_of_nonneg {K : ℕ}
    (f : Fin K → ℝ → ℝ) (hI : ∀ i, Integrable (f i))
    (hpos : ∀ i y, 0 ≤ f i y) :
    Measure.pi (fun i => volume.withDensity (fun y => ENNReal.ofReal (f i y))) =
      volume.withDensity (fun x : Fin K → ℝ => ENNReal.ofReal (∏ i, f i (x i))) := by
  letI (i : Fin K) : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (f i y))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hI i) (Eventually.of_forall (hpos i))]
        exact ENNReal.ofReal_lt_top⟩
  apply Measure.pi_eq
  intro s hs
  have hi : ∀ i, Integrable (f i) (volume.restrict (s i)) := fun i => (hI i).integrableOn
  have hp : Integrable (fun x : Fin K → ℝ => ∏ i, f i (x i))
      (Measure.pi fun i => volume.restrict (s i)) := Integrable.fintype_prod hi
  have hps : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hps]
  simp_rw [withDensity_apply _ (hs _)]
  rw [volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hp
      (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hpos i (x i)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hpos i)]
  apply Finset.prod_congr rfl
  intro i _
  exact ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hpos i))

private theorem hasCompactSupport_tensor {K : ℕ} (p : Fin K → 𝓢(ℝ, ℝ))
    (hp : ∀ i, HasCompactSupport (p i : ℝ → ℝ)) :
    HasCompactSupport (fun x : Fin K → ℝ => ∏ i, p i (x i)) := by
  let B : Set (Fin K → ℝ) := univ.pi fun i => tsupport (p i : ℝ → ℝ)
  have hB : IsCompact B := isCompact_univ_pi hp
  classical
  refine HasCompactSupport.intro' hB hB.isClosed fun x hx => ?_
  have he : ∃ i, x i ∉ tsupport (p i : ℝ → ℝ) := by
    simpa [B, Set.mem_univ_pi] using hx
  obtain ⟨i, hi⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

private noncomputable def tensorSchwartz {K : ℕ} (p : Fin K → 𝓢(ℝ, ℝ))
    (hp : ∀ i, HasCompactSupport (p i : ℝ → ℝ)) : 𝓢(Fin K → ℝ, ℝ) :=
  (hasCompactSupport_tensor p hp).toSchwartzMap
    (contDiff_prod fun i _ => (p i).smooth'.comp (contDiff_apply ℝ _ i))

private theorem tensorSchwartz_apply {K : ℕ} (p : Fin K → 𝓢(ℝ, ℝ))
    (hp : ∀ i, HasCompactSupport (p i : ℝ → ℝ)) (x : Fin K → ℝ) :
    tensorSchwartz p hp x = ∏ i, p i (x i) := rfl

private theorem lineDeriv_tensor_apply {K : ℕ} (p : Fin K → 𝓢(ℝ, ℝ))
    (hp : ∀ i, HasCompactSupport (p i : ℝ → ℝ))
    (j : Fin K) (x : Fin K → ℝ) :
    (∂_{Pi.single (M := fun _ : Fin K => ℝ) j (1 : ℝ)} (tensorSchwartz p hp)
      : 𝓢(Fin K → ℝ, ℝ)) x =
      ∏ i, (Function.update p j (∂_{(1 : ℝ)} (p j) : 𝓢(ℝ, ℝ))) i (x i) := by
  classical
  have hf (i : Fin K) : DifferentiableAt ℝ (fun y : Fin K → ℝ => p i (y i)) x := by
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).differentiableAt
      (x := x)
    exact (p i).differentiable.differentiableAt.comp x hproj
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun y : Fin K → ℝ => ∏ i, p i (y i)) x (Pi.single j (1 : ℝ)) = _
  rw [fderiv_finsetProd (fun i _ => hf i), ContinuousLinearMap.sum_apply]
  have hd (i : Fin K) :
      fderiv ℝ (fun y : Fin K → ℝ => p i (y i)) x (Pi.single j (1 : ℝ)) =
        if i = j then (∂_{(1 : ℝ)} (p j)) (x j) else 0 := by
    let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i
    change fderiv ℝ ((p i : ℝ → ℝ) ∘ π) x
      (Pi.single j (1 : ℝ)) = _
    rw [fderiv_comp _ (p i).differentiable.differentiableAt
      π.differentiableAt, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearMap.fderiv, π, ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases hi : i = j
    · subst i
      simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    · simp [hi]
  simp_rw [ContinuousLinearMap.smul_apply, smul_eq_mul, hd]
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp),
    if_pos rfl, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j),
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The ordinary derivative of order `n` of a scalar Schwartz function. -/
noncomputable def scalarDerivative (n : ℕ) (p : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  applyDirections (List.replicate n (1 : ℝ)) p

private theorem apply_basisDirections_tensor {K : ℕ} (L : List (Fin K))
    (p : Fin K → 𝓢(ℝ, ℝ)) (hp : ∀ i, HasCompactSupport (p i : ℝ → ℝ))
    (x : Fin K → ℝ) :
    applyDirections (L.map fun i => Pi.single i (1 : ℝ)) (tensorSchwartz p hp) x =
      ∏ i, scalarDerivative (L.count i) (p i) (x i) := by
  induction L generalizing x with
  | nil => simp [scalarDerivative, tensorSchwartz_apply]
  | cons j L ih =>
    classical
    let q (i : Fin K) := scalarDerivative (L.count i) (p i)
    have hq (i : Fin K) : HasCompactSupport (q i : ℝ → ℝ) :=
      (hp i).of_isClosed_subset isClosed_closure (tsupport_applyDirections_subset _ _)
    have hq' :
        applyDirections (L.map fun i => Pi.single i (1 : ℝ)) (tensorSchwartz p hp) =
          tensorSchwartz q hq := by
      ext y
      rw [ih, tensorSchwartz_apply]
    rw [List.map_cons, applyDirections_cons, hq', lineDeriv_tensor_apply]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hij : i = j
    · subst i
      simp [q, scalarDerivative, List.count_cons, List.replicate_succ, Nat.add_comm]
    · simp [q, scalarDerivative, List.count_cons, Function.update_of_ne hij, hij, Ne.symm hij]

private def determinantIndices {K : ℕ} (σ : Equiv.Perm (Fin K)) : List (Fin K) :=
  (List.ofFn (fun i : Fin K => i)).flatMap fun i => List.replicate i.val (σ i)

private theorem map_determinantIndices {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    (determinantIndices σ).map (fun j => Pi.single j (1 : ℝ)) = determinantDirections σ := by
  simp [determinantIndices, determinantDirections, List.map_flatMap, List.map_replicate]

private theorem count_determinantIndices {K : ℕ} (σ : Equiv.Perm (Fin K)) (j : Fin K) :
    (determinantIndices σ).count j = (σ.symm j).val := by
  classical
  rw [determinantIndices, List.count_flatMap]
  simp only [List.count_replicate, List.map_ofFn, List.sum_ofFn, Function.comp_apply, beq_iff_eq]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    have he : σ i ≠ j := fun e => hi (σ.eq_symm_apply.mpr e)
    simp [he]
  · simp

/-- Expand the ordinary compact smooth density determinant and transfer
the derivatives to the test. This is the normalized weak formula in the
case where all input laws have smooth compactly supported densities. -/
theorem integral_densityDeterminant_eq_weakSplineDeterminant {K : ℕ}
    (p : Fin K → 𝓢(ℝ, ℝ)) (hp : ∀ i, HasCompactSupport (p i : ℝ → ℝ))
    (hnn : ∀ i x, 0 ≤ p i x) (h : 𝓢(Fin K → ℝ, ℝ)) :
    fullDeterminantPrefactor K *
        (∫ y, (Matrix.of (fun i j => scalarDerivative i.val (p i) (y j))
          : Matrix (Fin K) (Fin K) ℝ).det * h y) =
      weakSplineDeterminant (fun i => volume.withDensity (fun x => ENNReal.ofReal (p i x))) h := by
  classical
  let A (y : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of (fun i j => scalarDerivative i.val (p i) (y j))
  let H (σ : Equiv.Perm (Fin K)) :=
    tensorSchwartz (p ∘ σ.symm) (fun i => hp (σ.symm i))
  let X (σ : Equiv.Perm (Fin K)) := applyDirections (determinantDirections σ) (H σ)
  have hX (σ : Equiv.Perm (Fin K)) (y : Fin K → ℝ) :
      X σ y = ∏ i, scalarDerivative i.val (p i) (y (σ i)) := by
    rw [show X σ = applyDirections (determinantDirections σ) (H σ) from rfl,
      ← map_determinantIndices]
    dsimp only [H]
    rw [apply_basisDirections_tensor]
    simp_rw [count_determinantIndices]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      Equiv.prod_comp σ.symm (fun i => scalarDerivative i.val (p i) (y (σ i)))
  have hA (y : Fin K → ℝ) : (A y).det =
      ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℝ) * X σ y := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    rw [hX]
    rfl
  have hIBP (σ : Equiv.Perm (Fin K)) :
      (∫ y, X σ y * h y) =
        (-1 : ℝ) ^ (K * (K - 1) / 2) *
          ∫ y, applyDirections (determinantDirections σ).reverse h y
            ∂Measure.pi (fun i => volume.withDensity (fun x => ENNReal.ofReal (p (σ.symm i) x))) := by
    rw [show X σ = applyDirections (determinantDirections σ) (H σ) from rfl,
      integral_applyDirections_mul volume, determinantDirections_length]
    congr 1
    rw [pi_withDensity_of_nonneg (fun i x => p (σ.symm i) x)
      (fun i => (p (σ.symm i)).integrable) (fun i => hnn (σ.symm i)),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with y
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hnn (σ.symm i) (y i)),
      smul_eq_mul]
    rfl
  change fullDeterminantPrefactor K * (∫ y, (A y).det * h y) = _
  simp_rw [hA, Finset.sum_mul]
  rw [integral_finsetSum _ (fun σ _ => ?_)]
  · simp_rw [mul_assoc, integral_const_mul, hIBP, weakSplineDeterminant]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    let J := ∫ y, applyDirections (determinantDirections σ).reverse h y
      ∂Measure.pi (fun i => volume.withDensity (fun x => ENNReal.ofReal (p (σ.symm i) x)))
    change fullDeterminantPrefactor K * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((-1) ^ (K * (K - 1) / 2) * J)) =
      fullDeterminantPrefactor K * (-1) ^ (K * (K - 1) / 2) * (((Equiv.Perm.sign σ : ℤ) : ℝ) * J)
    ring
  · exact ((X σ).integrable.bdd_mul h.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall (SchwartzMap.norm_le_seminorm (𝕜 := ℝ) h))).const_mul _ |>.congr
        (Eventually.of_forall fun _ => by ring)

theorem scalarDerivative_eq_iteratedDeriv (k : ℕ) (p : 𝓢(ℝ, ℝ)) :
    (scalarDerivative k p : ℝ → ℝ) = iteratedDeriv k p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [iteratedDeriv_succ, ← ih]
    change (∂_{(1 : ℝ)} (scalarDerivative k p)) x = deriv (scalarDerivative k p) x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]

private theorem integral_pi_withDensity_of_nonneg {K : ℕ}
    (p : Fin K → ℝ → ℝ) (hp : ∀ i, Measurable (p i))
    (hi : ∀ i, Integrable (p i)) (hpos : ∀ i x, 0 ≤ p i x)
    (g : (Fin K → ℝ) → ℝ) :
    (∫ y, g y ∂Measure.pi (fun i => volume.withDensity (fun x => ENNReal.ofReal (p i x)))) =
      ∫ y, (∏ i, p i (y i)) * g y := by
  have hm : Measurable (fun x : Fin K → ℝ => ENNReal.ofReal (∏ i, p i (x i))) :=
    (Finset.measurable_fun_prod _ fun i _ => (hp i).comp
      (measurable_pi_apply i)).ennreal_ofReal
  rw [pi_withDensity_of_nonneg p hi hpos, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hpos i (y i)), smul_eq_mul]

private theorem integral_pi_withDensity_of_ae_nonneg {K : ℕ}
    (p : Fin K → ℝ → ℝ) (hp : ∀ i, Measurable (p i))
    (hi : ∀ i, Integrable (p i)) (hpos : ∀ i, 0 ≤ᵐ[volume] p i)
    (g : (Fin K → ℝ) → ℝ) :
    (∫ y, g y ∂Measure.pi (fun i => volume.withDensity (fun x => ENNReal.ofReal (p i x)))) =
      ∫ y, (∏ i, p i (y i)) * g y := by
  let q (i : Fin K) (x : ℝ) := max (p i x) 0
  have he (i : Fin K) : p i =ᵐ[volume] q i :=
    (hpos i).mono fun x hx => (max_eq_left hx).symm
  have hq (i : Fin K) : Measurable (q i) := (hp i).max measurable_const
  have hI (i : Fin K) : Integrable (q i) := (hi i).congr (he i)
  have hD : (fun i => volume.withDensity (fun x => ENNReal.ofReal (p i x))) =
      (fun i => volume.withDensity (fun x => ENNReal.ofReal (q i x))) :=
    funext fun i => withDensity_congr_ae ((he i).mono fun x hx => congrArg ENNReal.ofReal hx)
  rw [hD, integral_pi_withDensity_of_nonneg q hq hI (fun i x => le_max_right _ _)]
  have hP := Measure.ae_eq_pi (μ := fun _ : Fin K => (volume : Measure ℝ)) he
  rw [← volume_pi] at hP
  apply integral_congr_ae
  filter_upwards [hP] with y hy
  change (∏ i, q i (y i)) * g y = (∏ i, p i (y i)) * g y
  rw [Finset.prod_congr rfl fun i _ => (congrFun hy i).symm]

/-- Pass a determinant of integrable scalar weak derivatives to the
normalized weak pairing. The required identities are only one-dimensional. -/
theorem integral_densityDeterminant_eq_weakSplineDeterminant_of_by_parts {K : ℕ}
    (p : Fin K → ℕ → ℝ → ℝ) (hI : ∀ i r, r ≤ i.val → Integrable (p i r))
    (hm : ∀ i, Measurable (p i 0)) (hp : ∀ i, 0 ≤ᵐ[volume] p i 0)
    (hpair : ∀ i r, r < i.val → ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, p i (r+1) x * f x) = -(∫ x, p i r x * deriv f x))
    (h : 𝓢(Fin K → ℝ, ℝ)) (hh : HasCompactSupport (h : (Fin K → ℝ) → ℝ)) :
    fullDeterminantPrefactor K *
        (∫ y, (Matrix.of (fun i j => p i i.val (y j)) : Matrix (Fin K) (Fin K) ℝ).det * h y) =
      weakSplineDeterminant (fun i => volume.withDensity (fun x => ENNReal.ofReal (p i 0 x))) h := by
  let A (y : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun i j => p i i.val (y j))
  let X (σ : Equiv.Perm (Fin K)) (y : Fin K → ℝ) : ℝ :=
    ∏ i, p (σ.symm i) (σ.symm i).val (y i)
  have hA (y : Fin K → ℝ) : (A y).det =
      ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℝ) * X σ y := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    simpa only [A, X, Matrix.transpose_apply, Matrix.of_apply, Equiv.apply_symm_apply] using
      (Equiv.prod_comp σ.symm (fun i => p i i.val (y (σ i)))).symm
  have hIBP (σ : Equiv.Perm (Fin K)) :
      (∫ y, X σ y * h y) =
        (-1 : ℝ)^(K*(K-1)/2) *
          ∫ y, applyDirections (determinantDirections σ).reverse h y
            ∂Measure.pi (fun i => volume.withDensity (fun x => ENNReal.ofReal (p (σ.symm i) 0 x))) := by
    have hL (i : Fin K) : (determinantIndices σ).count i ≤ (σ.symm i).val :=
      (count_determinantIndices σ i).le
    have hlen : (determinantIndices σ).length = K*(K-1)/2 := by
      rw [← List.length_map (f := fun j => Pi.single (M := fun _ => ℝ) j (1 : ℝ)),
        map_determinantIndices, determinantDirections_length]
    have he := integral_tensor_by_parts_list (p ∘ σ.symm) (fun i => (σ.symm i).val)
      (fun i => hI (σ.symm i)) (fun i => hpair (σ.symm i)) (determinantIndices σ) hL h hh
    simp only [Function.comp_apply, count_determinantIndices, hlen, map_determinantIndices] at he
    rw [integral_pi_withDensity_of_ae_nonneg _ (fun i => hm (σ.symm i))
      (fun i => hI (σ.symm i) 0 (Nat.zero_le _)) (fun i => hp (σ.symm i))]
    exact he
  change fullDeterminantPrefactor K * (∫ y, (A y).det * h y) = _
  simp_rw [hA, Finset.sum_mul]
  rw [integral_finsetSum _ (fun σ _ => ?_)]
  · simp_rw [mul_assoc, integral_const_mul, hIBP, weakSplineDeterminant]
    simp only [Finset.mul_sum, Function.comp_def]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  · exact ((integrable_tensor_mul (fun i => hI (σ.symm i) (σ.symm i).val le_rfl) h).const_mul _).congr
      (Eventually.of_forall fun y => by simp only [X]; ring)

/-- The density-to-weak bridge for smooth integrable scalar densities.
Only the test needs compact support, so this applies to Gaussian smoothing
in Proposition 2.38 without a support condition on the smoothed laws. -/
theorem integral_smoothDensityDeterminant_eq_weakSplineDeterminant {K : ℕ}
    (p : Fin K → ℝ → ℝ) (hp : ∀ i, ContDiff ℝ ∞ (p i))
    (hi : ∀ i, Integrable (p i)) (hpos : ∀ i x, 0 ≤ p i x)
    (h : 𝓢(Fin K → ℝ, ℝ)) (hh : HasCompactSupport (h : (Fin K → ℝ) → ℝ)) :
    fullDeterminantPrefactor K *
        (∫ y, (Matrix.of (fun i j => iteratedDeriv i.val (p i) (y j))
          : Matrix (Fin K) (Fin K) ℝ).det * h y) =
      weakSplineDeterminant (fun i => volume.withDensity (fun x => ENNReal.ofReal (p i x))) h := by
  obtain ⟨R, hR⟩ := hh.isBounded.subset_closedBall (0 : Fin K → ℝ)
  let r := max R 0 + 1
  let φ : ContDiffBump (0 : ℝ) := ⟨r, r + 1, by dsimp [r]; positivity, by linarith⟩
  let q (i : Fin K) : ℝ → ℝ := fun x => φ x * p i x
  have hqs (i : Fin K) : HasCompactSupport (q i) := φ.hasCompactSupport.mul_right
  have hqd (i : Fin K) : ContDiff ℝ ∞ (q i) := φ.contDiff.mul (hp i)
  let Q (i : Fin K) : 𝓢(ℝ, ℝ) := (hqs i).toSchwartzMap (hqd i)
  have hq (i j : Fin K) {y : Fin K → ℝ} (hy : y ∈ tsupport (h : (Fin K → ℝ) → ℝ)) :
      q i =ᶠ[𝓝 (y j)] p i := by
    have hyR : ‖y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hy
    have hjR : ‖y j‖ ≤ R := (norm_le_pi_norm y j).trans hyR
    have hyb : y j ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖y j‖ < r
      exact hjR.trans_lt (lt_add_of_le_of_pos (le_max_left R 0) one_pos)
    filter_upwards [Metric.isOpen_ball.mem_nhds hyb] with x hx
    have hφ : φ x = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [q, hφ]
  have hD :
      (fun y => (Matrix.of (fun i j => iteratedDeriv i.val (p i) (y j))
        : Matrix (Fin K) (Fin K) ℝ).det * h y) =
      fun y => (Matrix.of (fun i j => scalarDerivative i.val (Q i) (y j))
        : Matrix (Fin K) (Fin K) ℝ).det * h y := by
    funext y
    by_cases hy : y ∈ tsupport (h : (Fin K → ℝ) → ℝ)
    · congr 2
      ext i j
      simp only [Matrix.of_apply, scalarDerivative_eq_iteratedDeriv]
      exact ((hq i j hy).iteratedDeriv_eq i.val).symm
    · simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  rw [hD, integral_densityDeterminant_eq_weakSplineDeterminant Q hqs
    (fun i x => mul_nonneg φ.nonneg (hpos i x))]
  unfold weakSplineDeterminant
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  let H := applyDirections (determinantDirections σ).reverse h
  have hH := tsupport_applyDirections_subset (determinantDirections σ).reverse h
  change ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∫ y, H y ∂Measure.pi
      (fun i => volume.withDensity (fun x => ENNReal.ofReal (q (σ.symm i) x)))) =
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∫ y, H y ∂Measure.pi
      (fun i => volume.withDensity (fun x => ENNReal.ofReal (p (σ.symm i) x))))
  rw [integral_pi_withDensity_of_nonneg (fun i => q (σ.symm i)) (fun i => (hqd _).continuous.measurable)
    (fun i => (Q _).integrable) (fun i x => mul_nonneg φ.nonneg (hpos _ x)),
    integral_pi_withDensity_of_nonneg (fun i => p (σ.symm i)) (fun i => (hp _).continuous.measurable)
      (fun i => hi _) (fun i => hpos _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tsupport (H : (Fin K → ℝ) → ℝ)
  · congr 1
    exact Finset.prod_congr rfl fun i _ => (hq (σ.symm i) i (hH hy)).eq_of_nhds
  · simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]

end ISDE.Approximation
