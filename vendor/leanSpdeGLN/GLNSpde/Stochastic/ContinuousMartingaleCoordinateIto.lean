import GLNSpde.Stochastic.ContinuousMartingaleVectorItoProcess

/-! Scalar C² observations of individual coordinates, with their exact
mixed compensator when the two coordinates share a vector process. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal Interval

namespace GLNSpde

open LaguerreGeneral.Internal

local notation "Time" => ℝ≥0

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Apply a scalar function to one coordinate of a finite vector. -/
def coordinateObservation (i : ι) (f : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  f (x i)

private abbrev coordinateProjection (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

omit [DecidableEq ι] in
theorem contDiff_coordinateObservation (i : ι) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (coordinateObservation i f) :=
  hf.comp (coordinateProjection i).contDiff

omit [DecidableEq ι] in
private theorem hasFDerivAt_coordinateObservation (i : ι) {f : ℝ → ℝ} {x : ι → ℝ}
    (hf : DifferentiableAt ℝ f (x i)) :
    HasFDerivAt (coordinateObservation i f) (deriv f (x i) • coordinateProjection i) x :=
  hf.hasDerivAt.comp_hasFDerivAt x (coordinateProjection i).hasFDerivAt

theorem vectorPartial_coordinateObservation (i j : ι) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ι → ℝ) :
    vectorPartial (coordinateObservation i f) j x =
      if j = i then deriv f (x i) else 0 := by
  rw [vectorPartial, (hasFDerivAt_coordinateObservation i
    ((hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) (x i))).fderiv]
  change deriv f (x i) * (Pi.single j (1 : ℝ) : ι → ℝ) i = _
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem vectorSecondPartial_coordinateObservation (i j k : ι) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ι → ℝ) :
    vectorSecondPartial (coordinateObservation i f) j k x =
      if j = i ∧ k = i then deriv (deriv f) (x i) else 0 := by
  let L := coordinateProjection i
  have he : fderiv ℝ (coordinateObservation i f) = fun y => deriv f (y i) • L :=
    funext fun y => (hasFDerivAt_coordinateObservation i
      ((hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) (y i))).fderiv
  have hD := (hasFDerivAt_coordinateObservation i (hf.differentiable_deriv_two (x i))).smul_const L
  change HasFDerivAt (fun y => deriv f (y i) • L)
    ((deriv (deriv f) (x i) • L).smulRight L) x at hD
  rw [vectorSecondPartial, he, hD.fderiv, ContinuousLinearMap.smulRight_apply]
  change (deriv (deriv f) (x i) * (Pi.single j (1 : ℝ) : ι → ℝ) i) *
    (Pi.single k (1 : ℝ) : ι → ℝ) i = _
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk]
  · simp [hj]

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {F : Filtration Time mΩ} {X : Time → Ω → ι → ℝ}

/-- The drift-compensated increment of a scalar observation of
one coordinate. -/
def coordinateItoResidual (D : BoundedContinuousSemimartingale F P X)
    (i : ι) (f : ℝ → ℝ) (t : Time) (p : Ω) : ℝ :=
  f (X t p i) - f (X 0 p i) -
    ((∫ r in (0 : ℝ)..(t : ℝ), deriv f (X r.toNNReal p i) * D.drift i r p) +
      (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ),
        deriv (deriv f) (X r.toNNReal p i) * D.covariance i i r p)

/-- The integrated mixed bracket of scalar observations of two
coordinates of the same vector process. -/
def coordinateItoMixedBracket (D : BoundedContinuousSemimartingale F P X)
    (i j : ι) (f g : ℝ → ℝ) (t : Time) (p : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ),
    (deriv f (X r.toNNReal p i) * deriv g (X r.toNNReal p j)) * D.covariance i j r p

theorem vectorItoResidual_coordinateObservation (D : BoundedContinuousSemimartingale F P X)
    (i : ι) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    vectorItoResidual D (coordinateObservation i f) = coordinateItoResidual D i f := by
  funext t p
  have h₁ :
      (∑ j, ∫ r in (0 : ℝ)..(t : ℝ),
        vectorPartial (coordinateObservation i f) j (X r.toNNReal p) * D.drift j r p) =
      ∫ r in (0 : ℝ)..(t : ℝ), deriv f (X r.toNNReal p i) * D.drift i r p := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [vectorPartial_coordinateObservation, hf, ite_true, eq_self]
    · intro j _ hji
      simp [vectorPartial_coordinateObservation i j hf, hji]
  have h₂ :
      (∑ j, ∑ k, ∫ r in (0 : ℝ)..(t : ℝ),
        vectorSecondPartial (coordinateObservation i f) j k (X r.toNNReal p) * D.covariance j k r p) =
      ∫ r in (0 : ℝ)..(t : ℝ), deriv (deriv f) (X r.toNNReal p i) * D.covariance i i r p := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [vectorSecondPartial_coordinateObservation i i i hf]
      · intro k _ hki
        simp [vectorSecondPartial_coordinateObservation i i k hf, hki]
    · intro j _ hji
      simp [vectorSecondPartial_coordinateObservation i j _ hf, hji]
  simp only [vectorItoResidual, coordinateItoResidual, vectorItoDrift,
    coordinateObservation, h₁, h₂]

theorem vectorItoMixedBracket_coordinateObservation (D : BoundedContinuousSemimartingale F P X)
    (i j : ι) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    vectorItoMixedBracket D (coordinateObservation i f) (coordinateObservation j g) =
      coordinateItoMixedBracket D i j f g := by
  funext t p
  unfold vectorItoMixedBracket coordinateItoMixedBracket
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [vectorPartial_coordinateObservation i i hf, vectorPartial_coordinateObservation j j hg]
    · intro k _ hkj
      simp [vectorPartial_coordinateObservation j k hg, hkj]
  · intro k _ hki
    simp [vectorPartial_coordinateObservation i k hf, hki]

private theorem coordinateObservation_partial_bound (i : ι) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ≥0} (hC : ∀ x, ‖deriv f x‖ ≤ (C : ℝ)) :
    ∀ j x, ‖vectorPartial (coordinateObservation i f) j x‖ ≤ (C : ℝ) := by
  intro j x
  rw [vectorPartial_coordinateObservation i j hf]
  split_ifs
  · exact hC _
  · rw [norm_zero]
    exact C.coe_nonneg

private theorem coordinateObservation_secondPartial_bound (i : ι) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ≥0} (hC : ∀ x, ‖deriv (deriv f) x‖ ≤ (C : ℝ)) :
    ∀ j k x, ‖vectorSecondPartial (coordinateObservation i f) j k x‖ ≤ (C : ℝ) := by
  intro j k x
  rw [vectorSecondPartial_coordinateObservation i j k hf]
  split_ifs
  · exact hC _
  · rw [norm_zero]
    exact C.coe_nonneg

variable [IsProbabilityMeasure P]

/-- The scalar Itô residual is a martingale in the original filtration. -/
theorem martingale_coordinateItoResidual (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hDa : ∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p))
    (i : ι) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (hC₁ : ∀ x, ‖deriv f x‖ ≤ (C₁ : ℝ))
    (hC₂ : ∀ x, ‖deriv (deriv f) x‖ ≤ (C₂ : ℝ)) :
    Martingale (coordinateItoResidual D i f) F P := by
  rw [← vectorItoResidual_coordinateObservation D i hf]
  exact martingale_vectorItoResidual D hXa hXc hDa _ (contDiff_coordinateObservation i hf) C₁ C₂
    (coordinateObservation_partial_bound i hf hC₁) (coordinateObservation_secondPartial_bound i hf hC₂)

/-- The corresponding exact mixed product is compensated by the product
of the two scalar derivatives times the original mixed covariance. -/
theorem martingale_coordinateItoResidual_product_compensated
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hDa : ∀ i, StronglyAdapted F (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.drift i r p))
    (i j : ι) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (Cf₁ Cf₂ Cg₁ Cg₂ : ℝ≥0)
    (hf₁ : ∀ x, ‖deriv f x‖ ≤ (Cf₁ : ℝ))
    (hf₂ : ∀ x, ‖deriv (deriv f) x‖ ≤ (Cf₂ : ℝ))
    (hg₁ : ∀ x, ‖deriv g x‖ ≤ (Cg₁ : ℝ))
    (hg₂ : ∀ x, ‖deriv (deriv g) x‖ ≤ (Cg₂ : ℝ)) :
    Martingale (fun t p => coordinateItoResidual D i f t p * coordinateItoResidual D j g t p -
      coordinateItoMixedBracket D i j f g t p) F P := by
  rw [← vectorItoResidual_coordinateObservation D i hf, ← vectorItoResidual_coordinateObservation D j hg,
    ← vectorItoMixedBracket_coordinateObservation D i j hf hg]
  exact martingale_vectorItoResidual_product_compensated D hXa hXc hDa _ _
    (contDiff_coordinateObservation i hf) (contDiff_coordinateObservation j hg)
    Cf₁ Cf₂ Cg₁ Cg₂
    (coordinateObservation_partial_bound i hf hf₁) (coordinateObservation_secondPartial_bound i hf hf₂)
    (coordinateObservation_partial_bound j hg hg₁) (coordinateObservation_secondPartial_bound j hg hg₂)

end GLNSpde
