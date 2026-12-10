module

public import MatrixBougerol.CharacteristicIncrementLaw
public import MatrixBougerol.BrownianCharacterizationAssembly
public import GLNSpde.Finite.MatrixGLBrownian

/-! Eventwise finite-vector characteristic functions identify the actual
product Gaussian increment laws and the full Brownian-family interface. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open MatrixBougerol.CharacteristicIncrementLaw MatrixBougerol.BrownianCharacterizationAssembly

namespace GLNSpde
open Draft

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [DecidableEq ι] in
/-- All vector frequencies determine the actual restricted law of each
linear projection, including zero-probability conditioning events. -/
theorem map_restrict_projection_of_vector_characteristic
    (X : Ω → ι → ℝ) (hX : Measurable X) (v : ℝ≥0) (A : Set Ω)
    (hc : ∀ ξ : ι → ℝ,
      (∫ ω in A, Complex.exp (Complex.I * ((∑ i, ξ i * X ω i : ℝ) : ℂ)) ∂P) =
        (P.real A : ℂ) * ((Real.exp (-(v : ℝ) * (∑ i, ξ i ^ 2) / 2) : ℝ) : ℂ))
    (θ : ι → ℝ) :
    (P.restrict A).map (fun ω => ∑ i, θ i * X ω i) =
      P A • gaussianReal 0 (v * (∑ i, θ i ^ 2).toNNReal) := by
  apply map_restrict_eq_smul_gaussianReal
    (fun ω => ∑ i, θ i * X ω i)
    (Finset.measurable_sum Finset.univ (fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hX)))
    (v * (∑ i, θ i ^ 2).toNNReal) A
  intro η
  have h := hc (fun i => η * θ i)
  have hsum (ω : Ω) : (∑ i, (η * θ i) * X ω i) = η * ∑ i, θ i * X ω i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsquares : (∑ i, (η * θ i) ^ 2) = η ^ 2 * ∑ i, θ i ^ 2 := by
    simp only [mul_pow, Finset.mul_sum]
  simp_rw [hsum] at h
  rw [hsquares, Complex.ofReal_exp] at h
  have hvar : ((v * (∑ i, θ i ^ 2).toNNReal : ℝ≥0) : ℝ) = (v : ℝ) * ∑ i, θ i ^ 2 := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hvar]
  have hleft : (fun ω => Complex.exp (((η * ∑ i, θ i * X ω i : ℝ) : ℂ) * Complex.I)) =
      fun ω => Complex.exp (Complex.I * ((η * ∑ i, θ i * X ω i : ℝ) : ℂ)) := by
    funext ω
    rw [mul_comm]
  rw [hleft]
  convert h using 2
  congr 1
  push_cast
  ring

/-- Conditional characteristic identities identify the whole vector
increment law and its independence from the supplied earlier filtration. -/
theorem vectorGaussian_increment_of_characteristic
    (F : Filtration Time mΩ) (W : Time → Ω → ι → ℝ) (hWa : StronglyAdapted F W)
    {s t : Time} (_hst : s ≤ t)
    (hc : ∀ A, MeasurableSet[F s] A → ∀ ξ : ι → ℝ,
      (∫ ω in A, Complex.exp (Complex.I *
        ((∑ i, ξ i * (W t ω i - W s ω i) : ℝ) : ℂ)) ∂P) =
        (P.real A : ℂ) * ((Real.exp (-((t - s : Time) : ℝ) * (∑ i, ξ i ^ 2) / 2) : ℝ) : ℂ)) :
    HasLaw (fun ω => W t ω - W s ω) (Measure.pi (fun _ : ι => gaussianReal 0 (t - s))) P ∧
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P := by
  have hX : Measurable (fun ω => W t ω - W s ω) :=
    (((hWa t).mono (F.le t)).sub ((hWa s).mono (F.le s))).measurable
  apply gaussianLaw_and_indep_of_projection_event_laws (F s) (F.le s)
    (fun ω => W t ω - W s ω) hX (t - s)
  intro ξ A hA
  exact map_restrict_projection_of_vector_characteristic _ hX (t - s) A (hc A hA) ξ

/-- Bundle the supplied everywhere continuous coordinate process. -/
def vectorBrownianPath (W : Time → Ω → ι → ℝ)
    (hc : ∀ ω, Continuous (fun t => W t ω)) (i : ι) (ω : Ω) : Path ℝ :=
  ⟨fun t => W t ω i, (continuous_apply i).comp (hc ω)⟩

/-- Joint conditional characteristic identities produce the actual
independent Brownian paths, with joint future independence from the full
original filtration. -/
theorem isBrownianFamily_of_vector_characteristic
    (F : Filtration Time mΩ) (W : Time → Ω → ι → ℝ)
    (hWa : StronglyAdapted F W) (hWc : ∀ ω, Continuous (fun t => W t ω))
    (hW0 : W 0 =ᵐ[P] 0)
    (hc : ∀ s t, s ≤ t → ∀ A, MeasurableSet[F s] A → ∀ ξ : ι → ℝ,
      (∫ ω in A, Complex.exp (Complex.I *
        ((∑ i, ξ i * (W t ω i - W s ω i) : ℝ) : ℂ)) ∂P) =
        (P.real A : ℂ) * ((Real.exp (-((t - s : Time) : ℝ) * (∑ i, ξ i ^ 2) / 2) : ℝ) : ℂ)) :
    isBrownianFamily P F (vectorBrownianPath W hWc) := by
  have hi (s t : Time) (hst : s ≤ t) :=
    vectorGaussian_increment_of_characteristic F W hWa hst (hc s t hst)
  have hfamily := brownian_family_of_gaussian_increments F W hWa (ae_of_all _ hWc) hW0
    (fun s t hst => (hi s t hst).1) (fun s t hst => (hi s t hst).2)
  have hp : iIndepFun (vectorBrownianPath W hWc) P :=
    iIndepFun_continuousPaths_of_raw _ hfamily.2.2
  apply isBrownianFamily_of_raw F _ _ hp hfamily.2.1 _ (fun s t hst => (hi s t hst).2)
  · intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (measurable_pi_apply i).comp ((hWa t).mono (F.le t)).measurable
  · intro i t
    exact (measurable_pi_apply i).comp (hWa t).measurable

omit [DecidableEq ι] in
/-- Actual sine and cosine projection martingales imply the joint eventwise
characteristic identity at frequency one. -/
theorem vector_eventCharacteristic_of_trig_martingales
    (F : Filtration Time mΩ) (W : Time → Ω → ι → ℝ) (hWa : StronglyAdapted F W)
    (hcos : ∀ ξ : ι → ℝ, Martingale (fun (t : Time) ω =>
      Real.exp ((∑ i, ξ i ^ 2) * (t : ℝ) / 2) * Real.cos (∑ i, ξ i * W t ω i)) F P)
    (hsin : ∀ ξ : ι → ℝ, Martingale (fun (t : Time) ω =>
      Real.exp ((∑ i, ξ i ^ 2) * (t : ℝ) / 2) * Real.sin (∑ i, ξ i * W t ω i)) F P)
    {s t : Time} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[F s] A) (ξ : ι → ℝ) :
    (∫ ω in A, Complex.exp (Complex.I *
      ((∑ i, ξ i * (W t ω i - W s ω i) : ℝ) : ℂ)) ∂P) =
      (P.real A : ℂ) * ((Real.exp (-((t - s : Time) : ℝ) * (∑ i, ξ i ^ 2) / 2) : ℝ) : ℂ) := by
  let U : Process Ω ℝ := fun t ω => ∑ i, ξ i * W t ω i
  let q : ℝ≥0 := (∑ i, ξ i ^ 2).toNNReal
  have hq : (q : ℝ) = ∑ i, ξ i ^ 2 := Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hUa : StronglyAdapted F U := fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    stronglyMeasurable_const.mul ((continuous_apply i).comp_stronglyMeasurable (hWa t))
  have hm : Martingale (spectralProcess q 1 U) F P := by
    apply spectral_martingale_of_trig F U hUa q 1
    · simpa only [one_pow, one_mul, hq, U] using hcos ξ
    · simpa only [one_pow, one_mul, hq, U] using hsin ξ
  have h := event_increment_characteristic F U hUa q 1 hm hst A hA
  have hsub (ω : Ω) : U t ω - U s ω = ∑ i, ξ i * (W t ω i - W s ω i) := by
    simp only [U, mul_sub, Finset.sum_sub_distrib]
  simp only [one_mul, one_pow, NNReal.coe_mul, hq, mul_one, hsub] at h
  have hexp : (fun ω => Complex.exp (Complex.I *
      ((∑ i, ξ i * (W t ω i - W s ω i) : ℝ) : ℂ))) =
      fun ω => Complex.exp (((∑ i, ξ i * (W t ω i - W s ω i) : ℝ) : ℂ) * Complex.I) := by
    funext ω
    rw [mul_comm]
  rw [hexp, Complex.ofReal_exp]
  convert h using 2
  congr 1
  push_cast
  ring

/-- The projected trigonometric martingales supply the complete actual
Brownian family on the supplied continuous vector process. -/
theorem isBrownianFamily_of_vector_trig_martingales
    (F : Filtration Time mΩ) (W : Time → Ω → ι → ℝ)
    (hWa : StronglyAdapted F W) (hWc : ∀ ω, Continuous (fun t => W t ω))
    (hW0 : W 0 =ᵐ[P] 0)
    (hcos : ∀ ξ : ι → ℝ, Martingale (fun (t : Time) ω =>
      Real.exp ((∑ i, ξ i ^ 2) * (t : ℝ) / 2) * Real.cos (∑ i, ξ i * W t ω i)) F P)
    (hsin : ∀ ξ : ι → ℝ, Martingale (fun (t : Time) ω =>
      Real.exp ((∑ i, ξ i ^ 2) * (t : ℝ) / 2) * Real.sin (∑ i, ξ i * W t ω i)) F P) :
    isBrownianFamily P F (vectorBrownianPath W hWc) := by
  apply isBrownianFamily_of_vector_characteristic F W hWa hWc hW0
  intro s t hst A hA ξ
  exact vector_eventCharacteristic_of_trig_martingales F W hWa hcos hsin hst A hA ξ

end GLNSpde
