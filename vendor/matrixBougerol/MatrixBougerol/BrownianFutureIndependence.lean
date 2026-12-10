module

public import MatrixBougerol.FiniteBrownianFiltration

/-! Whole future Brownian increments are independent of the actual joint
natural past. The Gaussian proof treats all future coordinates and times
together. No future-independence premise, completeness or modification is
assumed. Curried and arbitrary subfamily adapters preserve that whole-field
statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open MatrixBougerol.FiniteBrownianFiltration

namespace MatrixBougerol.BrownianFutureIndependence

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- All future increments and all past observations are jointly Gaussian. -/
theorem futurePast_isGaussianProcess
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hpath : iIndepFun (fun i ω t => B i t ω) P) (s : ℝ≥0) :
    IsGaussianProcess (Sum.elim
      (fun p : ι × ℝ≥0 => fun ω => B p.1 (s+p.2) ω-B p.1 s ω)
      (fun p : ι × Set.Iic s => B p.1 p.2)) P := by
  classical
  apply (driver_isGaussianProcess hB hpath).of_isGaussianProcess
  rintro (p | ⟨j,r,hr⟩)
  · rcases p with ⟨j,u⟩
    refine ⟨{(j,s),(j,s+u)},
      { toFun x := x ⟨(j,s+u),by simp⟩-x ⟨(j,s),by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, ?_⟩
    intro ω
    rfl
  · refine ⟨{(j,r)},
      { toFun x := x ⟨(j,r),by simp⟩
        map_add' x y := rfl
        map_smul' c x := rfl }, ?_⟩
    intro ω
    rfl

/-- Independence concerns the entire future field, not isolated increments. -/
theorem indepFun_future_past
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hpath : iIndepFun (fun i ω t => B i t ω) P) (s : ℝ≥0) :
    IndepFun (fun ω (p : ι × ℝ≥0) => B p.1 (s+p.2) ω-B p.1 s ω)
      (fun ω (p : ι × Set.Iic s) => B p.1 p.2 ω) P := by
  have hG := driver_isGaussianProcess hB hpath
  apply (futurePast_isGaussianProcess hB hpath s).indepFun_of_covariance_eq_zero
  · intro p
    exact (hG.aemeasurable (p.1,s+p.2)).sub (hG.aemeasurable (p.1,s))
  · intro p
    exact hG.aemeasurable (p.1,p.2)
  · rintro ⟨i,u⟩ ⟨j,r,hr⟩
    change cov[fun ω => driver B (i,s+u) ω-driver B (i,s) ω, driver B (j,r); P] = 0
    rw [covariance_fun_sub_left,driver_covariance hB hpath,driver_covariance hB hpath]
    · have hr' : (r : ℝ) ≤ s := hr
      have hrt' : (r : ℝ) ≤ (s : ℝ)+(u : ℝ) :=
        hr'.trans (le_add_of_nonneg_right u.coe_nonneg)
      split_ifs <;> simp [min_eq_right hr',min_eq_right hrt']
    · exact (hG.hasGaussianLaw_eval _).memLp_two
    · exact (hG.hasGaussianLaw_eval _).memLp_two
    · exact (hG.hasGaussianLaw_eval _).memLp_two

/-- The whole future field is independent of the literal natural filtration. -/
theorem future_indep_natural
    (hB : ∀ i, IsPreBrownianReal (B i) P) (mB : ∀ i t, Measurable (B i t))
    (hpath : iIndepFun (fun i ω t => B i t ω) P) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap
      (fun ω (p : ι × ℝ≥0) => B p.1 (s+p.2) ω-B p.1 s ω) inferInstance)
      (naturalFiltration mB s) P := by
  rw [naturalFiltration,Filtration.natural_eq_comap]
  exact (indepFun_future_past hB hpath s).comp (φ := id)
    (ψ := fun x : ι × Set.Iic s → ℝ => fun r j => x (j,r)) measurable_id (by fun_prop)

/-- Curried whole-path version of future/past independence. -/
theorem curried_future_indep_natural
    (hB : ∀ i, IsPreBrownianReal (B i) P) (mB : ∀ i t, Measurable (B i t))
    (hpath : iIndepFun (fun i ω t => B i t ω) P) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap
      (fun ω i t => B i (s+t) ω-B i s ω) inferInstance)
      (naturalFiltration mB s) P := by
  rw [naturalFiltration,Filtration.natural_eq_comap]
  exact (indepFun_future_past hB hpath s).comp
    (φ := fun x : ι × ℝ≥0 → ℝ => fun i t => x (i,t))
    (ψ := fun x : ι × Set.Iic s → ℝ => fun r j => x (j,r)) (by fun_prop) (by fun_prop)

/-- Any tagged block/subfamily of the whole future remains independent of
the full original past. The reindexing need not be injective or finite. -/
theorem subfamily_future_indep_natural
    (hB : ∀ i, IsPreBrownianReal (B i) P) (mB : ∀ i t, Measurable (B i t))
    (hpath : iIndepFun (fun i ω t => B i t ω) P) (s : ℝ≥0)
    {κ : Type*} (g : κ → ι) :
    Indep (MeasurableSpace.comap
      (fun ω i t => B (g i) (s+t) ω-B (g i) s ω) inferInstance)
      (naturalFiltration mB s) P := by
  rw [naturalFiltration,Filtration.natural_eq_comap]
  exact (indepFun_future_past hB hpath s).comp
    (φ := fun x : ι × ℝ≥0 → ℝ => fun i t => x (g i,t))
    (ψ := fun x : ι × Set.Iic s → ℝ => fun r j => x (j,r)) (by fun_prop) (by fun_prop)

/-- Every actually natural-past-measurable random variable is independent
of the whole future increment field. -/
theorem future_indepFun_of_measurable
    (hB : ∀ i, IsPreBrownianReal (B i) P) (mB : ∀ i t, Measurable (B i t))
    (hpath : iIndepFun (fun i ω t => B i t ω) P) (s : ℝ≥0)
    {E : Type*} [MeasurableSpace E] (Y : Ω → E)
    (hY : Measurable[naturalFiltration mB s] Y) :
    IndepFun (fun ω i t => B i (s+t) ω-B i s ω) Y P :=
  indep_of_indep_of_le_right (curried_future_indep_natural hB mB hpath s) hY.comap_le

end MatrixBougerol.BrownianFutureIndependence
