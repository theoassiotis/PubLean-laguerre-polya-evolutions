module

public import MatrixBougerol.JointBrownianFiltration

/-!
# The joint natural filtration of finitely many independent Brownian paths

Whole-process independence and the actual scalar Brownian laws supply joint
Gaussianity, exact coordinate covariances, and independence of the entire
future increment vector from the entire vector past. Individual and joint
pair increment/past conditions are consequently produced for matrix Itô
calculus. No joint-filtration independence premise or Brownian-space existence
claim is introduced.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBougerol.FiniteBrownianFiltration

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}

/-- The actual driver coordinate process indexed by coordinate and time. -/
noncomputable def driver (B : ι → ℝ≥0 → Ω → ℝ) (p : ι × ℝ≥0) : Ω → ℝ := B p.1 p.2

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem driver_isGaussianProcess
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) : IsGaussianProcess (driver B) P where
  hasGaussianLaw I := by
    classical
    let T := I.image Prod.snd
    let L : (ι → T → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x p := x p.val.1 ⟨p.val.2, Finset.mem_image.mpr ⟨p.val, p.property, rfl⟩⟩
        map_add' x y := rfl
        map_smul' c x := rfl
        cont := by
          apply continuous_pi
          intro p
          exact (continuous_apply _).comp (continuous_apply _) }
    have hI : iIndepFun (fun j ω => T.restrict (B j · ω)) P := by
      simpa only [Function.comp_def] using
        hind.comp (fun _ => T.restrict) (fun _ => by fun_prop)
    have hG := hI.hasGaussianLaw (fun j => (hB j).isGaussianProcess.hasGaussianLaw T)
    convert hG.map L using 1
    funext ω p
    rfl

omit [Fintype ι] [IsProbabilityMeasure P] in
theorem driver_covariance
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (p q : ι × ℝ≥0) :
    cov[driver B p, driver B q; P] = if p.1 = q.1 then (min p.2 q.2 : ℝ≥0) else 0 := by
  classical
  rcases p with ⟨i, s⟩
  rcases q with ⟨j, t⟩
  by_cases hij : i = j
  · subst j
    simpa [driver] using (hB i).covariance_eval s t
  · simp only [hij, ite_false]
    have hi : IndepFun (B i s) (B j t) P :=
      (hind.indepFun hij).comp (φ := fun x : ℝ≥0 → ℝ => x s)
        (ψ := fun x : ℝ≥0 → ℝ => x t) (measurable_pi_apply s) (measurable_pi_apply t)
    exact hi.covariance_eq_zero ((hB i).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      ((hB j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

omit [IsProbabilityMeasure P] in
theorem incrementPast_isGaussianProcess
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (s t : ℝ≥0) :
    IsGaussianProcess (Sum.elim
      (fun j ω => B j t ω - B j s ω)
      (fun p : ι × Set.Iic s => B p.1 p.2)) P := by
  classical
  apply (driver_isGaussianProcess hB hind).of_isGaussianProcess
  rintro (j | ⟨j, r, hr⟩)
  · refine ⟨{(j, s), (j, t)},
      { toFun x := x ⟨(j, t), by simp⟩ - x ⟨(j, s), by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, ?_⟩
    intro ω
    rfl
  · refine ⟨{(j, r)},
      { toFun x := x ⟨(j, r), by simp⟩
        map_add' x y := rfl
        map_smul' c x := rfl }, ?_⟩
    intro ω
    rfl

/-- The entire increment vector is independent of every coordinate in the past. -/
theorem indepFun_increment_past
    (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω j => B j t ω - B j s ω)
      (fun ω (p : ι × Set.Iic s) => B p.1 p.2 ω) P := by
  have hG := driver_isGaussianProcess hB hind
  apply (incrementPast_isGaussianProcess hB hind s t).indepFun_of_covariance_eq_zero
  · intro j
    exact (hG.aemeasurable (j, t)).sub (hG.aemeasurable (j, s))
  · intro p
    exact hG.aemeasurable (p.1, p.2)
  · rintro i ⟨j, r, hr⟩
    change cov[fun ω => driver B (i, t) ω - driver B (i, s) ω, driver B (j, r); P] = 0
    rw [covariance_fun_sub_left, driver_covariance hB hind, driver_covariance hB hind]
    · have hr' : (r : ℝ) ≤ s := hr
      have hrt' : (r : ℝ) ≤ t := hr.trans hst
      split_ifs <;> simp [min_eq_right hr', min_eq_right hrt']
    · exact (hG.hasGaussianLaw_eval _).memLp_two
    · exact (hG.hasGaussianLaw_eval _).memLp_two
    · exact (hG.hasGaussianLaw_eval _).memLp_two

/-- The literal natural filtration of the real driver vector. -/
noncomputable def naturalFiltration (mB : ∀ i t, Measurable (B i t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t ω i => B i t ω)
    (fun t => (Measurable.of_eval fun i => mB i t).stronglyMeasurable)

omit [DecidableEq ι] in
theorem stronglyAdapted_coordinate (mB : ∀ i t, Measurable (B i t)) (i : ι) :
    StronglyAdapted (naturalFiltration mB) (B i) := by
  intro t
  exact (continuous_apply i).comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural
      (fun t => (Measurable.of_eval fun i => mB i t).stronglyMeasurable) t)

/-- Whole-process independence supplies whole-vector increment independence
from the common natural filtration. -/
theorem vector_increment_indep_past
    (hB : ∀ i, IsPreBrownianReal (B i) P) (mB : ∀ i t, Measurable (B i t))
    (hind : iIndepFun (fun i ω t => B i t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω j => B j t ω - B j s ω) inferInstance)
      (naturalFiltration mB s) P := by
  rw [naturalFiltration, Filtration.natural_eq_comap]
  exact (indepFun_increment_past hB hind hst).comp (φ := id)
    (ψ := fun x : ι × Set.Iic s → ℝ => fun r j => x (j, r)) measurable_id (by fun_prop)

theorem coordinate_increment_indep_past
    (hB : ∀ i, IsPreBrownianReal (B i) P) (mB : ∀ i t, Measurable (B i t))
    (hind : iIndepFun (fun i ω t => B i t ω) P)
    (i : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance)
      (naturalFiltration mB s) P := by
  rw [naturalFiltration, Filtration.natural_eq_comap]
  exact (indepFun_increment_past hB hind hst).comp (φ := fun x : ι → ℝ => x i)
    (ψ := fun x : ι × Set.Iic s → ℝ => fun r j => x (j, r))
    (measurable_pi_apply i) (by fun_prop)

/-- The joint pair independence required by mixed Itô products is produced,
even for coincident coordinate indices. -/
theorem pair_increment_indep_past
    (hB : ∀ i, IsPreBrownianReal (B i) P) (mB : ∀ i t, Measurable (B i t))
    (hind : iIndepFun (fun i ω t => B i t ω) P)
    (i j : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance)
      (naturalFiltration mB s) P := by
  rw [naturalFiltration, Filtration.natural_eq_comap]
  exact (indepFun_increment_past hB hind hst).comp (φ := fun x : ι → ℝ => (x i, x j))
    (ψ := fun x : ι × Set.Iic s → ℝ => fun r j => x (j, r)) (by fun_prop) (by fun_prop)

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P] in
theorem distinct_increment_indepFun
    (hind : iIndepFun (fun i ω t => B i t ω) P) (i j : ι) (hij : i ≠ j) (s t : ℝ≥0) :
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P :=
  (hind.indepFun hij).comp (φ := fun x : ℝ≥0 → ℝ => x t - x s)
    (ψ := fun x : ℝ≥0 → ℝ => x t - x s) (by fun_prop) (by fun_prop)

end MatrixBougerol.FiniteBrownianFiltration
