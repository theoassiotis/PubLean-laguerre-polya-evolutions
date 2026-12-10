module

public import MatrixBougerol.JointBrownianFiltration

/-!
# Brownian increments under independent Gaussian initial enlargement

The Brownian natural filtration is enlarged by the entire path of an
independent real Gaussian process with arbitrary index type. The enlarged
past is represented by an actual sum-index path sigma algebra. Joint
Gaussianity and zero cross-covariance prove the required joint independence;
individual coordinate independence is not substituted for this argument.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBougerol.IndependentInitialEnlargement

variable {Ω I : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {W : I → Ω → ℝ}

/-- The literal initial enlargement by the complete independent process. -/
noncomputable def enlargedFiltration
    (mB : ∀ t, Measurable (B t)) (mW : ∀ i, Measurable (W i)) : Filtration ℝ≥0 mΩ where
  seq t := Filtration.natural B (fun u => (mB u).stronglyMeasurable) t ⊔
    MeasurableSpace.comap (fun ω i => W i ω) inferInstance
  mono' _ _ hst := sup_le_sup (Filtration.mono _ hst) le_rfl
  le' t := sup_le (Filtration.le _ t)
    (measurable_iff_comap_le.mp (Measurable.of_eval mW))

theorem enlargedFiltration_eq_comap
    (mB : ∀ t, Measurable (B t)) (mW : ∀ i, Measurable (W i)) (s : ℝ≥0) :
    enlargedFiltration mB mW s =
      MeasurableSpace.comap
        (fun ω (z : Sum (Set.Iic s) I) =>
          Sum.elim (fun r : Set.Iic s => B r ω) (fun i => W i ω) z) inferInstance := by
  change Filtration.natural B (fun u => (mB u).stronglyMeasurable) s ⊔
    MeasurableSpace.comap (fun ω i => W i ω) inferInstance = _
  rw [Filtration.natural_eq_comap]
  simp only [MeasurableSpace.comap_process_pi, iSup_sum]
  rfl

theorem stronglyAdapted_B
    (mB : ∀ t, Measurable (B t)) (mW : ∀ i, Measurable (W i)) :
    StronglyAdapted (enlargedFiltration mB mW) B := by
  intro t
  exact (Filtration.stronglyAdapted_natural (fun u => (mB u).stronglyMeasurable) t).mono le_sup_left

/-- Every coordinate of the independent path is already revealed at time zero. -/
theorem initial_coordinate_measurable
    (mB : ∀ t, Measurable (B t)) (mW : ∀ i, Measurable (W i)) (i : I) :
    @Measurable Ω ℝ (enlargedFiltration mB mW 0) inferInstance (W i) := by
  apply measurable_iff_comap_le.mpr
  exact (MeasurableSpace.comap_le_comap_pi (g := W) i).trans le_sup_right

theorem incrementInitial_isGaussianProcess
    (hB : IsPreBrownianReal B P) (hW : IsGaussianProcess W P)
    (hBW : IndepFun (fun ω t => B t ω) (fun ω i => W i ω) P) (s t : ℝ≥0) :
    IsGaussianProcess
      (Sum.elim (fun (_ : Unit) ω => B t ω - B s ω)
        (Sum.elim (fun (r : Set.Iic s) => B r) W)) P := by
  classical
  apply (JointBrownianFiltration.isGaussianProcess_sumElim hB.isGaussianProcess hW hBW).of_isGaussianProcess
  rintro (_ | (r | i))
  · refine ⟨({Sum.inl t, Sum.inl s} : Finset (ℝ≥0 ⊕ I)),
      { toFun x := x ⟨Sum.inl t, by simp⟩ - x ⟨Sum.inl s, by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, ?_⟩
    intro ω
    rfl
  · refine ⟨({Sum.inl (r : ℝ≥0)} : Finset (ℝ≥0 ⊕ I)),
      { toFun x := x ⟨Sum.inl (r : ℝ≥0), by simp⟩
        map_add' x y := rfl
        map_smul' c x := rfl }, ?_⟩
    intro ω
    rfl
  · refine ⟨({Sum.inr i} : Finset (ℝ≥0 ⊕ I)),
      { toFun x := x ⟨Sum.inr i, by simp⟩
        map_add' x y := rfl
        map_smul' c x := rfl }, ?_⟩
    intro ω
    rfl

/-- A Brownian increment is jointly independent of all Brownian past and all
coordinates of the independently revealed process. -/
theorem indepFun_increment_past_and_initial
    (hB : IsPreBrownianReal B P) (hW : IsGaussianProcess W P)
    (hBW : IndepFun (fun ω t => B t ω) (fun ω i => W i ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω => B t ω - B s ω)
      (fun ω (z : Sum (Set.Iic s) I) =>
        Sum.elim (fun r : Set.Iic s => B r ω) (fun i => W i ω) z) P := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hG := incrementInitial_isGaussianProcess hB hW hBW s t
  have hi := hG.indepFun_of_covariance_eq_zero
    (fun _ => (hB.aemeasurable t).sub (hB.aemeasurable s))
    (fun z => by cases z with
      | inl r => exact hB.aemeasurable r
      | inr i => exact hW.aemeasurable i)
    (fun _ z => by
      cases z with
      | inl r => exact JointBrownianFiltration.covariance_increment_past hB r.2 hst
      | inr i =>
        have hi : IndepFun (fun ω => B t ω - B s ω) (W i) P := by
          exact hBW.comp
            (φ := fun x : ℝ≥0 → ℝ => x t - x s) (ψ := fun x : I → ℝ => x i)
            (by fun_prop) (measurable_pi_apply i)
        exact hi.covariance_eq_zero
          (hG.hasGaussianLaw_eval (Sum.inl ())).memLp_two
          (hW.hasGaussianLaw_eval i).memLp_two)
  have hi' := hi.comp
    (φ := fun x : Unit → ℝ => x ()) (ψ := id)
    (show Measurable (fun x : Unit → ℝ => x ()) from measurable_pi_apply ()) measurable_id
  have hY : (fun ω (z : Sum (Set.Iic s) I) => Sum.elim (fun r : Set.Iic s => B r) W z ω) =
      (fun ω (z : Sum (Set.Iic s) I) =>
        Sum.elim (fun r : Set.Iic s => B r ω) (fun i => W i ω) z) := by
    ext ω z
    cases z <;> rfl
  simpa only [Function.comp_def, hY, id_eq] using hi'

/-- The driver retains Brownian increment-past independence in the actual
initially enlarged filtration. No conditional-independence premise is added. -/
theorem increment_indep_enlarged_past
    (hB : IsPreBrownianReal B P) (hW : IsGaussianProcess W P)
    (mB : ∀ t, Measurable (B t)) (mW : ∀ i, Measurable (W i))
    (hBW : IndepFun (fun ω t => B t ω) (fun ω i => W i ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (enlargedFiltration mB mW s) P := by
  rw [enlargedFiltration_eq_comap]
  exact indepFun_increment_past_and_initial hB hW hBW hst

end MatrixBougerol.IndependentInitialEnlargement
