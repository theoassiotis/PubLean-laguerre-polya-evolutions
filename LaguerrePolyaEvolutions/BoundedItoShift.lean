module

public import LaguerrePolyaEvolutions.BoundedItoData

/-! Deterministic shifts of bounded finite-dimensional martingale characteristics.
The real time densities are only progressive and bounded; stopping jumps are permitted. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology BigOperators
namespace LaguerrePolyaEvolutions
open GLNSpde.Draft LaguerreGeneral.Internal LaguerreGeneral.Internal.ItoTimeShift

/-- A deterministic shift preserves strong progressivity in the literal shifted filtration. -/
theorem isStronglyProgressive_deterministic_shift {Ω V : Type} [m : MeasurableSpace Ω]
    [TopologicalSpace V] {F : Filtration Time m} {a : Process Ω V}
    (ha : IsStronglyProgressive F a) (r : Time) :
    IsStronglyProgressive (shiftedFiltration F r) (fun t ω => a (r + t) ω) := by
  intro t
  have hm : @Measurable (Iic t × Ω) (Iic (r + t) × Ω)
      (Subtype.instMeasurableSpace.prod (F (r + t)))
      (Subtype.instMeasurableSpace.prod (F (r + t)))
      (fun p => (⟨r + p.1.1, add_le_add le_rfl p.1.2⟩, p.2)) :=
    ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).subtype_mk).prodMk measurable_snd
  exact (ha (r + t)).comp_measurable hm

/-- A bounded progressive density has a pointwise integrable real time section. -/
theorem intervalIntegrable_progressive_density {Ω : Type} [MeasurableSpace Ω]
    {F : Filtration Time ‹MeasurableSpace Ω›} {a : Process Ω ℝ}
    (ha : IsStronglyProgressive F a) {C : ℝ} (hC : ∀ t ω, ‖a t ω‖ ≤ C)
    (ω : Ω) (s t : ℝ) : IntervalIntegrable (fun u : ℝ => a u.toNNReal ω) volume s t := by
  have hm : StronglyMeasurable (fun u : Time => a u ω) :=
    (stronglyMeasurable_process_of_progressive ha).comp_measurable measurable_prodMk_right
  rw [intervalIntegrable_iff]
  let : IsFiniteMeasure (volume.restrict (uIoc s t)) := by
    rw [uIoc]
    infer_instance
  exact Integrable.of_bound (hm.comp_measurable continuous_real_toNNReal.measurable).aestronglyMeasurable
    C (Eventually.of_forall fun u => hC u.toNNReal ω)

/-- Primitive additivity under a deterministic time shift, for bounded progressive densities.
No continuity is used, including at stopping times. -/
theorem primitive_shift_eq_sub {Ω : Type} [MeasurableSpace Ω]
    {F : Filtration Time ‹MeasurableSpace Ω›} {a : Process Ω ℝ}
    (ha : IsStronglyProgressive F a) {C : ℝ} (hC : ∀ t ω, ‖a t ω‖ ≤ C)
    (r t : Time) (ω : Ω) :
    primitive (fun u ω => a (r + u) ω) t ω = primitive a (r + t) ω - primitive a r ω := by
  let f (u : ℝ) := a u.toNNReal ω
  have hshift : primitive (fun u ω => a (r + u) ω) t ω =
      ∫ u in (r : ℝ)..((r + t : Time) : ℝ), f u := by
    unfold primitive timeIntegral
    calc
      _ = ∫ u in (0 : ℝ)..(t : ℝ), f ((r : ℝ) + u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le t.coe_nonneg] at hu
        simp only [f, Real.toNNReal_add r.coe_nonneg hu.1, Real.toNNReal_coe]
      _ = _ := by
        simpa only [NNReal.coe_add, add_zero, add_comm (t : ℝ)] using
          intervalIntegral.integral_comp_add_left (a := 0) (b := (t : ℝ)) f (r : ℝ)
  rw [hshift]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_progressive_density ha hC ω 0 (r : ℝ))
    (intervalIntegrable_progressive_density ha hC ω (r : ℝ) ((r + t : Time) : ℝ))
  change _ = (∫ u in (0 : ℝ)..((r + t : Time) : ℝ), f u) - ∫ u in (0 : ℝ)..(r : ℝ), f u
  rw [← hadd]
  ring

/-- The shifted coordinate residual is the centered increment of the original residual. -/
theorem coordinateResidual_shift_eq_sub {Ω ι : Type} [MeasurableSpace Ω]
    {F : Filtration Time ‹MeasurableSpace Ω›} {X : Process Ω (ι → ℝ)}
    {a : ι → Process Ω ℝ} (ha : ∀ i, IsStronglyProgressive F (a i))
    {C : ℝ} (hC : ∀ i t ω, ‖a i t ω‖ ≤ C) (i : ι) (r t : Time) (ω : Ω) :
    coordinateResidual (fun u => X (r + u)) (fun j u => a j (r + u)) i t ω =
      coordinateResidual X a i (r + t) ω - coordinateResidual X a i r ω := by
  simp only [coordinateResidual, add_zero]
  rw [primitive_shift_eq_sub (ha i) (hC i)]
  ring

/-- Bounded Itô data retain their exact drift and bracket densities after a deterministic
shift, on the original filtration translated by that time. -/
theorem BoundedItoData.shift {Ω ι : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {X : Process Ω (ι → ℝ)} {a : ι → Process Ω ℝ} {q : ι → ι → Process Ω ℝ}
    {K : Set (ι → ℝ)} (h : BoundedItoData P F X a q K) (r : Time) :
    BoundedItoData P (shiftedFiltration F r) (fun t => X (r + t))
      (fun i t => a i (r + t)) (fun i j t => q i j (r + t)) K := by
  obtain ⟨A, hA⟩ := h.drift_bounded
  obtain ⟨Q, hQ⟩ := h.covariance_bounded
  obtain ⟨M, hM⟩ := h.martingale_bounded
  obtain ⟨B, hB⟩ := h.bracket_bounded
  have hres (i : ι) (t : Time) (ω : Ω) := coordinateResidual_shift_eq_sub (X := X) h.drift_progressive hA i r t ω
  refine ⟨(fun t => h.state_adapted (r + t)),
    (fun ω => (h.state_continuous ω).comp (continuous_const.add continuous_id)),
    (fun t ω => h.state_mem (r + t) ω),
    (fun i => isStronglyProgressive_deterministic_shift (h.drift_progressive i) r),
    (fun i j => isStronglyProgressive_deterministic_shift (h.covariance_progressive i j) r),
    ⟨A, fun i t ω => hA i (r + t) ω⟩, ⟨Q, fun i j t ω => hQ i j (r + t) ω⟩,
    ⟨2 * M, ?_⟩, ⟨2 * B, ?_⟩, ?_, ?_⟩
  · intro i t ω
    rw [hres]
    exact (norm_sub_le _ _).trans ((add_le_add (hM i (r + t) ω) (hM i r ω)).trans_eq (by ring))
  · intro i j t ω
    rw [primitive_shift_eq_sub (h.covariance_progressive i j) (hQ i j)]
    exact (norm_sub_le _ _).trans ((add_le_add (hB i j (r + t) ω) (hB i j r ω)).trans_eq (by ring))
  · intro i
    convert martingale_deterministic_shift_increment F _ (h.martingale i) r using 1
    funext t ω
    exact hres i t ω
  · intro i j
    convert martingale_shifted_compensated_product (h.martingale i) (h.martingale j)
      (h.compensated i j) r (fun ω => hM i r ω) (fun ω => hM j r ω) using 1
    funext t ω
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hres, hres, primitive_shift_eq_sub (h.covariance_progressive i j) (hQ i j)]

/-- The exact generator-density endpoint identity, including densities with stopping jumps. -/
theorem itoGenerator_primitive_shift_eq_sub {Ω ι : Type} [m : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {F : Filtration Time m}
    (f : (ι → ℝ) → ℝ) (X : Process Ω (ι → ℝ)) (a : ι → Process Ω ℝ)
    (q : ι → ι → Process Ω ℝ)
    (hG : IsStronglyProgressive F (fun t ω =>
      itoGenerator f (X t ω) (fun i => a i t ω) (fun i j => q i j t ω)))
    {C : ℝ} (hC : ∀ t ω,
      ‖itoGenerator f (X t ω) (fun i => a i t ω) (fun i j => q i j t ω)‖ ≤ C)
    (r t : Time) (ω : Ω) :
    timeIntegral (fun u => itoGenerator f (X (r + u) ω)
      (fun i => a i (r + u) ω) (fun i j => q i j (r + u) ω)) t =
      timeIntegral (fun u => itoGenerator f (X u ω)
        (fun i => a i u ω) (fun i j => q i j u ω)) (r + t) -
      timeIntegral (fun u => itoGenerator f (X u ω)
        (fun i => a i u ω) (fun i j => q i j u ω)) r :=
  primitive_shift_eq_sub hG hC r t ω

end LaguerrePolyaEvolutions
