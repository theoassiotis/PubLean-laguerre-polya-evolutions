module

public import MatrixBougerol.ExtendedBrownianReversal
public import MatrixBougerol.FiniteBrownianFiltration
public import MatrixBougerol.RelativeNullAugmentation
public import MatrixBougerol.CanonicalItoTimeShiftBase

/-! Genuine reversed Brownian family data and the deterministic identification
of future-increment natural sigma algebras inside the reversed past. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open MatrixBougerol.ExtendedBrownianReversal MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.RelativeNullAugmentation MatrixBougerol.CanonicalItoTimeShift

namespace MatrixBougerol.ReverseBrownianFiltration

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ}

noncomputable def reverseDriver (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ι → ℝ≥0 → Ω → ℝ :=
  fun a => extendedReversal (W a) T

theorem reverseDriver_measurable (mW : ∀ a t, Measurable[mΩ] (W a t)) (T : ℝ≥0) :
    ∀ a t, Measurable[mΩ] (reverseDriver W T a t) :=
  fun a t => measurable_extendedReversal_eval (mW a) T t

theorem reverseDriver_isBrownian (hW : ∀ a, IsBrownianReal (W a) P) (T : ℝ≥0) :
    ∀ a, IsBrownianReal (reverseDriver W T a) P :=
  fun a => extendedReversal_isBrownianReal (hW a) T

theorem reverseDriver_path_indep (hpath : iIndepFun (fun a ω t => W a t ω) P) (T : ℝ≥0) :
    iIndepFun (fun a ω t => reverseDriver W T a t ω) P := by
  exact hpath.comp (fun _ (x : ℝ≥0 → ℝ) t =>
    if t ≤ T then x (T-t)-x T else x t-2*x T)
    (fun _ => measurable_extendedReversal_transform T)

variable [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P]

noncomputable def reverseNaturalFiltration (mW : ∀ a t, Measurable[mΩ] (W a t))
    (T : ℝ≥0) : Filtration ℝ≥0 mΩ := naturalFiltration (reverseDriver_measurable mW T)

noncomputable def reverseAugmentedFiltration (mW : ∀ a t, Measurable[mΩ] (W a t))
    (T : ℝ≥0) : Filtration ℝ≥0 mΩ := relativeFiltration P (reverseNaturalFiltration mW T)

omit [DecidableEq ι] in
theorem reverseDriver_adapted_natural (mW : ∀ a t, Measurable[mΩ] (W a t))
    (T : ℝ≥0) (a : ι) : StronglyAdapted (reverseNaturalFiltration mW T) (reverseDriver W T a) :=
  stronglyAdapted_coordinate (reverseDriver_measurable mW T) a

omit [DecidableEq ι] [IsProbabilityMeasure P] in
theorem reverseDriver_adapted_augmented (mW : ∀ a t, Measurable[mΩ] (W a t))
    (T : ℝ≥0) (a : ι) :
    StronglyAdapted (reverseAugmentedFiltration (P := P) mW T) (reverseDriver W T a) :=
  stronglyAdapted_mono P (reverseNaturalFiltration mW T) _ (reverseDriver_adapted_natural mW T a)

theorem reverse_vector_increment_indep_natural
    (hW : ∀ a, IsBrownianReal (W a) P) (mW : ∀ a t, Measurable[mΩ] (W a t))
    (hpath : iIndepFun (fun a ω t => W a t ω) P) (T : ℝ≥0)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω a => reverseDriver W T a t ω-reverseDriver W T a s ω) inferInstance)
      (reverseNaturalFiltration mW T s) P :=
  vector_increment_indep_past (fun a => (reverseDriver_isBrownian hW T a).toIsPreBrownianReal)
    (reverseDriver_measurable mW T) (reverseDriver_path_indep hpath T) hst

theorem reverse_increment_indep_augmented
    (hW : ∀ a, IsBrownianReal (W a) P) (mW : ∀ a t, Measurable[mΩ] (W a t))
    (hpath : iIndepFun (fun a ω t => W a t ω) P) (T : ℝ≥0)
    (a : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω => reverseDriver W T a t ω-reverseDriver W T a s ω) inferInstance)
      (reverseAugmentedFiltration (P := P) mW T s) P :=
  indep_relativeFiltration P (reverseNaturalFiltration mW T) _ s
    (coordinate_increment_indep_past
      (fun a => (reverseDriver_isBrownian hW T a).toIsPreBrownianReal)
      (reverseDriver_measurable mW T) (reverseDriver_path_indep hpath T) a hst)

theorem reverse_pair_increment_indep_augmented
    (hW : ∀ a, IsBrownianReal (W a) P) (mW : ∀ a t, Measurable[mΩ] (W a t))
    (hpath : iIndepFun (fun a ω t => W a t ω) P) (T : ℝ≥0)
    (a b : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω =>
      (reverseDriver W T a t ω-reverseDriver W T a s ω,
        reverseDriver W T b t ω-reverseDriver W T b s ω)) inferInstance)
      (reverseAugmentedFiltration (P := P) mW T s) P :=
  indep_relativeFiltration P (reverseNaturalFiltration mW T) _ s
    (pair_increment_indep_past
      (fun a => (reverseDriver_isBrownian hW T a).toIsPreBrownianReal)
      (reverseDriver_measurable mW T) (reverseDriver_path_indep hpath T) a b hst)

theorem reverse_vector_increment_indep_augmented
    (hW : ∀ a, IsBrownianReal (W a) P) (mW : ∀ a t, Measurable[mΩ] (W a t))
    (hpath : iIndepFun (fun a ω t => W a t ω) P) (T : ℝ≥0)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω a => reverseDriver W T a t ω-reverseDriver W T a s ω) inferInstance)
      (reverseAugmentedFiltration (P := P) mW T s) P :=
  indep_relativeFiltration P (reverseNaturalFiltration mW T) _ s
    (reverse_vector_increment_indep_natural hW mW hpath T hst)

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P] in
theorem reverse_distinct_increment_indep
    (hpath : iIndepFun (fun a ω t => W a t ω) P) (T : ℝ≥0)
    (a b : ι) (hab : a ≠ b) (s t : ℝ≥0) :
    IndepFun (fun ω => reverseDriver W T a t ω-reverseDriver W T a s ω)
      (fun ω => reverseDriver W T b t ω-reverseDriver W T b s ω) P :=
  distinct_increment_indepFun (reverseDriver_path_indep hpath T) a b hab s t

omit [Fintype ι] [DecidableEq ι] in
theorem shiftedDriver_measurable (mW : ∀ a t, Measurable[mΩ] (W a t)) (s : ℝ≥0) :
    ∀ a t, Measurable[mΩ] (shiftedBrownian (W a) s t) :=
  fun a t => (mW a (s+t)).sub (mW a s)

omit [Fintype ι] [DecidableEq ι] in
/-- Pure pathwise reflection of a future increment: no stochastic law is used. -/
theorem shiftedDriver_eq_reverse_difference (T u v : ℝ≥0) (hu : u ≤ T) (hv : v ≤ u)
    (a : ι) (ω : Ω) :
    shiftedBrownian (W a) (T-u) v ω =
      reverseDriver W T a (u-v) ω-reverseDriver W T a u ω := by
  have huv : u-v ≤ T := (tsub_le_self : u-v ≤ u).trans hu
  have he : T-(u-v) = (T-u)+v := by
    apply NNReal.eq
    rw [NNReal.coe_sub huv, NNReal.coe_add, NNReal.coe_sub hu, NNReal.coe_sub hv]
    ring
  simp only [reverseDriver, extendedReversal_of_le T huv, extendedReversal_of_le T hu,
    shiftedBrownian, he]
  ring

omit [DecidableEq ι] in
/-- The sigma algebra generated by the future driver on its first u units is
contained in the reversed past at u, for u ≤ T. The original Brownian levels
are not revealed here. -/
theorem shifted_natural_le_reverse (mW : ∀ a t, Measurable[mΩ] (W a t))
    (T u : ℝ≥0) (hu : u ≤ T) :
    naturalFiltration (shiftedDriver_measurable mW (T-u)) u ≤
      reverseNaturalFiltration mW T u := by
  change (⨆ v ≤ u, MeasurableSpace.comap
    (fun ω a => shiftedBrownian (W a) (T-u) v ω) inferInstance) ≤ _
  apply iSup₂_le
  intro v hv
  let : MeasurableSpace Ω := reverseNaturalFiltration mW T u
  have hvec : Measurable (fun ω a => shiftedBrownian (W a) (T-u) v ω) := by
    apply Measurable.of_eval
    intro a
    have hl := (reverseDriver_adapted_natural mW T a (u-v)).mono
      ((reverseNaturalFiltration mW T).mono (tsub_le_self : u-v ≤ u))
    have hr := reverseDriver_adapted_natural mW T a u
    have hd := hl.measurable.sub hr.measurable
    convert! hd using 1
    funext ω
    exact shiftedDriver_eq_reverse_difference T u v hu hv a ω
  exact hvec.comap_le

end MatrixBougerol.ReverseBrownianFiltration
