module

public import GLNSpde.Finite.MatrixGLBrownian

/-! Exact source-(6) Brownian transport: `2 B(t/4)` is standard Brownian
in the original filtration observed at `t/4`. No filtration enlargement or
change of probability space is used. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace GLNSpde
open Draft

/-- The original matrix filtration observed at the source quarter time. -/
noncomputable def matrixQuarterFiltration {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) : Filtration Time mΩ where
  seq t := F (t/4)
  mono' _ _ h := F.mono (by gcongr)
  le' t := F.le (t/4)

@[simp] theorem matrixQuarterFiltration_apply {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (t : Time) : matrixQuarterFiltration F t = F (t/4) := rfl

/-- The exact coefficient 2 is the inverse square root of the quarter time. -/
theorem matrix_quarter_brownian {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Time → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t ω => 2*B (t/4) ω) P := by
  have hs : (Real.sqrt ((1/4:ℝ≥0):ℝ))⁻¹ = 2 := by
    have hfour : Real.sqrt (4:ℝ) = 2 := by
      rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num [hfour]
  simpa only [hs,one_div_mul_eq_div] using hB.smul (c := (1/4:ℝ≥0)) (by norm_num)

/-- Joint path-coordinate independence is retained by the same deterministic
quarter-time rescaling in every coordinate. -/
theorem matrix_quarter_independent {ι Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ι → Time → Ω → ℝ}
    (hpath : iIndepFun (fun i ω t => B i t ω) P) :
    iIndepFun (fun i ω t => 2*B i (t/4) ω) P := by
  exact hpath.comp (fun _ f t => 2*f (t/4))
    (fun _ => Measurable.of_eval fun t => measurable_const.mul (measurable_pi_apply (t/4)))

/-- Scalar adaptation is transported in the same original filtration. -/
theorem matrix_quarter_adapted {Ω : Type} {mΩ : MeasurableSpace Ω}
    (F : Filtration Time mΩ) (B : Time → Ω → ℝ) (ha : StronglyAdapted F B) :
    StronglyAdapted (matrixQuarterFiltration F) (fun t ω => 2*B (t/4) ω) :=
  fun t => (ha (t/4)).const_mul 2

/-- Each quarter-time increment remains independent of the complete original
filtration past at the matching quarter time. -/
theorem matrix_quarter_increment_indep {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (F : Filtration Time mΩ) (B : Time → Ω → ℝ)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P)
    {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => 2*B (t/4) ω-2*B (s/4) ω) inferInstance)
      (matrixQuarterFiltration F s) P := by
  apply indep_of_indep_of_le_left (hind (s/4) (t/4) (by gcongr))
  exact MeasurableSpace.comap_le_comap_of_eq_comp (fun x : ℝ => 2*x)
    (measurable_const.mul measurable_id) (by funext ω; simp only [Function.comp_apply]; ring)



theorem matrix_quarter_vector_increment_indep {ι Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (F : Filtration Time mΩ) (B : ι → Time → Ω → ℝ)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (F s) P)
    {s t : Time} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω i => 2*B i (t/4) ω-2*B i (s/4) ω) inferInstance)
      (matrixQuarterFiltration F s) P := by
  apply indep_of_indep_of_le_left (hind (s/4) (t/4) (by gcongr))
  exact MeasurableSpace.comap_le_comap_of_eq_comp (fun x : ι → ℝ => fun i => 2*x i)
    (Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i))
    (by funext ω i; simp only [Function.comp_apply]; ring)

end GLNSpde
