module

public import GLNSpde.Finite.MatrixGLConstruction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartDeterministic

/-! Exact Brownian normalization and whole-future filtration independence
for the paper matrix drivers. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open MatrixBougerol.FiniteBrownianFiltration

namespace GLNSpde

open Draft

/-- Source noise scale agrees with the Brownian scaling in pinned Mathlib. -/
theorem matrix_noiseScale_eq :
    MatrixBougerol.InverseAlgebra.noiseScale = (Real.sqrt (2 : ℝ))⁻¹ := by
  simp [MatrixBougerol.InverseAlgebra.noiseScale, one_div]

/-- The time-doubled and rescaled real coordinate is standard Brownian. -/
theorem matrix_scaled_brownian {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Time → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t ω => MatrixBougerol.InverseAlgebra.noiseScale * B (2*t) ω) P := by
  simpa [matrix_noiseScale_eq] using hB.smul (c := 2) (by norm_num)

/-- Whole-path independence survives the exact Brownian time scaling. -/
theorem matrix_scaled_independent {ι Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ι → Time → Ω → ℝ}
    (hpath : iIndepFun (fun a ω t => B a t ω) P) :
    iIndepFun (fun a ω t => MatrixBougerol.InverseAlgebra.noiseScale * B a (2*t) ω) P := by
  exact hpath.comp (fun _ f t => MatrixBougerol.InverseAlgebra.noiseScale * f (2*t))
    (fun _ => Measurable.of_eval fun t => measurable_const.mul (measurable_pi_apply (2*t)))

/-- Whole-vector increment independence is retained by Brownian time scaling,
relative to the corresponding time-doubled common natural filtration. -/
theorem matrix_scaled_vector_increment_indep {ι Ω : Type} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s t : Time) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω a =>
      MatrixBougerol.InverseAlgebra.noiseScale * B a (2*t) ω -
        MatrixBougerol.InverseAlgebra.noiseScale * B a (2*s) ω) inferInstance)
      (matrixDoubleFiltration (naturalFiltration mB) s) P := by
  have hst' : 2*s ≤ 2*t := by gcongr
  apply indep_of_indep_of_le_left
    (vector_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath hst')
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun v : ι → ℝ => fun a => MatrixBougerol.InverseAlgebra.noiseScale * v a)
    (Measurable.of_eval fun a => measurable_const.mul (measurable_pi_apply a))
    (by funext ω a; simp only [Function.comp_apply]; ring)

/-- Generic path-bundle adapter from genuine scalar Brownian processes,
whole-path independence, adaptation and vector increment independence.
The last conclusion includes the entire joint future, not just one increment. -/
theorem isBrownianFamily_of_raw {ι Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration Time mΩ)
    (C : ι → Ω → Path ℝ)
    (hC : ∀ a, Measurable (C a)) (hpath : iIndepFun C P)
    (hB : ∀ a, IsBrownianReal (fun t ω => C a ω t) P)
    (ha : ∀ a t, Measurable[F t] (fun ω => C a ω t))
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω a => C a ω t - C a ω s) inferInstance) (F s) P) :
    isBrownianFamily P F C := by
  refine ⟨hC, hpath, hB, ha, ?_⟩
  intro s
  have hvec : Adapted F (fun t ω a => C a ω t) := by
    intro t
    letI : MeasurableSpace Ω := F t
    exact Measurable.of_eval fun a => ha a t
  have hfuture := InterlacingDiffusions.Stochastic.brownianFuture_indep_const_of_adapted hvec hind s
  apply indep_of_indep_of_le_left hfuture
  apply iSup_le
  intro a
  apply iSup_le
  intro u
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : Time → ι → ℝ => p u a)
    ((measurable_pi_apply a).comp (measurable_pi_apply u)) rfl

/-- Bundling everywhere continuous scalar paths retains whole-path independence. -/
theorem iIndepFun_continuousPaths_of_raw {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (C : ι → Ω → Path ℝ)
    (hind : iIndepFun (fun a ω t => C a ω t) P) : iIndepFun C P := by
  change iIndep (fun a => MeasurableSpace.comap (C a) inferInstance) P
  apply iIndep_of_iIndep_of_le hind
  intro a
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : Time → ℝ => p t) (measurable_pi_apply t) rfl

end GLNSpde
