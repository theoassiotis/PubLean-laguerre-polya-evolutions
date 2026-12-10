module

public import GLNSpde.Finite.MatrixGLQuarterBrownian
public import MatrixBougerol.InitiallyKnownItoReversal
public import MatrixBougerol.JointInMeasureConvergence

/-! Exact dyadic and uniform mesh transport and canonical local Itô
transport under the source quarter time. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal
namespace GLNSpde
open Draft

/-- Equality of receiving dyadic left sums before passage to a limit. -/
theorem matrix_quarter_dyadic_sum {Ω : Type} (B K : Time → Ω → ℝ)
    (T : Time) (m : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range (2^m), K (grid T m k/4) ω *
      (2*B (grid T m (k+1)/4) ω-2*B (grid T m k/4) ω)) =
      2*∑ k ∈ Finset.range (2^m), K (grid (T/4) m k) ω *
        (B (grid (T/4) m (k+1)) ω-B (grid (T/4) m k) ω) := by
  have hg (k : ℕ) : grid T m k/4 = grid (T/4) m k := by unfold grid; ring
  simp only [hg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The identical transport for the checked canonical integral's uniform meshes. -/
theorem matrix_quarter_randomLeftSum {Ω : Type} (B K : Time → Ω → ℝ)
    (T : Time) (m : ℕ) (ω : Ω) :
    randomLeftSum (fun t ω => 2*B (t/4) ω) (fun t ω => K (t/4) ω) T m ω =
      2*randomLeftSum B K (T/4) m ω := by
  have hg (k : ℕ) : uniformItoTime T m k/4 = uniformItoTime (T/4) m k := by
    unfold uniformItoTime
    ring
  simp only [randomLeftSum,simpleItoSum,hg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

section Integral
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P) (F : Filtration Time mΩ)
    (hBa : StronglyAdapted F B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (F s) P)
    (K : Time → Ω → ℝ) (hKa : StronglyAdapted F K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))

/-- The genuine receiving canonical integral in the quarter-time filtration. -/
noncomputable def matrixQuarterIto : Time → Ω → ℝ :=
  continuousLocalIto (matrix_quarter_brownian hB) (matrixQuarterFiltration F)
    (matrix_quarter_adapted F B hBa)
    (fun s t hst => matrix_quarter_increment_indep F B hind hst)
    (fun t ω => K (t/4) ω) (fun t => hKa (t/4))
    (hKc.mono fun _ h => h.comp (continuous_id.div_const 4))

/-- Bounded canonical transport is derived from the two actual uniform
left-sum limits, rather than assumed as a stochastic substitution rule. -/
theorem matrixQuarterIto_eq_of_bounded (C : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C:ℝ)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixQuarterIto hB F hBa hind K hKa hKc T ω =
        2*continuousLocalIto hB F hBa hind K hKa hKc (T/4) ω := by
  have hfixed (T : Time) : matrixQuarterIto hB F hBa hind K hKa hKc T =ᵐ[P]
      fun ω => 2*continuousLocalIto hB F hBa hind K hKa hKc (T/4) ω := by
    have hleft := bounded_left_tendsto_canonical (matrix_quarter_brownian hB)
      (matrixQuarterFiltration F) (matrix_quarter_adapted F B hBa)
      (fun s t hst => matrix_quarter_increment_indep F B hind hst)
      (fun t ω => K (t/4) ω) (fun t => hKa (t/4))
      (hKc.mono fun _ h => h.comp (continuous_id.div_const 4)) C
      (hKb.mono fun ω h t => h (t/4)) T
    have hright := bounded_left_tendsto_canonical hB F hBa hind K hKa hKc C hKb (T/4)
    have hmeas (m : ℕ) : AEStronglyMeasurable (randomLeftSum B K (T/4) m) P := by
      apply Measurable.aestronglyMeasurable
      unfold randomLeftSum
      exact Finset.measurable_sum _ fun k _ =>
        (((hKa _).mono (F.le _)).measurable).mul
          ((((hBa _).mono (F.le _)).measurable).sub (((hBa _).mono (F.le _)).measurable))
    have hscaled := MatrixBougerol.JointInMeasureConvergence.continuous_comp_tendstoInMeasure
      _ _ hmeas hright (fun x : ℝ => 2*x) (continuous_const.mul continuous_id)
    apply tendstoInMeasure_ae_unique hleft
    apply TendstoInMeasure.congr _ ae_eq_rfl hscaled
    intro m
    exact Filter.Eventually.of_forall fun ω => (matrix_quarter_randomLeftSum B K T m ω).symm
  apply continuous_process_indistinguishable _ _ ?_ ?_ hfixed
  · exact (continuousLocalIto_spec (matrix_quarter_brownian hB) (matrixQuarterFiltration F)
      (matrix_quarter_adapted F B hBa)
      (fun s t hst => matrix_quarter_increment_indep F B hind hst)
      (fun t ω => K (t/4) ω) (fun t => hKa (t/4))
      (hKc.mono fun _ h => h.comp (continuous_id.div_const 4))).2.1
  · exact ((continuousLocalIto_spec hB F hBa hind K hKa hKc).2.1).mono
      fun _ h => continuous_const.mul (h.comp (continuous_id.div_const 4))

end Integral
end GLNSpde
