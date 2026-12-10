module

public import OV.HermitianOrbits
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Compact unitary groups and their normalized Haar probabilities -/

@[expose] public section

open Matrix MeasureTheory Set Finset TopologicalSpace
open scoped Topology ENNReal

namespace OV.MatrixModel

instance unitary_polishSpace (N : ℕ) : PolishSpace (UnitaryMatrix N) := isClosed_unitary.polishSpace

theorem unitary_entry_norm_le_one {N : ℕ} (U : UnitaryMatrix N) (i j : Fin N) :
    ‖(U : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 := by
  have he := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A i i) (Unitary.coe_mul_star_self U)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
    Complex.mul_conj, Matrix.one_apply_eq] at he
  have hs : (∑ k : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) i k‖ ^ 2) = 1 := by
    have hh := congrArg Complex.re he
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] using hh
  have hj := Finset.single_le_sum (fun k (_ : k ∈ (univ : Finset (Fin N))) =>
    sq_nonneg ‖(U : Matrix (Fin N) (Fin N) ℂ) i k‖) (mem_univ j)
  rw [hs] at hj
  nlinarith [norm_nonneg ((U : Matrix (Fin N) (Fin N) ℂ) i j)]

instance unitary_compactSpace (N : ℕ) : CompactSpace (UnitaryMatrix N) := by
  have hbox : IsCompact ((Metric.closedBall (0 : ℂ) 1).matrix : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    (isCompact_closedBall (0 : ℂ) 1).matrix
  have hu : IsCompact (unitary (Matrix (Fin N) (Fin N) ℂ) : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    apply hbox.of_isClosed_subset isClosed_unitary
    intro U hU i j
    simpa only [Metric.mem_closedBall, dist_zero_right] using unitary_entry_norm_le_one ⟨U, hU⟩ i j
  exact isCompact_iff_compactSpace.mp hu

/-- Haar measure normalized on the whole compact unitary group. -/
noncomputable def unitaryHaar (N : ℕ) : Measure (UnitaryMatrix N) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (UnitaryMatrix N))

instance unitaryHaar_probability (N : ℕ) : IsProbabilityMeasure (unitaryHaar N) := by
  constructor
  change Measure.haarMeasure (⊤ : PositiveCompacts (UnitaryMatrix N)) univ = 1
  rw [← PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self

instance unitaryHaar_leftInvariant (N : ℕ) : Measure.IsMulLeftInvariant (unitaryHaar N) := by
  unfold unitaryHaar
  infer_instance

instance unitaryHaar_rightInvariant (N : ℕ) : Measure.IsMulRightInvariant (unitaryHaar N) := by
  constructor
  intro U
  have : IsProbabilityMeasure ((unitaryHaar N).map (fun V => V * U)) := inferInstance
  have he := Measure.haarMeasure_unique ((unitaryHaar N).map (fun V => V * U))
    (⊤ : PositiveCompacts (UnitaryMatrix N))
  simp only [PositiveCompacts.coe_top, measure_univ, one_smul] at he
  change (unitaryHaar N).map (fun V => V * U) =
    Measure.haarMeasure (⊤ : PositiveCompacts (UnitaryMatrix N))
  exact he

noncomputable def unitaryHaarProbability (N : ℕ) : ProbabilityMeasure (UnitaryMatrix N) :=
  ⟨unitaryHaar N, inferInstance⟩

instance unitaryHaar_invInvariant (N : ℕ) : Measure.IsInvInvariant (unitaryHaar N) := by
  constructor
  have : IsProbabilityMeasure (unitaryHaar N).inv := by
    change IsProbabilityMeasure ((unitaryHaar N).map Inv.inv)
    infer_instance
  have he := Measure.haarMeasure_unique (unitaryHaar N).inv
    (⊤ : PositiveCompacts (UnitaryMatrix N))
  simp only [PositiveCompacts.coe_top, measure_univ, one_smul] at he
  change (unitaryHaar N).inv = Measure.haarMeasure (⊤ : PositiveCompacts (UnitaryMatrix N))
  exact he

end OV.MatrixModel
