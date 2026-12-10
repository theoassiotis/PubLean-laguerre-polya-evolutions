module

public import OV.StateSpaces
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Concrete Hua–Pickrell and inverse-Laguerre row densities

The parameter conventions are those of Assiotis 2202.03362v3, Section 4.2:
HP exponent -s-beta*(N-1)/2-1 and IL exponent -eta-beta*(N-1)-2,
with exp(-2/x). The Lebesgue reference measure is on the decreasing chamber.
Normalization and consistency inputs from AN are separated from these formulas.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

namespace OV.Ensembles

structure HPParameter where
  value : ℂ
  admissible : -(1 / 2 : ℝ) < value.re

structure ILParameter where
  value : ℝ
  admissible : -1 < value

def indexPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p => p.1 < p.2)

noncomputable def vandermondePower {N : ℕ} (β : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∏ p ∈ indexPairs N, |x p.1 - x p.2| ^ β

noncomputable def hpShift (β : ℝ) (N : ℕ) : ℝ := β * ((N : ℝ) - 1) / 2 + 1

/-- Positive real form of the conjugate complex powers in the source. -/
noncomputable def hpOneBody (β : ℝ) (s : ℂ) (N : ℕ) (x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-(s.re + hpShift β N)) * Real.exp (2 * s.im * Real.arctan x)

noncomputable def hpWeight {N : ℕ} (β : ℝ) (s : ℂ) (x : Tuple N) : ℝ :=
  (∏ i, hpOneBody β s N (x.x i)) * vandermondePower β x.x

noncomputable def ilWeight {N : ℕ} (β η : ℝ) (x : Tuple N) : ℝ :=
  if ∀ i, 0 < x.x i then
    (∏ i, (x.x i) ^ (-η - β * ((N : ℝ) - 1) - 2) * Real.exp (-2 / x.x i)) *
      vandermondePower β x.x
  else 0

/-- Lebesgue measure restricted to the decreasing Weyl chamber, pulled back
to the existing tuple type. No sorting multiplicity is hidden in this measure. -/
noncomputable def chamberVolume (N : ℕ) : Measure (Tuple N) :=
  (volume : Measure (Fin N → ℝ)).comap Tuple.x

theorem chamberVolume_map_x (N : ℕ) :
    (chamberVolume N).map Tuple.x =
      (volume : Measure (Fin N → ℝ)).restrict {f | Antitone f} := by
  change ((volume : Measure (Fin N → ℝ)).comap Tuple.x).map Tuple.x = _
  rw [(Tuple.isClosedEmbedding_x N).measurableEmbedding.map_comap, Tuple.range_x]

noncomputable def hpUnnormalized (β : ℝ) (s : ℂ) (N : ℕ) : Measure (Tuple N) :=
  (chamberVolume N).withDensity (fun x => ENNReal.ofReal (hpWeight β s x))

noncomputable def ilUnnormalized (β η : ℝ) (N : ℕ) : Measure (Tuple N) :=
  (chamberVolume N).withDensity (fun x => ENNReal.ofReal (ilWeight β η x))

theorem measurable_vandermondePower (β : ℝ) (N : ℕ) : Measurable (@vandermondePower N β) := by
  unfold vandermondePower
  apply Finset.measurable_prod
  intro p _
  fun_prop

theorem vandermondePower_nonneg {N : ℕ} (β : ℝ) (x : Fin N → ℝ) : 0 ≤ vandermondePower β x :=
  Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem measurable_hpOneBody (β : ℝ) (s : ℂ) (N : ℕ) : Measurable (hpOneBody β s N) := by
  unfold hpOneBody
  fun_prop

theorem hpOneBody_pos (β : ℝ) (s : ℂ) (N : ℕ) (x : ℝ) : 0 < hpOneBody β s N x :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem measurable_hpWeight (β : ℝ) (s : ℂ) (N : ℕ) : Measurable (@hpWeight N β s) := by
  apply Measurable.mul
  · exact Finset.measurable_prod _ (fun i _ => (measurable_hpOneBody β s N).comp (Tuple.measurable_entry i))
  · exact (measurable_vandermondePower β N).comp Tuple.measurable_x

theorem measurable_ilWeight (β η : ℝ) (N : ℕ) : Measurable (@ilWeight N β η) := by
  have hs : MeasurableSet {x : Tuple N | ∀ i, 0 < x.x i} :=
    by simpa only [ofPred_forall] using
      MeasurableSet.iInter (fun i => measurableSet_lt
        (measurable_const : Measurable (fun _ : Tuple N => (0 : ℝ)))
        (Tuple.measurable_entry i))
  apply Measurable.ite hs _ measurable_const
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro i _
    have hi := Tuple.measurable_entry i
    fun_prop
  · exact (measurable_vandermondePower β N).comp Tuple.measurable_x

theorem hpWeight_nonneg {N : ℕ} (β : ℝ) (s : ℂ) (x : Tuple N) : 0 ≤ hpWeight β s x :=
  mul_nonneg (Finset.prod_nonneg (fun i _ => (hpOneBody_pos β s N (x.x i)).le))
    (vandermondePower_nonneg β x.x)

theorem ilWeight_nonneg {N : ℕ} (β η : ℝ) (x : Tuple N) : 0 ≤ ilWeight β η x := by
  unfold ilWeight
  split_ifs with hx
  · exact mul_nonneg (Finset.prod_nonneg (fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hx i).le _) (Real.exp_pos _).le))
      (vandermondePower_nonneg β x.x)
  · exact le_rfl

theorem ilWeight_eq_zero_of_not_pos {N : ℕ} (β η : ℝ) (x : Tuple N) (hx : ¬∀ i, 0 < x.x i) :
    ilWeight β η x = 0 := ite_eq_right hx

theorem hpShift_two (N : ℕ) : hpShift 2 N = (N : ℝ) := by unfold hpShift; ring

theorem ilExponent_two (η : ℝ) (N : ℕ) :
    -η - 2 * ((N : ℝ) - 1) - 2 = -η - 2 * (N : ℝ) := by ring

/-- Exact dictionary with the exponents as printed in AN v2 Section 8.
This identity alone does not identify the printed parameter domains. -/
theorem hpExponent_AN (β : ℝ) (s : ℂ) (N : ℕ) :
    -(s.re + hpShift β N) = -(s.re + 1 - β / 2) - (N : ℝ) * (β / 2) := by
  unfold hpShift
  ring

theorem ilExponent_AN (β η : ℝ) (N : ℕ) :
    -η - β * ((N : ℝ) - 1) - 2 = -(η + 2 - β) - 2 * (β / 2) * (N : ℝ) := by ring

end OV.Ensembles
