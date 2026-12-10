module

public import OV.HuaComplexProduct

/-! # Interlacing fixes the branch of the Hua product

The difference of the sums of principal arctangents lies strictly between
-pi/2 and pi/2. This rules out argument wrapping for arbitrary Im(s).
-/

@[expose] public section

open Finset

namespace OV.Orbital

theorem interlacing_arctan_sum_bounds {N : ℕ} (x : Tuple N)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    -(Real.pi / 2) < (∑ j, Real.arctan (y j)) - ∑ i, Real.arctan (x.x i) ∧
      (∑ j, Real.arctan (y j)) - ∑ i, Real.arctan (x.x i) < Real.pi / 2 := by
  have hlo : (∑ i, Real.arctan (x.x i)) ≤ ∑ i : Fin N, Real.arctan (y i.castSucc) :=
    Finset.sum_le_sum (fun i _ => (Real.arctan_strictMono (hy i).1).le)
  have hhi : (∑ i : Fin N, Real.arctan (y i.succ)) ≤ ∑ i, Real.arctan (x.x i) :=
    Finset.sum_le_sum (fun i _ => (Real.arctan_strictMono (hy i).2).le)
  constructor
  · have hs := Fin.sum_univ_castSucc (fun j : Fin (N + 1) => Real.arctan (y j))
    linarith [(Real.arctan_mem_Ioo (y (Fin.last N))).1]
  · have hs := Fin.sum_univ_succ (fun j : Fin (N + 1) => Real.arctan (y j))
    linarith [(Real.arctan_mem_Ioo (y 0)).2]

end OV.Orbital
