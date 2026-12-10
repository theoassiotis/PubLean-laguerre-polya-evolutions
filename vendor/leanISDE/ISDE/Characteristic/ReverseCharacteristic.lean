import ISDE.Intertwiners.PositiveChart
import OrbitalBetaRandomEntire.AnalyticExport
import OV.ParameterFunctions

/-! Positive characteristic polynomials and the deterministic convergence in
Proposition 4.2 of arXiv:2408.00717v2. Inputs to the finite polynomial are
already divided by the rank, as in (9)–(10). -/

open Filter Finset Set Topology
open scoped Topology

namespace ISDE

open OrbitalBeta OrbitalBeta.Foundations OrbitalBetaRandomEntire

/-- The reversed characteristic polynomial of the scaled row. -/
noncomputable def reverseCharacteristic {N : ℕ} (x : WFin N) (z : ℂ) : ℂ :=
  ∏ i, (1 - (x.val i : ℂ) * z)

/-- Equation (110), with the mass of the enhanced state in the exponential. -/
noncomputable def positiveEntire (a : OmegaPlus) (z : ℂ) : ℂ :=
  Complex.exp (-(gamma a : ℝ) * z) * OV.canonicalProduct (particles a).val z

private theorem positiveEntire_eq_OV (a : OmegaPlus) :
    positiveEntire a = OV.E (toParameters (orbitalPositive a)) := by
  funext z
  simp [positiveEntire, OV.E, OV.canonicalProduct]

theorem differentiable_positiveEntire (a : OmegaPlus) :
    Differentiable ℂ (positiveEntire a) :=
  positiveEntire_eq_OV a ▸ OV.E_entire _

/-- The positive entire function with the compact-open topology in its
complex argument. -/
noncomputable def positiveEntireContinuousMap (a : OmegaPlus) : C(ℂ,ℂ) :=
  ⟨positiveEntire a, (differentiable_positiveEntire a).continuous⟩

@[simp] theorem positiveEntireContinuousMap_apply (a : OmegaPlus) (z : ℂ) :
    positiveEntireContinuousMap a z = positiveEntire a z := rfl

theorem continuous_positiveEntireContinuousMap : Continuous positiveEntireContinuousMap := by
  have h := OV.continuous_EContinuous.comp (continuous_toParameters.comp continuous_orbitalPositive)
  apply h.congr
  intro a
  ext z
  exact (congrFun (positiveEntire_eq_OV a) z).symm

theorem continuous_positiveEntire_evaluation : Continuous (fun p : OmegaPlus × ℂ => positiveEntire p.1 p.2) :=
  continuous_eval.comp ((continuous_positiveEntireContinuousMap.comp continuous_fst).prodMk continuous_snd)

private theorem characteristicTuple_pos {N : ℕ} (x : WFin N) (i : ℕ) :
    (toTuple (orbitalRow x)).pos i = (particles (embedScaled x)).val i := by
  change (toTuple (orbitalRow x)).pos i = pad x i
  by_cases hi : i < N
  · simp [OV.Tuple.pos, pad, hi, toTuple, orbitalRow, max_eq_left (x.property.2 ⟨i, hi⟩)]
  · simp [OV.Tuple.pos, pad, hi]

private theorem characteristicTuple_neg {N : ℕ} (x : WFin N) (i : ℕ) :
    (toTuple (orbitalRow x)).neg i = 0 := by
  unfold OV.Tuple.neg
  split
  · exact max_eq_right (neg_nonpos.mpr (x.property.2 _))
  · rfl

private theorem characteristicTuple_sumSq {N : ℕ} (x : WFin N) :
    (toTuple (orbitalRow x)).sumSq = (orbitalPositive (embedScaled x)).delta := by
  rw [orbitalPositive_delta]
  change (∑ i : Fin N, x.val i ^ 2) = ∑' i, (pad x i) ^ 2
  rw [tsum_eq_sum (s := range N), ← Fin.sum_univ_eq_sum_range]
  · exact sum_congr rfl fun i _ => by simp [pad, i.isLt]
  · intro i hi
    simp [pad, not_lt.mpr (by simpa using hi : N ≤ i)]

/-- The orbital boundary topology yields locally uniform convergence on the
whole complex plane for the paper's positive characteristic polynomials.
The finite ranks may depend arbitrarily on the sequence index. -/
theorem tendstoLocallyUniformlyOn_reverseCharacteristic {N : ℕ → ℕ}
    (x : (n : ℕ) → WFin (N n)) (a : OmegaPlus)
    (hx : Tendsto (fun n => embedScaled (x n)) atTop (𝓝 a)) :
    TendstoLocallyUniformlyOn (fun n => reverseCharacteristic (x n))
      (positiveEntire a) atTop univ := by
  let b (n : ℕ) := toTuple (orbitalRow (x n))
  have h : OV.Conditions b (toParameters (orbitalPositive a)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp only [b, characteristicTuple_pos, toParameters_pos, orbitalPositive_alphaPlus]
      exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)).tendsto a).comp hx
    · intro i
      simp only [b, characteristicTuple_neg, toParameters_neg, orbitalPositive_alphaMinus, Pi.zero_apply]
      exact tendsto_const_nhds
    · simp only [b, toParameters_gamma1, orbitalPositive_gamma1, OV.Tuple.sum, toTuple, orbitalRow, ← gamma_embedScaled]
      exact ((continuous_subtype_val.comp continuous_gamma).tendsto a).comp hx
    · simp only [b, characteristicTuple_sumSq, toParameters_delta]
      exact ((continuous_delta.comp continuous_orbitalPositive).tendsto a).comp hx
  have hpoly (n : ℕ) : (b n).polynomial = reverseCharacteristic (x n) := by
    funext z
    exact prod_congr rfl fun i _ => by simp [b, toTuple, orbitalRow, mul_comm]
  rw [positiveEntire_eq_OV]
  simpa only [OV.Converges, hpoly] using h.converges

/-- The compact-set form of convergence in (110). -/
theorem tendstoUniformlyOn_reverseCharacteristic {N : ℕ → ℕ}
    (x : (n : ℕ) → WFin (N n)) (a : OmegaPlus)
    (hx : Tendsto (fun n => embedScaled (x n)) atTop (𝓝 a))
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => reverseCharacteristic (x n)) (positiveEntire a) atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
    (tendstoLocallyUniformlyOn_reverseCharacteristic x a hx) K (subset_univ _) hK

/-- On an embedded finite row, the entire function is exactly the reversed
polynomial with its finite scaled coordinates. -/
theorem positiveEntire_embedScaled {N : ℕ} (x : WFin N) :
    positiveEntire (embedScaled x) = reverseCharacteristic x := by
  funext z
  have h := (tendstoLocallyUniformlyOn_reverseCharacteristic (fun _ : ℕ => x)
    (embedScaled x) tendsto_const_nhds).tendsto_at (mem_univ z)
  exact tendsto_nhds_unique h tendsto_const_nhds

end ISDE
