module

public import LaguerreEvolution.Internal.GeometricProbabilityControl
import Mathlib.Tactic

/-! Summable fourth-moment bounds for adjacent dyadic-grid increments. -/
@[expose] public section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators
namespace LaguerreGeneral.Internal

noncomputable def brownianDyadicGrid (k j : ℕ) : ℝ≥0 := (j : ℝ≥0) / (2 : ℝ≥0)^k

lemma ae_eventually_notMem_of_real_geometric_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (A : ℕ → Set Ω) (C q : ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (hA : ∀ k, P.real (A k) ≤ C*q^k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k := by
  let Cn := Real.toNNReal C
  let qn := Real.toNNReal q
  have hbe (k) : P (A k) ≤ ((Cn * qn^k : ℝ≥0) : ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.coe_ne_top).mp
    simpa only [measureReal_def, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow,
      Cn,qn,Real.coe_toNNReal _ hC,Real.coe_toNNReal _ hq] using hA k
  have hs : Summable (fun k : ℕ => ((Cn * qn^k : ℝ≥0) : ℝ)) := by
    simp only [NNReal.coe_mul,NNReal.coe_pow,Cn,qn,
      Real.coe_toNNReal _ hC,Real.coe_toNNReal _ hq]
    exact (summable_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs,abs_of_nonneg hq] using hq1)).mul_left C
  apply ae_eventually_notMem
  exact ne_of_lt ((ENNReal.tsum_le_tsum hbe).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hs)))

lemma finite_grid_fourth_moment_eventually_small
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (F : ℕ → ℕ → Ω → ℝ) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ k j, j < N*2^k → Integrable (fun ω => F k j ω ^ 4) P)
    (hb : ∀ k j, j < N*2^k → (∫ ω, F k j ω ^ 4 ∂P) ≤ C*(1/4 : ℝ)^k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ j, j < N*2^k → ‖F k j ω‖ < (7/8 : ℝ)^k := by
  classical
  let A := fun k j => {ω | (7/8 : ℝ)^k ≤ ‖F k j ω‖}
  let E := fun k => ⋃ j ∈ Finset.range (N*2^k), A k j
  have hsingle (k j) (hj : j < N*2^k) :
      ((7/8 : ℝ)^k)^4 * P.real (A k j) ≤ C*(1/4 : ℝ)^k := by
    have hsub : A k j ⊆ {ω | ((7/8 : ℝ)^k)^4 ≤ F k j ω ^ 4} := by
      intro ω hω
      change ((7/8 : ℝ)^k)^4 ≤ F k j ω ^ 4
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (7/8 : ℝ)^k) hω 4
      simpa only [Real.norm_eq_abs,even_two,Even.pow_abs (by decide : Even 4),norm_pow,
        Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using hh
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
      ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => by positivity)
        (hi k j hj) _).trans (hb k j hj))
  have hE (k) : ((7/8 : ℝ)^k)^4 * P.real (E k) ≤ (N : ℝ)*C*(1/2 : ℝ)^k := by
    calc
      _ ≤ ((7/8 : ℝ)^k)^4 * ∑ j ∈ Finset.range (N*2^k),P.real (A k j) :=
        mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by positivity)
      _ = ∑ j ∈ Finset.range (N*2^k),((7/8 : ℝ)^k)^4 * P.real (A k j) := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range (N*2^k),C*(1/4 : ℝ)^k :=
        Finset.sum_le_sum fun j hj => hsingle k j (Finset.mem_range.mp hj)
      _ = (N : ℝ)*C*(1/2 : ℝ)^k := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        calc
          _ = (N : ℝ)*C*((2 : ℝ)^k*(1/4 : ℝ)^k) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
  have hgeom (k) : P.real (E k) ≤ ((N : ℝ)*C)*(2048/2401 : ℝ)^k := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < ((7/8 : ℝ)^k)^4)).mp
    have heq : (((N : ℝ)*C)*(2048/2401 : ℝ)^k)*((7/8 : ℝ)^k)^4 =
        (N : ℝ)*C*(1/2 : ℝ)^k := by
      rw [← pow_mul,Nat.mul_comm k 4,pow_mul,mul_assoc,← mul_pow]
      norm_num
    rw [heq]
    simpa only [mul_comm (P.real (E k))] using hE k
  have he := ae_eventually_notMem_of_real_geometric_bound E ((N : ℝ)*C)
    (2048/2401 : ℝ) (mul_nonneg (Nat.cast_nonneg N) hC) (by norm_num) (by norm_num) hgeom
  exact he.mono fun ω hω => hω.mono fun k hk j hj => by
    apply lt_of_not_ge
    intro hbad
    exact hk (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,hbad⟩⟩)

lemma dyadic_fourth_moment_eventually_small
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ k j, Integrable (fun ω =>
      (X (brownianDyadicGrid k (j+1)) ω-X (brownianDyadicGrid k j) ω)^4) P)
    (hb : ∀ k j, (∫ ω,
      (X (brownianDyadicGrid k (j+1)) ω-X (brownianDyadicGrid k j) ω)^4 ∂P) ≤ C*(1/4 : ℝ)^k) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ᶠ k in atTop, ∀ j, j < N*2^k →
      ‖X (brownianDyadicGrid k (j+1)) ω-X (brownianDyadicGrid k j) ω‖ < (7/8 : ℝ)^k := by
  rw [ae_all_iff]
  intro N
  exact finite_grid_fourth_moment_eventually_small _ N C hC
    (fun k j _ => hi k j) (fun k j _ => hb k j)

end LaguerreGeneral.Internal
