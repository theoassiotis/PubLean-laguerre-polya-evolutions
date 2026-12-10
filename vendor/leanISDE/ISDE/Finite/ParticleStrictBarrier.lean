import ISDE.Finite.LogVandermondeBarrier
import ISDE.Finite.ParticleLogGenerator

/-! A single barrier for loss of strict order or positivity in the finite
closed chamber. The logarithmic Vandermonde and the sum of logarithmic
coordinates have a common lower bound for their generator. -/

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace ISDE.Finite

open ISDE.Approximation

variable {N : ℕ}

/-- A positive value detects strict order and positivity on the closed chamber. -/
noncomputable def strictBarrierProduct (z : Fin N → ℝ) : ℝ :=
  descendingVandermonde z * ∏ i, z i

theorem continuous_strictBarrierProduct : Continuous (strictBarrierProduct (N := N)) :=
  contDiff_descendingVandermonde.continuous.mul
    (continuous_finsetProd _ fun i _ => continuous_apply i)

theorem strictBarrierProduct_nonneg (z : WFin N) : 0 ≤ strictBarrierProduct z.val := by
  apply mul_nonneg _ (Finset.prod_nonneg fun i _ => z.property.2 i)
  rw [descendingVandermonde_eq_product]
  exact Finset.prod_nonneg fun i _ =>
    Finset.prod_nonneg fun j hj => sub_nonneg.mpr (z.property.1 (Finset.mem_Ioi.mp hj).le)

theorem strictBarrierProduct_pos_iff (z : WFin N) :
    0 < strictBarrierProduct z.val ↔ z.val ∈ strictPositiveFiniteChamber N := by
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · apply z.property.1.strictAnti_of_injective
      by_contra hinj
      unfold strictBarrierProduct at hp
      rw [descendingVandermonde_eq_zero_of_not_injective _ hinj, zero_mul] at hp
      exact (lt_irrefl _ hp)
    · intro i
      by_contra hi
      have hz : z.val i = 0 := le_antisymm (le_of_not_gt hi) (z.property.2 i)
      have hz' : (∏ j, z.val j) = 0 := Finset.prod_eq_zero (mem_univ i) hz
      unfold strictBarrierProduct at hp
      rw [hz', mul_zero] at hp
      exact (lt_irrefl _ hp)
  · exact fun hz => mul_pos (descendingVandermonde_pos hz.1) (Finset.prod_pos fun i _ => hz.2 i)

private theorem log_strictBarrierProduct (z : Fin N → ℝ)
    (hz : z ∈ strictPositiveFiniteChamber N) :
    Real.log (strictBarrierProduct z) =
      Real.log (descendingVandermonde z) + particleLogPhase (fun _ => 1) 0 z := by
  unfold strictBarrierProduct
  rw [Real.log_mul (descendingVandermonde_pos hz.1).ne'
    (Finset.prod_pos fun i _ => hz.2 i).ne', Real.log_prod (fun i _ => (hz.2 i).ne')]
  simp [particleLogPhase]

theorem contDiffAt_log_strictBarrierProduct (z : Fin N → ℝ)
    (hz : z ∈ strictPositiveFiniteChamber N) :
    ContDiffAt ℝ ∞ (Real.log ∘ strictBarrierProduct) z := by
  have hF : ContDiff ℝ ∞ (strictBarrierProduct (N := N)) :=
    contDiff_descendingVandermonde.mul (by
      have h (s : Finset (Fin N)) : ContDiff ℝ ∞ (fun z : Fin N → ℝ => ∏ i ∈ s, z i) := by
        induction s using Finset.induction with
        | empty => simpa using (contDiff_const (c := (1:ℝ)))
        | insert i s hi ih =>
          simp_rw [Finset.prod_insert hi]
          exact (ContinuousLinearMap.proj (R := ℝ) i).contDiff.mul ih
      exact h univ)
  exact hF.contDiffAt.log (mul_pos (descendingVandermonde_pos hz.1)
    (Finset.prod_pos fun i _ => hz.2 i)).ne'

/-- The chamber generator is additive on tests that are C² at the row. -/
theorem unscaledInteractingGenerator_add_at (η : ℝ) {f g : (Fin N → ℝ) → ℝ}
    {x : Fin N → ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    unscaledInteractingGenerator η (fun z => f z + g z) x =
      unscaledInteractingGenerator η f x + unscaledInteractingGenerator η g x := by
  rw [unscaledInteractingGenerator, unscaledInteractingGenerator, unscaledInteractingGenerator, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hu : ContDiffAt ℝ 2 (fun y => Function.update x i y) (x i) :=
    ((contDiff_update_coordinate x i).of_le (by simp)).contDiffAt
  have he : Function.update x i (x i) = x := Function.update_eq_self _ _
  have hf' : ContDiffAt ℝ 2 (fun y => f (Function.update x i y)) (x i) := by
    exact ContDiffAt.comp (x i) (he.symm ▸ hf) hu
  have hg' : ContDiffAt ℝ 2 (fun y => g (Function.update x i y)) (x i) := by
    exact ContDiffAt.comp (x i) (he.symm ▸ hg) hu
  rw [iteratedDeriv_fun_add hf' hg', deriv_fun_add (hf'.differentiableAt (by norm_num))
    (hg'.differentiableAt (by norm_num))]
  ring

theorem unscaledInteractingGenerator_const_sub (η c : ℝ) (f : (Fin N → ℝ) → ℝ)
    (z : Fin N → ℝ) :
    unscaledInteractingGenerator η (fun u => c - f u) z =
      -unscaledInteractingGenerator η f z := by
  simp only [unscaledInteractingGenerator, iteratedDeriv_const_sub (by norm_num : 0 < (2:ℕ)),
    iteratedDeriv_neg, deriv_const_sub, mul_neg, ← neg_add, Finset.sum_neg_distrib]

private theorem pairRatio_sum_nonneg (x : Fin N → ℝ) (hinj : Function.Injective x) :
    (∑ i, ∑ j, if j = i then (0:ℝ) else x j / (x i-x j)) ≥ -((N:ℝ)*N)/2 := by
  let A (i j : Fin N) := if j = i then (0:ℝ) else x j / (x i-x j)
  have hA (i j : Fin N) : -1 ≤ A i j + A j i := by
    by_cases h : j = i
    · simp [A,h]
    · have h' : i ≠ j := Ne.symm h
      simp only [A, ite_eq_right h, ite_eq_right h']
      have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h' => h (hinj h').symm)
      rw [show x j - x i = -(x i - x j) by ring, div_neg, ← sub_eq_add_neg, ← sub_div,
        show x j - x i = -(x i - x j) by ring, neg_div, div_self hne]
  have hsum : -((N:ℝ)*N) ≤ ∑ i, ∑ j, (A i j + A j i) := by
    have hl := Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun i _ =>
      Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun j _ => hA i j))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one] using hl
  simp only [Finset.sum_add_distrib] at hsum
  have hcomm : (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j := Finset.sum_comm
  rw [hcomm] at hsum
  change -((N:ℝ)*N)/2 ≤ ∑ i, ∑ j, A i j
  linarith

/-- The finite logarithmic barrier for strict order and positivity has a
state-independent lower bound on the generator over the strict chamber. -/
theorem strictBarrierGenerator_lower (η : ℝ) (x : Fin N → ℝ)
    (hx : x ∈ strictPositiveFiniteChamber N) :
    vandermondeEigenvalue η N - (N:ℝ)*(η/2+1/2) - ((N:ℝ)*N)/2 ≤
      unscaledInteractingGenerator η (Real.log ∘ strictBarrierProduct) x := by
  let f := Real.log ∘ (descendingVandermonde : (Fin N → ℝ) → ℝ)
  let g := particleLogPhase (fun _ => (1:ℝ)) (0 : Fin N → ℝ)
  have hfg : (Real.log ∘ strictBarrierProduct) =ᶠ[𝓝 x] (fun z => f z + g z) := by
    filter_upwards [(isOpen_strictPositiveFiniteChamber N).mem_nhds hx] with z hz
    exact log_strictBarrierProduct z hz
  have hf : ContDiffAt ℝ 2 f x :=
    (contDiff_descendingVandermonde.contDiffAt.log (descendingVandermonde_pos hx.1).ne').of_le
      (by simp)
  have hg : ContDiffAt ℝ 2 g x := (contDiffAt_particleLogPhase _ _ hx).of_le (by simp)
  rw [unscaledInteractingGenerator_congr_of_eventuallyEq η hfg, unscaledInteractingGenerator_add_at η hf hg]
  have hfL := vandermondeEigenvalue_le_unscaledInteractingGenerator_log η x hx.1
  change _ ≤ unscaledInteractingGenerator η f x + unscaledInteractingGenerator η g x
  have hgi : unscaledInteractingGenerator η g x = particleLogDirectionalDrift η (fun _ => 1) x :=
    unscaledInteractingGenerator_particleLogPhase _ _ _ hx
  have hr (i : Fin N) : unscaledParticleLogDrift η x i =
      -(η / 2 + 1 / 2) + 1 / (2 * x i) +
        ∑ j, if j = i then 0 else x j / (x i-x j) := by
    have hi := (hx.2 i).ne'
    unfold unscaledParticleLogDrift unscaledInteractingDrift
    rw [add_div, add_div, Finset.sum_div]
    have hterm (j : Fin N) : interaction x i j / x i = if j=i then 0 else x j/(x i-x j) := by
      by_cases hj : j=i
      · simp [interaction,hj]
      · simp only [interaction,ite_eq_right hj]
        rw [mul_div_assoc, mul_div_cancel_left₀ _ hi]
    simp_rw [hterm]
    field_simp [hi]
    ring
  have hR := pairRatio_sum_nonneg x hx.1.injective
  have hPos : 0 ≤ ∑ i : Fin N, 1 / (2 * x i) :=
    Finset.sum_nonneg fun i _ => div_nonneg zero_le_one
      (mul_nonneg (by norm_num) (hx.2 i).le)
  rw [hgi]
  unfold particleLogDirectionalDrift
  simp only [one_mul, hr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_neg]
  linarith

end ISDE.Finite
