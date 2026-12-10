module

public import InverseWishart.ProjectionProduct
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Nat.Factorial.Basic

/-! Successive integration of the unobserved coordinates of a finite projection process. -/

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory

namespace InverseWishart

theorem integrable_bounded_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ B) :
    Integrable (fun x => g x * f x) μ := by
  have hi : Integrable (fun x => B * ‖f x‖) μ := hf.norm.const_mul B
  refine hi.mono (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs (B * ‖f x‖)]
  exact (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)).trans (le_abs_self _)

private theorem integral_pi_cons {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {n : ℕ} (f : (Fin (n + 1) → X) → ℝ)
    (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) => μ)) :
    (∫ y, f y ∂(Measure.pi fun _ : Fin (n + 1) => μ)) =
      ∫ x : Fin n → X, (∫ z, f (Fin.cons z x) ∂μ) ∂(Measure.pi fun _ : Fin n => μ) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm
  have hm : MeasurePreserving e (μ.prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin (n + 1) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have he (p : X × (Fin n → X)) : e p = Fin.cons p.1 p.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hi := (hm.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hm.integral_comp']
  exact (integral_prod_symm _ hi).trans (by simp only [Function.comp_apply, he])

/-- Repeated projection marginalization, with a bounded test of the retained coordinates. -/
theorem integral_kernelDet_addNat_of_projection {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ) (N : ℕ)
    (hI : ∀ n, Integrable (kernelDet (n := n) K) (Measure.pi fun _ : Fin n => μ))
    (hstep : ∀ {n} (x : Fin n → X),
      (∫ z, kernelDet K (Fin.cons z x) ∂μ) = ((N : ℝ) - (n : ℝ)) * kernelDet K x)
    {r s : ℕ} (hrs : r + s ≤ N) {φ : (Fin r → X) → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    (∫ x : Fin (r + s) → X, φ (fun i => x (i.addNat s)) * kernelDet K x
      ∂(Measure.pi fun _ : Fin (r + s) => μ)) =
      ((N - r).descFactorial s : ℝ) *
        ∫ x, φ x * kernelDet K x ∂(Measure.pi fun _ : Fin r => μ) := by
  induction s with
  | zero =>
    simp only [Nat.add_zero, Fin.addNat_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul]
  | succ s ih =>
    let f : (Fin (r + (s + 1)) → X) → ℝ :=
      fun x => φ (fun i => x (i.addNat (s + 1))) * kernelDet K x
    have hf : Integrable f (Measure.pi fun _ : Fin (r + (s + 1)) => μ) :=
      integrable_bounded_mul (hI _) (hφ.comp <| measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
        (fun x => hB _)
    have htail (z : X) (x : Fin (r + s) → X) (i : Fin r) :
        Fin.cons (α := fun _ => X) z x (i.addNat (s + 1)) = x (i.addNat s) := by
      rw [show i.addNat (s + 1) = (i.addNat s).succ from Fin.ext rfl, Fin.cons_succ]
    change (∫ x, f x ∂(Measure.pi fun _ : Fin (r + (s + 1)) => μ)) = _
    refine (integral_pi_cons μ f hf).trans ?_
    have hiter (x : Fin (r + s) → X) :
        (∫ z, f (Fin.cons z x) ∂μ) =
          ((N : ℝ) - ↑(r + s)) * (φ (fun i => x (i.addNat s)) * kernelDet K x) := by
      simp only [f, htail, integral_const_mul, hstep]
      change (φ _) * (((N : ℝ) - ((r + s : ℕ) : ℝ)) * kernelDet K x) = _
      ring
    have hs : r + s ≤ N := by omega
    have he : ((N : ℝ) - ↑(r + s)) = ((N - r - s : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hs, show N - (r + s) = N - r - s by omega]
    simp only [hiter]
    calc
      _ = ((N : ℝ) - ↑(r + s)) *
          ∫ x : Fin (r + s) → X, φ (fun i => x (i.addNat s)) * kernelDet K x
            ∂(Measure.pi fun _ : Fin (r + s) => μ) := integral_const_mul _ _
      _ = _ := by rw [ih hs, he, Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]

end InverseWishart
