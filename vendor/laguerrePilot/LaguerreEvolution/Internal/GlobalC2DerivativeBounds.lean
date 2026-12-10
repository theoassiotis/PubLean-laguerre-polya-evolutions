module

public import LaguerreEvolution.Internal.CompactVectorBounds
public import LaguerreEvolution.Internal.C2BoundedCutoff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! Closure rules for actual globally bounded derivatives through order two. -/

@[expose] public section

open Set
open scoped NNReal BigOperators

namespace LaguerreGeneral.Internal

/-- One deterministic cap for the actual value and first two Fréchet derivatives. -/
def GlobalC2Bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ (C : ℝ)

lemma globalC2Bounded_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) : GlobalC2Bounded (fun _ : E => c) := by
  refine ⟨‖c‖₊, ?_⟩
  intro m hm x
  cases m with
  | zero => simp only [norm_iteratedFDeriv_zero, coe_nnnorm, le_refl]
  | succ m => simp [iteratedFDeriv_succ_const]

lemma globalC2Bounded_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfb : GlobalC2Bounded f) (hgb : GlobalC2Bounded g) :
    GlobalC2Bounded (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  refine ⟨4*C*D, ?_⟩
  intro m hm x
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (m-i) g x‖ :=
      norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast hm)
    _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * (C : ℝ) * (D : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have him : i ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      gcongr
      · exact hC i (him.trans hm) x
      · exact hD (m-i) ((Nat.sub_le _ _).trans hm) x
    _ ≤ _ := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]
      interval_cases m <;> norm_num [Finset.sum_range_succ] <;>
        nlinarith only [mul_nonneg C.property D.property]

lemma globalC2Bounded_comp_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → ℝ) (hf : ContDiff ℝ 2 f) (hb : GlobalC2Bounded f) (L : E →L[ℝ] F) :
    GlobalC2Bounded (f ∘ L) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C * (1 + ‖L‖₊)^2, ?_⟩
  intro m hm x
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast hm)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m f (L x)‖ * ∏ _i : Fin m, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (C : ℝ) * ‖L‖^m := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact hC m hm _
    _ ≤ _ := by
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, coe_nnnorm]
      apply mul_le_mul_of_nonneg_left _ C.property
      have hL := norm_nonneg L
      interval_cases m <;> norm_num only [pow_zero, pow_one, Nat.reducePow] <;> nlinarith only [hL, sq_nonneg ‖L‖]

lemma globalC2Bounded_sum {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] (f : α → E → ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a))
    (hb : ∀ a, GlobalC2Bounded (f a)) : GlobalC2Bounded (fun x => ∑ a, f a x) := by
  classical
  choose C hC using hb
  refine ⟨∑ a, C a, ?_⟩
  intro m hm x
  rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ)
    (fun a _ => ((hf a).of_le (by exact_mod_cast hm)).contDiffAt)]
  calc
    _ ≤ ∑ a, ‖iteratedFDeriv ℝ m (f a) x‖ := norm_sum_le _ _
    _ ≤ ∑ a, (C a : ℝ) := Finset.sum_le_sum fun a _ => hC a m hm x
    _ = _ := by simp only [NNReal.coe_sum]

lemma globalC2Bounded_prod {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) (f : α → E → ℝ) (hf : ∀ a ∈ s, ContDiff ℝ 2 (f a))
    (hb : ∀ a ∈ s, GlobalC2Bounded (f a)) : GlobalC2Bounded (fun x => ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using globalC2Bounded_const (E := E) 1
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf hb
    simpa only [Finset.prod_insert ha] using
      globalC2Bounded_mul (f a) (fun x => ∏ b ∈ s, f b x) hf.1
        (contDiff_prod hf.2) hb.1 (ih hf.2 hb.2)

lemma globalC2Bounded_scalar (f : ℝ → ℝ)
    (C₀ C₁ C₂ : ℝ≥0) (h₀ : ∀ x, ‖f x‖ ≤ (C₀ : ℝ))
    (h₁ : ∀ x, ‖deriv f x‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ (C₂ : ℝ)) : GlobalC2Bounded f := by
  refine ⟨C₀+C₁+C₂, ?_⟩
  intro m hm x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp only [NNReal.coe_add]
  interval_cases m
  · simpa only [iteratedDeriv_zero] using (h₀ x).trans (by linarith [C₁.property, C₂.property] : (C₀ : ℝ) ≤ C₀+C₁+C₂)
  · simpa only [iteratedDeriv_one] using (h₁ x).trans (by linarith [C₀.property, C₂.property] : (C₁ : ℝ) ≤ C₀+C₁+C₂)
  · exact (h₂ x).trans (by linarith [C₀.property, C₁.property])

lemma globalC2Bounded_scalar_compactSupport (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) : GlobalC2Bounded f := by
  obtain ⟨C₀,h₀⟩ := continuous_compactSupport_real_bound f hf.continuous hs
  obtain ⟨C₁,h₁⟩ := continuous_compactSupport_real_bound (deriv f)
    (by simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)) hs.deriv
  have hs₂ : HasCompactSupport (iteratedDeriv 2 f) := by
    rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hs.deriv.deriv
  obtain ⟨C₂,h₂⟩ := continuous_compactSupport_real_bound _ (hf.continuous_iteratedDeriv' 2) hs₂
  exact globalC2Bounded_scalar f C₀ C₁ C₂ h₀ h₁ h₂

lemma globalC2Bounded_vector_derivative_bounds (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hb : GlobalC2Bounded f) :
    ∃ C₁ C₂ : ℝ≥0, (∀ x i, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ)) ∧
      (∀ x i j, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ)) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,C,?_,?_⟩
  · intro x i
    change ‖fderiv ℝ f x (Pi.single i (1 : ℝ))‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ f x‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 f x‖ := by rw [norm_iteratedFDeriv_one]; simp only [Pi.norm_single, norm_one, mul_one]
      _ ≤ _ := hC 1 (by decide) x
  · intro x i j
    change ‖fderiv ℝ (fderiv ℝ f) x (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) x (Pi.single i 1)‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ := by
        exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) x) (Pi.single i (1 : ℝ))) (norm_nonneg (Pi.single j (1 : ℝ) : Fin n → ℝ))
      _ = ‖iteratedFDeriv ℝ 2 f x‖ := by
        simp only [Pi.norm_single, norm_one, mul_one]
        rw [← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]
      _ ≤ _ := hC 2 (by decide) x

end LaguerreGeneral.Internal
