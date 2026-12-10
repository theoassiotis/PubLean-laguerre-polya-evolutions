module

public import LaguerreEvolution.Internal.EndpointSymmetricOccupationTest
public import LaguerreEvolution.Internal.JacobiEndpointClusterBounds
public import LaguerreEvolution.Internal.SymmetricJacobiGeneratorExtension
import Mathlib.Tactic

/-! Actual finite-sum and permutation calculus for C² endpoint occupation tests.
All source-generator identities refer to the original coordinate operator.
Agreement with the continuous symmetric extension is asserted only at distinct
coordinate states. -/

@[expose] public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma endpoint_C2_comp_perm_contDiff (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (σ : Equiv.Perm (Fin n)) :
    ContDiff ℝ 2 (fun z => f (z ∘ σ)) :=
  hf.comp (contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin n => ℝ) (σ i)))

lemma endpoint_vectorPartial_comp_perm (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (i : Fin n) :
    vectorPartial (fun w => f (w ∘ σ)) i z = vectorPartial f (σ.symm i) (z ∘ σ) := by
  have hh := endpoint_C2_comp_perm_contDiff n f hf σ
  rw [endpoint_vectorPartial_line n _ z i ((hh.differentiable (by norm_num)).differentiableAt),
    endpoint_vectorPartial_line n f (z ∘ σ) (σ.symm i)
      ((hf.differentiable (by norm_num)).differentiableAt)]
  have heq (t : ℝ) : Function.update z i t ∘ σ = Function.update (z ∘ σ) (σ.symm i) t := by
    simpa only [Equiv.apply_symm_apply] using
      Function.update_comp_eq_of_injective z σ.injective (σ.symm i) t
  simp only [heq, Function.comp_apply, Equiv.apply_symm_apply]

lemma endpoint_vectorSecondPartial_comp_perm (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) (i : Fin n) :
    vectorSecondPartial (fun w => f (w ∘ σ)) i i z =
      vectorSecondPartial f (σ.symm i) (σ.symm i) (z ∘ σ) := by
  rw [endpoint_vectorSecondPartial_line n _ (endpoint_C2_comp_perm_contDiff n f hf σ),
    endpoint_vectorSecondPartial_line n f hf]
  have heq (t : ℝ) : Function.update z i t ∘ σ = Function.update (z ∘ σ) (σ.symm i) t := by
    simpa only [Equiv.apply_symm_apply] using
      Function.update_comp_eq_of_injective z σ.injective (σ.symm i) t
  simp only [heq, Function.comp_apply, Equiv.apply_symm_apply]

lemma endpoint_vectorPartial_sum {α : Type*} [Fintype α] (n : ℕ)
    (f : α → (Fin n → ℝ) → ℝ) (hf : ∀ a, Differentiable ℝ (f a))
    (z : Fin n → ℝ) (i : Fin n) :
    vectorPartial (fun w => ∑ a, f a w) i z = ∑ a, vectorPartial (f a) i z := by
  unfold vectorPartial
  rw [fderiv_fun_sum (fun a _ => (hf a).differentiableAt)]
  simp only [sum_apply]

lemma endpoint_vectorSecondPartial_sum {α : Type*} [Fintype α] (n : ℕ)
    (f : α → (Fin n → ℝ) → ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a))
    (z : Fin n → ℝ) (i j : Fin n) :
    vectorSecondPartial (fun w => ∑ a, f a w) i j z = ∑ a, vectorSecondPartial (f a) i j z := by
  have heq : fderiv ℝ (fun w => ∑ a, f a w) = fun w => ∑ a, fderiv ℝ (f a) w := by
    funext w
    exact fderiv_fun_sum (fun a _ => ((hf a).differentiable (by norm_num)).differentiableAt)
  unfold vectorSecondPartial
  rw [heq, fderiv_fun_sum (fun a _ =>
    (((hf a).fderiv_right (by norm_num) : ContDiff ℝ 1 (fderiv ℝ (f a))).differentiable
      (by norm_num)).differentiableAt)]
  simp only [sum_apply]

lemma endpoint_C2_coordinate_rate_comp_perm (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (σ : Equiv.Perm (Fin n))
    (z : Fin n → ℝ) :
    ((∑ i, vectorPartial (fun w => f (w ∘ σ)) i z * jacobiItoDrift n a b θ z i) +
      ∑ i, 2 * z i * (1 - z i) * vectorSecondPartial (fun w => f (w ∘ σ)) i i z) =
    ((∑ i, vectorPartial f i (z ∘ σ) * jacobiItoDrift n a b θ (z ∘ σ) i) +
      ∑ i, 2 * (z ∘ σ) i * (1 - (z ∘ σ) i) * vectorSecondPartial f i i (z ∘ σ)) := by
  simp only [endpoint_vectorPartial_comp_perm n f hf, endpoint_vectorSecondPartial_comp_perm n f hf]
  congr 1
  · refine Fintype.sum_equiv σ.symm _ _ (fun i => ?_)
    have hb : jacobiItoDrift n a b θ (z ∘ σ) (σ.symm i) = jacobiItoDrift n a b θ z i := by
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using
        jacobiItoDrift_permutation n a b θ z σ (σ.symm i)
    rw [hb]
  · refine Fintype.sum_equiv σ.symm _ _ (fun i => ?_)
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

lemma endpoint_C2_coordinate_rate_sum {α : Type*} [Fintype α] (n : ℕ) (a b θ : ℝ)
    (f : α → (Fin n → ℝ) → ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a))
    (z : Fin n → ℝ) :
    ((∑ i, vectorPartial (fun w => ∑ c, f c w) i z * jacobiItoDrift n a b θ z i) +
      ∑ i, 2 * z i * (1 - z i) * vectorSecondPartial (fun w => ∑ c, f c w) i i z) =
    ∑ c, ((∑ i, vectorPartial (f c) i z * jacobiItoDrift n a b θ z i) +
      ∑ i, 2 * z i * (1 - z i) * vectorSecondPartial (f c) i i z) := by
  simp only [endpoint_vectorPartial_sum n f (fun c => (hf c).differentiable (by norm_num)),
    endpoint_vectorSecondPartial_sum n f hf, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset α))]
  congr 1
  exact Finset.sum_comm

lemma endpointSymmetricOccupationTest_extension_eq_sum_source_rates (r k : ℕ) (a b θ ε δ : ℝ)
    (z : Fin (r + k) → ℝ) (hz : Function.Injective z) :
    symmetricJacobiGeneratorExtension (r + k) a b θ (endpointSymmetricOccupationTest r k ε δ) z =
    ∑ σ : Equiv.Perm (Fin (r + k)),
      ((∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i (z ∘ σ) *
          jacobiItoDrift (r + k) a b θ (z ∘ σ) i) +
        ∑ i, 2 * (z ∘ σ) i * (1 - (z ∘ σ) i) *
          vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i (z ∘ σ)) := by
  rw [symmetricJacobiGeneratorExtension_eq_coordinate_rate (r + k) a b θ _
    (endpointSymmetricOccupationTest_contDiff r k ε δ)
    (fun σ x => endpointSymmetricOccupationTest_perm r k ε δ x σ) z hz]
  unfold endpointSymmetricOccupationTest
  rw [endpoint_C2_coordinate_rate_sum (r + k) a b θ _
    (fun σ => endpoint_C2_comp_perm_contDiff (r + k) _
      (endpointOccupationProductTest_contDiff r k ε δ) σ)]
  apply Finset.sum_congr rfl
  intro σ _
  exact endpoint_C2_coordinate_rate_comp_perm (r + k) a b θ _
    (endpointOccupationProductTest_contDiff r k ε δ) σ z

lemma endpoint_C2_coordinate_rate_eq_Ito_rate (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (hz : z ∈ Icc (0 : Fin n → ℝ) 1) :
    ((∑ i, vectorPartial f i z * jacobiItoDrift n a b θ z i) +
      ∑ i, 2 * z i * (1 - z i) * vectorSecondPartial f i i z) =
    ((∑ i, vectorPartial f i z * jacobiItoDrift n a b θ z i) +
      (1 / 2 : ℝ) * ∑ i, vectorSecondPartial f i i z * jacobiItoDiffusion (z i) ^ 2) := by
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [jacobiItoDiffusion_sq (z i) ⟨hz.1 i, hz.2 i⟩]
  ring

lemma endpointSymmetricOccupationTest_extension_eq_sum_Ito_rates (r k : ℕ) (a b θ ε δ : ℝ)
    (z : Fin (r + k) → ℝ) (hz : Function.Injective z)
    (hzcube : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    symmetricJacobiGeneratorExtension (r + k) a b θ (endpointSymmetricOccupationTest r k ε δ) z =
    ∑ σ : Equiv.Perm (Fin (r + k)),
      ((∑ i, vectorPartial (endpointOccupationProductTest r k ε δ) i (z ∘ σ) *
          jacobiItoDrift (r + k) a b θ (z ∘ σ) i) +
        (1 / 2 : ℝ) * ∑ i, vectorSecondPartial (endpointOccupationProductTest r k ε δ) i i (z ∘ σ) *
          jacobiItoDiffusion ((z ∘ σ) i) ^ 2) := by
  rw [endpointSymmetricOccupationTest_extension_eq_sum_source_rates r k a b θ ε δ z hz]
  apply Finset.sum_congr rfl
  intro σ _
  exact endpoint_C2_coordinate_rate_eq_Ito_rate (r + k) a b θ _ (z ∘ σ)
    ⟨fun i => hzcube.1 (σ i), fun i => hzcube.2 (σ i)⟩

end LaguerreGeneral.Internal
