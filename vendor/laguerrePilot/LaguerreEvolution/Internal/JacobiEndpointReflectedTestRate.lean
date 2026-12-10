module

public import LaguerreEvolution.Internal.JacobiEndpointTestRateBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! Actual source-generator reflection for mirrored symmetric endpoint tests.
Reflection acts on the test function and retains the same source process and
original drivers; no reflected stochastic construction is required. -/

@[expose] public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

def jacobiCubeComplement (n : ℕ) (z : Fin n → ℝ) : Fin n → ℝ := fun i => 1 - z i

lemma jacobiCubeComplement_contDiff (n : ℕ) : ContDiff ℝ 2 (jacobiCubeComplement n) := by
  unfold jacobiCubeComplement
  fun_prop

lemma jacobiCubeComplement_cube (n : ℕ) (z : Fin n → ℝ)
    (hz : z ∈ Icc (0 : Fin n → ℝ) 1) : jacobiCubeComplement n z ∈ Icc (0 : Fin n → ℝ) 1 := by
  constructor
  · intro i
    exact sub_nonneg.mpr (hz.2 i)
  · intro i
    change 1 - z i ≤ (1 : ℝ)
    have hi : (0 : ℝ) ≤ z i := hz.1 i
    linarith only [hi]

lemma jacobiCubeComplement_injective (n : ℕ) (z : Fin n → ℝ) (hz : Function.Injective z) :
    Function.Injective (jacobiCubeComplement n z) := by
  intro i j hij
  apply hz
  dsimp only [jacobiCubeComplement] at hij
  linarith only [hij]

lemma jacobiCubeComplement_update (n : ℕ) (z : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    jacobiCubeComplement n (Function.update z i t) = Function.update (jacobiCubeComplement n z) i (1 - t) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [jacobiCubeComplement, Function.update_self]
  · simp only [jacobiCubeComplement, Function.update_of_ne hji]

lemma endpoint_vectorPartial_comp_complement (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (z : Fin n → ℝ) (i : Fin n) :
    vectorPartial (fun w => f (jacobiCubeComplement n w)) i z = -vectorPartial f i (jacobiCubeComplement n z) := by
  have hg : ContDiff ℝ 2 (fun w => f (jacobiCubeComplement n w)) := hf.comp (jacobiCubeComplement_contDiff n)
  rw [endpoint_vectorPartial_line n _ z i ((hg.differentiable (by norm_num)).differentiableAt),
    endpoint_vectorPartial_line n f _ i ((hf.differentiable (by norm_num)).differentiableAt)]
  simp_rw [jacobiCubeComplement_update]
  have hh := congrFun (iteratedDeriv_comp_const_sub 1 (fun t => f (Function.update (jacobiCubeComplement n z) i t)) 1) (z i)
  simpa only [iteratedDeriv_one, pow_one, neg_smul, one_smul, jacobiCubeComplement] using hh

lemma endpoint_vectorSecondPartial_comp_complement (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (z : Fin n → ℝ) (i : Fin n) :
    vectorSecondPartial (fun w => f (jacobiCubeComplement n w)) i i z =
      vectorSecondPartial f i i (jacobiCubeComplement n z) := by
  have hg : ContDiff ℝ 2 (fun w => f (jacobiCubeComplement n w)) := hf.comp (jacobiCubeComplement_contDiff n)
  rw [endpoint_vectorSecondPartial_line n _ hg,
    endpoint_vectorSecondPartial_line n f hf]
  simp_rw [jacobiCubeComplement_update]
  have hh := congrFun (iteratedDeriv_comp_const_sub 2 (fun t => f (Function.update (jacobiCubeComplement n z) i t)) 1) (z i)
  simpa only [neg_one_sq, one_smul, jacobiCubeComplement] using hh

lemma endpoint_symmetric_comp_complement (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) z, f (z ∘ σ) = f z) :
    ∀ (σ : Equiv.Perm (Fin n)) z,
      f (jacobiCubeComplement n (z ∘ σ)) = f (jacobiCubeComplement n z) := by
  intro σ z
  exact hsym σ (jacobiCubeComplement n z)

lemma symmetricJacobiGeneratorExtension_complement (n : ℕ) (a b θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) z, f (z ∘ σ) = f z)
    (z : Fin n → ℝ) (hz : Function.Injective z) :
    symmetricJacobiGeneratorExtension n a b θ (fun w => f (jacobiCubeComplement n w)) z =
      symmetricJacobiGeneratorExtension n b a θ f (jacobiCubeComplement n z) := by
  have hg : ContDiff ℝ 2 (fun w => f (jacobiCubeComplement n w)) := hf.comp (jacobiCubeComplement_contDiff n)
  rw [symmetricJacobiGeneratorExtension_eq_coordinate_rate n a b θ _
    hg (endpoint_symmetric_comp_complement n f hsym) z hz,
    symmetricJacobiGeneratorExtension_eq_coordinate_rate n b a θ f hf hsym _
      (jacobiCubeComplement_injective n z hz)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [endpoint_vectorPartial_comp_complement n f hf z i]
    change _ = vectorPartial f i (jacobiCubeComplement n z) * jacobiItoDrift n b a θ (fun j => 1 - z j) i
    rw [jacobiItoDrift_complement]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [endpoint_vectorSecondPartial_comp_complement n f hf z i]
    dsimp only [jacobiCubeComplement]
    ring

noncomputable def endpointReflectedSymmetricOccupationTest (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) : ℝ :=
  endpointSymmetricOccupationTest r k ε δ (jacobiCubeComplement (r + k) z)

lemma endpointReflectedSymmetricOccupationTest_contDiff (r k : ℕ) (ε δ : ℝ) :
    ContDiff ℝ 2 (endpointReflectedSymmetricOccupationTest r k ε δ) :=
  (endpointSymmetricOccupationTest_contDiff r k ε δ).comp (jacobiCubeComplement_contDiff (r + k))

lemma endpointReflectedSymmetricOccupationTest_perm (r k : ℕ) (ε δ : ℝ) :
    ∀ (σ : Equiv.Perm (Fin (r + k))) z,
      endpointReflectedSymmetricOccupationTest r k ε δ (z ∘ σ) =
        endpointReflectedSymmetricOccupationTest r k ε δ z :=
  endpoint_symmetric_comp_complement (r + k) _ (fun σ z => endpointSymmetricOccupationTest_perm r k ε δ z σ)

lemma endpointReflectedSymmetricOccupationTest_bounds (r k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (z : Fin (r + k) → ℝ) (hzcube : z ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    0 ≤ endpointReflectedSymmetricOccupationTest r k ε δ z ∧
      endpointReflectedSymmetricOccupationTest r k ε δ z ≤
        (Fintype.card (Equiv.Perm (Fin (r + k))) : ℝ) * ε :=
  endpointSymmetricOccupationTest_bounds r k ε hε δ _ (jacobiCubeComplement_cube (r + k) z hzcube).1

lemma endpointReflectedSymmetricOccupationTest_generator (r k : ℕ) (a b θ ε δ : ℝ)
    (z : Fin (r + k) → ℝ) (hz : Function.Injective z) :
    symmetricJacobiGeneratorExtension (r + k) a b θ (endpointReflectedSymmetricOccupationTest r k ε δ) z =
      symmetricJacobiGeneratorExtension (r + k) b a θ (endpointSymmetricOccupationTest r k ε δ)
        (jacobiCubeComplement (r + k) z) :=
  symmetricJacobiGeneratorExtension_complement (r + k) a b θ _
    (endpointSymmetricOccupationTest_contDiff r k ε δ)
    (fun σ w => endpointSymmetricOccupationTest_perm r k ε δ w σ) z hz

lemma jacobiItoDrift_sum_abs_complement (n : ℕ) (a b θ : ℝ) (z : Fin n → ℝ) :
    (∑ i, |jacobiItoDrift n b a θ (jacobiCubeComplement n z) i|) =
      ∑ i, |jacobiItoDrift n a b θ z i| := by
  change (∑ i, |jacobiItoDrift n b a θ (fun j => 1 - z j) i|) = _
  simp_rw [jacobiItoDrift_complement, abs_neg]

lemma endpointReflectedSymmetricOccupationTest_uniform_generator_lower (r k : ℕ) (a b θ δ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ z : Fin (r + k) → ℝ,
      z ∈ Icc (0 : Fin (r + k) → ℝ) 1 → Function.Injective z →
      (2 * θ * (r : ℝ) * (b + (r : ℝ) - 1)) *
        (∑ σ : Equiv.Perm (Fin (r + k)),
          deriv (endpointOccupationPsi ε) (endpointClusterSum r (jacobiCubeComplement (r + k) z ∘ σ)) *
            endpointOccupationChi δ (endpointClusterSum r (jacobiCubeComplement (r + k) z ∘ σ)) *
              endpointOccupationExternal r k δ (jacobiCubeComplement (r + k) z ∘ σ)) -
        2 * (∑ σ : Equiv.Perm (Fin (r + k)),
          |endpointClusterSum r (jacobiCubeComplement (r + k) z ∘ σ) *
            iteratedDeriv 2 (endpointOccupationPsi ε) (endpointClusterSum r (jacobiCubeComplement (r + k) z ∘ σ))| *
              endpointOccupationChi δ (endpointClusterSum r (jacobiCubeComplement (r + k) z ∘ σ)) *
                endpointOccupationExternal r k δ (jacobiCubeComplement (r + k) z ∘ σ)) -
        ε * (C : ℝ) * (1 + ∑ i, |jacobiItoDrift (r + k) a b θ z i|) ≤
      symmetricJacobiGeneratorExtension (r + k) a b θ (endpointReflectedSymmetricOccupationTest r k ε δ) z := by
  obtain ⟨C, hC⟩ := endpointSymmetricOccupationTest_uniform_generator_lower r k b a θ δ hθ hδ
  refine ⟨C, ?_⟩
  intro ε hε z hzcube hz
  have hh := hC ε hε _ (jacobiCubeComplement_cube (r + k) z hzcube) (jacobiCubeComplement_injective (r + k) z hz)
  rw [jacobiItoDrift_sum_abs_complement] at hh
  rw [endpointReflectedSymmetricOccupationTest_generator r k a b θ ε δ z hz]
  exact hh

end LaguerreGeneral.Internal
