import GLNSpde.Finite.GLCoreSymmetricOrbit
import GLNSpde.Finite.GLSymmetricCoreCutoffOrbit
import ISDE.Finite.MatrixAffineOrbitSymmetry
import ISDE.Intertwiners.OrbitGraphCore

/-! The invariant finite chamber generator core in Proposition 2.1 of
arXiv:2605.06429v1. The graph-core criterion is the checked criterion
used for the corresponding statement in ISDE Proposition 3.7. -/

noncomputable section

open Set Matrix
open scoped ContDiff Matrix.Norms.L2Operator ZeroAtInfty

namespace GLNSpde
open ISDE ISDE.Finite
open CauchyMoments (hermitianDiagonal)

/-- For every positive physical rank and every real drift, the exact smooth
compactly supported symmetric restrictions form a graph core of the actual
closed-chamber finite GL semigroup. -/
theorem glFiniteISDESemigroup_isGeneratorCore_symmetric (θ : ℝ) (n : ℕ) :
    IsGeneratorCore (glFiniteISDESemigroup_isFeller θ n).operator
      (finiteSymmetricCoreTests (n+1)) := by
  let F := glFiniteISDESemigroup_isFeller θ n
  obtain ⟨μ, h0, hμ⟩ := exists_glMatrix_identity_law (n+1) θ
  refine isGeneratorCore_of_dense_orbit_graphClosure F.operator F.norm_operator_apply_le
    F.continuous_operator F.operator_add F.operator_zero (finiteSymmetricCoreTests (n+1))
    (glFiniteSymmetricCoreTests_le_generatorDomain θ n) (matrixInvariantDiagonalTests (n+1))
    (dense_matrixInvariantDiagonalTests (n+1)) ?_
  rintro _ ⟨f, hf, hfK, hfI, rfl⟩
  let a := invariantDiagonalTestC0 f hf.continuous hfK
  let q := f ∘ hermitianDiagonal
  have hq : ContDiff ℝ 2 q := hf.comp (hermitianDiagonalCLM (n+1)).contDiff
  have hqK : HasCompactSupport q := hasCompactSupport_comp_hermitianDiagonal hfK
  have hqS (σ : Equiv.Perm (Fin (n+1))) (z : Fin (n+1) → ℝ) : q (z ∘ σ) = q z := by
    change f (hermitianDiagonal (z ∘ σ)) = f (hermitianDiagonal z)
    rw [← hermitianConjugate_matrixPermutationUnitary_diagonal, hfI]
  let b := glSymmetricGeneratorC0 θ q hq hqS hqK
  have hab : HasGeneratorValue F.operator a b :=
    glFiniteISDESemigroup_hasGeneratorValue_symmetric_C2 θ hq hqS hqK
  refine ⟨b, hab, fun t => ?_⟩
  obtain ⟨u, hu, huS, hval, hD⟩ := exists_glCoreSymmetricOrbit θ h0 hμ t f hf hfK hfI
  have hcomm (s : Time) : (F.operator s).comp (F.operator t) = (F.operator t).comp (F.operator s) := by
    calc
      _ = F.operator (s + t) := (F.operator_add s t).symm
      _ = F.operator (t + s) := congrArg F.operator (add_comm s t)
      _ = _ := F.operator_add t s
  have hgen := hab.intertwine (F.operator t) hcomm
  have hg := glSymmetricOrbit_generator_eq θ hu huS hval hgen
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v, hv, g, hvg, hvε, hgε⟩ := glFiniteSymmetricCoreTests_orbit_graph_approximation θ
    hu huS (F.operator t a) (F.operator t b) hval hg hD hε
  refine ⟨(v,g), ⟨hv,hvg⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨hvε, hgε⟩

/-- Both symmetric test-space conclusions of Proposition 2.1. The rank
variable is one less than the positive physical rank. -/
theorem proposition21_symmetricGeneratorCore (θ : ℝ) (n : ℕ) :
    IsGeneratorCore (glFiniteISDESemigroup_isFeller θ n).operator
      (finiteSymmetricCoreTests (n+1)) ∧
    (∀ ⦃f g : C₀(Draft.WPlus (n+1), ℝ)⦄, f ∈ finiteSymmetricCoreTests (n+1) →
      HasGeneratorValue (glFiniteISDESemigroup_isFeller θ n).operator f g →
      g ∈ finiteSymmetricCoreTests (n+1)) :=
  ⟨glFiniteISDESemigroup_isGeneratorCore_symmetric θ n,
    by
      intro f g hf hg
      exact glFiniteSymmetricCoreTests_generator_invariant θ hf hg⟩

end GLNSpde
