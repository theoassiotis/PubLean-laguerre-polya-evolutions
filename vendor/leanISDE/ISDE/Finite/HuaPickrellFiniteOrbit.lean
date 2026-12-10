import ISDE.Finite.HuaPickrellInvariantTests
import ISDE.Finite.HuaPickrellMatrixAffineOrbit
import ISDE.Finite.HuaPickrellMatrixAttraction
import ISDE.Finite.HuaPickrellMatrixSpectralLaw
import ISDE.Finite.MatrixAffineOrbitSymmetry
import ISDE.Intertwiners.FellerKernel

/-! The actual matrix affine law gives the finite generator orbits and the
finite equilibrium convergence used in the proof of Theorem 5.3. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix.Norms.L2Operator NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE.Finite

open CauchyMoments (hermitianConjugate hermitianDiagonal)
open LaguerreGeneral.Internal
open MatrixBougerol.Equation6TransitionKernel
open OrbitalBeta.Draft

private theorem exists_huaPickrellMatrixComparison (s : ℂ) (n : ℕ) :
    ∃ κ : Time → Kernel (Hermitian (n + 1)) (Hermitian (n + 1)),
      (∀ t H, (κ t H).map huaPickrellMatrixRow =
        (huaPickrellFiniteSemigroup s n).kernel t (huaPickrellMatrixRow H)) ∧
      (∀ t (f : Hermitian (n + 1) → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
        let u := huaPickrellMatrixDiagonalOrbit κ t f
        ContDiff ℝ 2 u ∧ ∀ i,
          Tendsto (fun x : Row (n + 1) => (1 + ‖x.val‖) * ‖vectorPartial u i x.val‖)
            (cocompact (Row (n + 1))) (𝓝 0)) ∧
      ∀ (hs : (-1 / 2 : ℝ) < s.re) (x : Row (n + 1)),
        Tendsto (fun t : Time =>
          let _ := (huaPickrellFiniteSemigroup s n).markov t
          ((huaPickrellFiniteSemigroup s n).kernel t x).toProbabilityMeasure)
          atTop (𝓝 (huaPickrellSignedRow s hs n)) := by
  let d := Fintype.card (MatrixDriver (n + 1))
  let e : MatrixDriver (n + 1) ≃ Fin d := Fintype.equivFin _
  let P := HuaPickrell.EndpointSemigroup.referenceMeasure d
  let D := HuaPickrell.EndpointSemigroup.referenceBasis d
  let B := fun a => D.B (e a)
  have hB (a : MatrixDriver (n + 1)) : IsBrownianReal (B a) P := D.brownian (e a)
  have mB a t : Measurable (B a t) :=
    ((D.adapted (e a) t).mono (D.filtration.le t)).measurable
  have hpath : iIndepFun (fun a w t => B a t w) P := D.independentPaths.precomp e.injective
  obtain ⟨X, hXa, hXc, hXH, hX0, hXI, κ, hκ, hκlaw, hκc⟩ :=
    exists_equation6_transition_kernels B hB mB hpath s
  have hSpectral := huaPickrellMatrixSpectralKernel B hB mB hpath s X hXa hXc hXH hX0 hXI κ hκlaw hκc
  refine ⟨κ, hSpectral, ?_, ?_⟩
  · intro t f hf hc
    exact huaPickrellMatrixDiagonalOrbit_regular B hB mB hpath s X hXa hXc hXH hX0 hXI
      κ hκlaw t f hf hc
  · intro hs x
    let : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    let H := hermitianDiagonal x.val
    have hlim := tendsto_huaPickrellMatrixKernel_spectrum B hB mB hpath s X hXa hXc hXH hX0 hXI
      κ hκ hκlaw hs H
    refine hlim.congr fun t => ?_
    apply ProbabilityMeasure.toMeasure_injective
    change (κ t H).map huaPickrellMatrixRow = _
    rw [hSpectral t H, huaPickrellMatrixRow_diagonal x]
    rfl

/-- At every finite level the exact normalized Hua–Pickrell law attracts
the time marginals from every deterministic row. -/
theorem huaPickrellFinite_tendsto_equilibrium (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re)
    (n : ℕ) (x : Row (n + 1)) :
    Tendsto (fun t : Time =>
      let _ := (huaPickrellFiniteSemigroup s n).markov t
      ((huaPickrellFiniteSemigroup s n).kernel t x).toProbabilityMeasure)
      atTop (𝓝 (huaPickrellSignedRow s hs n)) :=
  (exists_huaPickrellMatrixComparison s n).choose_spec.2.2 hs x

private theorem sigma_bound (n : ℕ) (x : Row (n + 1)) (i : Fin (n + 1)) :
    ‖HuaPickrell.sigma (x.val i)‖ ≤ 2 * (1 + ‖x.val‖) := by
  unfold HuaPickrell.sigma HuaPickrell.a
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_iff.2
  have hi : |x.val i| ≤ ‖x.val‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.val i
  have hi₂ := sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr hi
  simp only [sq_abs] at hi₂
  constructor
  · positivity
  · nlinarith only [hi₂, norm_nonneg x.val, sq_nonneg ‖x.val‖]

/-- The signed finite semigroup orbit of an invariant Hermitian test is
the restriction of a twice differentiable symmetric function with the
weighted derivative decay needed for the compact cutoff argument. -/
theorem huaPickrellFinite_orbit_regular (s : ℂ) (n : ℕ) (t : Time)
    (f : Hermitian (n + 1) → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hConj : ∀ (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) H, f (hermitianConjugate U H) = f H) :
    let v := (huaPickrellFinite_isFeller s n).operator t
      (huaPickrellInvariantDiagonalTestC0 f hf.continuous hc)
    ∃ u : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 2 u ∧
      (∀ (σ : Equiv.Perm (Fin (n + 1))) z, u (z ∘ σ) = u z) ∧
      (∀ x : Row (n + 1), v x = u x.val) ∧
      ∀ i, Tendsto (fun x : Row (n + 1) =>
        HuaPickrell.sigma (x.val i) * vectorPartial u i x.val)
        (cocompact (Row (n + 1))) (𝓝 0) := by
  obtain ⟨κ, hSpectral, hRegular, _⟩ := exists_huaPickrellMatrixComparison s n
  let a := huaPickrellInvariantDiagonalTestC0 f hf.continuous hc
  let F := huaPickrellFinite_isFeller s n
  let v := F.operator t a
  let u := huaPickrellMatrixDiagonalOrbit κ t f
  obtain ⟨hu, hD⟩ := hRegular t f hf hc
  have hEval (z : Fin (n + 1) → ℝ) : v (huaPickrellMatrixRow (hermitianDiagonal z)) = u z := by
    change F.operator t a (huaPickrellMatrixRow (hermitianDiagonal z)) = _
    rw [F.operator_apply, ← hSpectral]
    calc
      _ = ∫ H, a (huaPickrellMatrixRow H) ∂κ t (hermitianDiagonal z) :=
        integral_map (continuous_huaPickrellMatrixRow (n + 1)).measurable.aemeasurable
          a.continuous.measurable.aestronglyMeasurable
      _ = u z := by
        apply integral_congr_ae
        exact Eventually.of_forall (huaPickrellInvariantDiagonalTestC0_matrixRow f hf.continuous hc hConj)
  refine ⟨u, hu, ?_, ?_, fun i => ?_⟩
  · intro σ z
    rw [← hEval, ← hEval, ← hermitianConjugate_matrixPermutationUnitary_diagonal,
      huaPickrellMatrixRow_conjugate]
  · intro x
    simpa only [huaPickrellMatrixRow_diagonal x] using hEval x.val
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa only [mul_zero] using (hD i).const_mul 2)
    intro x
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sigma_bound n x i) (norm_nonneg _)

end ISDE.Finite
