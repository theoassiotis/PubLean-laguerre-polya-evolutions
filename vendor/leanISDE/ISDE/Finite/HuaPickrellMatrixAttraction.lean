import HuaPickrell.EndpointSemigroup
import ISDE.Intertwiners.HuaPickrellSignedRow
import MatrixBougerol.GeneralInitialBougerolLawSource
import MatrixBougerol.HuaPickrellKernelInvariance
import MatrixBougerol.InvariantLimit

/-! All-time weak convergence of the actual matrix equation (6) in
arXiv:1707.09915v2, as used in the proof of Theorem 5.3 in arXiv:2408.00717v2.

The matrix Bougerol limit is common to all deterministic starts. Invariance
identifies that limit along the integer subsequence, and the original
convergence retains the full physical time parameter. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ProbabilityTheory
open CauchyMoments (HermitianMatrix)
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.Equation6L2Uniqueness (equation6ItoSum)
open MatrixBougerol.Equation6TransitionKernel
  (hermitianProjectionState continuous_hermitianProjectionState)
open MatrixBougerol.HuaPickrellMatrix (matrixMeasure)
open MatrixBougerol.MatrixItoProduct (matrixEntryCoordinate)

namespace ISDE.Finite

section

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

variable (C : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ)
  (hC : ∀ a, IsBrownianReal (C a) P) (mC : ∀ a t, Measurable (C a t))
  (hpathC : iIndepFun (fun a ω t => C a t ω) P)
  (s : ℂ) (X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ)
  (hXa : ∀ H, StronglyAdapted (naturalFiltration mC) (X H))
  (hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω))
  (hXH : ∀ H t ω, (X H t ω).IsHermitian)
  (hX0 : ∀ H, X H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ))
  (hXI : ∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
      matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => MatrixBougerol.SDECoefficients.drift s (X H t ω))
          r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hC (naturalFiltration mC) (stronglyAdapted_coordinate mC)
        (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
          (fun a => (hC a).toIsPreBrownianReal) mC hpathC a huv)
        (X H) (hXa H) (hXc H) r i j T)
  (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N))
  (hκ : ∀ t, IsMarkovKernel (κ t))
  (hκmap : ∀ t H, κ t H = P.map (fun ω => hermitianProjectionState (X H t ω)))

include hXH hX0 hXI hκmap in
/-- Every actual equation-(6) kernel on a natural Brownian basis converges
weakly to the normalized Hua–Pickrell matrix law from each Hermitian start. -/
theorem tendsto_huaPickrellMatrixKernel [NeZero N] (hs : (-1 / 2 : ℝ) < s.re)
    (H : HermitianMatrix N) :
    Tendsto (fun t : ℝ≥0 => let _ := hκ t; (κ t H).toProbabilityMeasure)
      atTop (𝓝 (matrixMeasure s N hs).toProbabilityMeasure) := by
  let d := Fintype.card (Bool × (Fin N × Fin N × Bool))
  let e : (Bool × (Fin N × Fin N × Bool)) ≃ Fin d := Fintype.equivFin _
  let Q := HuaPickrell.EndpointSemigroup.referenceMeasure d
  let D := HuaPickrell.EndpointSemigroup.referenceBasis d
  let B := fun a => D.B (e a)
  have hB a : IsBrownianReal (B a) Q := D.brownian (e a)
  have mB a t : Measurable (B a t) :=
    ((D.adapted (e a) t).mono (D.filtration.le t)).measurable
  have hpathB : iIndepFun (fun a ω t => B a t ω) Q :=
    D.independentPaths.precomp e.injective
  obtain ⟨_, _, _, _, _, Z, hZ, _, _, hAll⟩ :=
    MatrixBougerol.GeneralInitialBougerolLawSource.exists_common_all_start_limit_law
      B hB mB hpathB s (by simpa only [neg_div] using hs)
  have hcross a b (hab : a ≠ b) u v (_huv : u ≤ v) :=
    distinct_increment_indepFun hpathC a b hab u v
  have hjoint a b (_hab : a ≠ b) u v (huv : u ≤ v) :=
    pair_increment_indep_past (fun a => (hC a).toIsPreBrownianReal) mC hpathC a b huv
  have hDist (A : HermitianMatrix N) :
      TendstoInDistribution (X A) atTop Z (fun _ => P) Q :=
    hAll (A : Matrix (Fin N) (Fin N) ℂ) A.isHermitian C hC (naturalFiltration mC)
      (stronglyAdapted_coordinate mC)
      (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hC a).toIsPreBrownianReal) mC hpathC a huv)
      hpathC hcross hjoint (X A) (hXa A) (hXc A)
      (Eventually.of_forall fun ω t => hXH A t ω) (hX0 A) (hXI A)
  let Y := fun ω => hermitianProjectionState (Z ω)
  have hYm : AEMeasurable Y Q :=
    ((continuous_hermitianProjectionState N).measurable.comp hZ).aemeasurable
  let : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm).2 inferInstance
  let ρ := (Q.map Y).toProbabilityMeasure
  have hWeak (A : HermitianMatrix N) :
      Tendsto (fun t : ℝ≥0 => let _ := hκ t; (κ t A).toProbabilityMeasure) atTop (𝓝 ρ) := by
    have ht := ((hDist A).continuous_comp (continuous_hermitianProjectionState N)).tendsto
    apply ht.congr
    intro t
    apply ProbabilityMeasure.toMeasure_injective
    exact (hκmap t A).symm
  have hInv := MatrixBougerol.HuaPickrellKernelInvariance.actual_equation6_kernels_invariant
    B hB mB hpathB C hC mC hpathC s X hXa hXc hXH hX0 hXI κ hκ hκmap hs
  let : ∀ k : ℕ, IsMarkovKernel (κ (k : ℝ≥0)) := fun k => hκ k
  have hρ : matrixMeasure s N hs = Q.map Y := by
    apply MatrixBougerol.invariant_eq_of_kernel_integral_tendsto
      (fun k : ℕ => κ (k : ℝ≥0)) _ _ (fun k => hInv k)
    intro A f
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hWeak A) f).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ≥0)) atTop atTop)
  have heq : ρ = (matrixMeasure s N hs).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hρ.symm
  simpa only [heq] using hWeak H

include hXH hX0 hXI hκmap in
/-- The actual equation-(6) kernels project to the normalized descending
Hua–Pickrell row law in the weak limit. -/
theorem tendsto_huaPickrellMatrixKernel_spectrum [NeZero N] (hs : (-1 / 2 : ℝ) < s.re)
    (H : HermitianMatrix N) :
    Tendsto (fun t : ℝ≥0 => let _ := hκ t
      (κ t H).toProbabilityMeasure.map huaPickrellMatrixRow)
      atTop (𝓝 (huaPickrellSignedRowMeasure s N hs).toProbabilityMeasure) := by
  have h := tendsto_huaPickrellMatrixKernel C hC mC hpathC s X hXa hXc hXH hX0 hXI κ hκ hκmap hs H
  have hmap := (ProbabilityMeasure.continuous_map (continuous_huaPickrellMatrixRow N)).tendsto
    (matrixMeasure s N hs).toProbabilityMeasure
  have heq : (matrixMeasure s N hs).toProbabilityMeasure.map huaPickrellMatrixRow =
      (huaPickrellSignedRowMeasure s N hs).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact map_matrixMeasure_huaPickrellMatrixRow s N hs
  simpa only [Function.comp_def, heq] using hmap.comp h

end

end ISDE.Finite
