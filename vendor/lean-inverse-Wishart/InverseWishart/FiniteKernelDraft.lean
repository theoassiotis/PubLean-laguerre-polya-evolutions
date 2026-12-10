module

public import InverseWishart.Kernels
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Tactic.NormNum

/-! Exact targets for the finite kernel proof and the two analytic estimates. -/

@[expose] public section

open scoped BigOperators Classical Topology
open Filter MeasureTheory Set

namespace InverseWishart.Draft

/-- Monic Laguerre polynomial in Section 4, as a finite sum. -/
noncomputable def monicLaguerre (ν : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^n * (n.factorial : ℝ) *
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ)^k * Real.Gamma ((n : ℝ) + ν + 1) /
        (Real.Gamma ((k : ℝ) + ν + 1) * ((n - k).factorial : ℝ) *
          (k.factorial : ℝ)) * x^k

noncomputable def laguerreNormSq (ν : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ν + 1)

/-- Orthogonality and normalization used in the projection sum in Section 4. -/
def LaguerreOrthogonality : Prop :=
  ∀ ν : ℝ, -1 < ν → ∀ i j : ℕ,
    Integrable (fun x : Positive =>
      monicLaguerre ν i x.val * monicLaguerre ν j x.val * laguerreWeight ν x.val)
      positiveLebesgue ∧
    (∫ x : Positive, monicLaguerre ν i x.val * monicLaguerre ν j x.val *
      laguerreWeight ν x.val ∂positiveLebesgue) =
      if i = j then laguerreNormSq ν i else 0

noncomputable def laguerreKernel (ν : ℝ) (N : ℕ) (x y : Positive) : ℝ :=
  (∑ n ∈ Finset.range N,
    monicLaguerre ν n x.val * monicLaguerre ν n y.val / laguerreNormSq ν n) *
    Real.sqrt (laguerreWeight ν x.val * laguerreWeight ν y.val)

/-- Equation (4.1) on the scaled variable x = λ/N. -/
noncomputable def scaledInverseLaguerreKernel (ν : ℝ) (N : ℕ) (x y : Positive) : ℝ :=
  if hN : 0 < N then
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    (2 / ((N : ℝ) * x.val * y.val)) *
      laguerreKernel ν N
        ⟨2 / ((N : ℝ) * x.val), div_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hN' x.property)⟩
        ⟨2 / ((N : ℝ) * y.val), div_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hN' y.property)⟩
  else 0

noncomputable def finiteFactorialTest {r N : ℕ} (φ : (Fin r → Positive) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  ∑ labels : Fin r ↪ Fin N,
    if h : ∀ j, 0 < x (labels j) then
      φ (fun j => ⟨x (labels j), h j⟩)
    else 0

noncomputable def scaledFiniteEigenvalueLaw (ν : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (inverseLaguerreEigenvalueLaw ν N).map (fun x i => x i / (N : ℝ))

/-- The Weyl identification needed to use the finite scaled law in (4.1). -/
def FiniteEigenvalueIdentification : Prop :=
  ∀ ν : ℝ, -1 < ν → ∀ N : ℕ, 0 < N →
    (finiteInverseWishart ν N).map (fun A i => eigenvalues A i) =
      inverseLaguerreEigenvalueLaw ν N

/-- Equation (4.1) as a correlation identity for the actual finite scaled eigenvalue law. -/
def FiniteInverseLaguerreCorrelation : Prop :=
  ∀ (ν : ℝ), -1 < ν → ∀ (N : ℕ), 0 < N →
    ∀ (r : ℕ) (φ : (Fin (r + 1) → Positive) → ℝ),
      Continuous φ → HasCompactSupport φ →
      Integrable (finiteFactorialTest φ) (scaledFiniteEigenvalueLaw ν N) ∧
      Integrable (correlationTest (scaledInverseLaguerreKernel ν N) φ)
        (Measure.pi fun _ : Fin (r + 1) => positiveLebesgue) ∧
      (∫ x, finiteFactorialTest φ x ∂scaledFiniteEigenvalueLaw ν N) =
        ∫ x, correlationTest (scaledInverseLaguerreKernel ν N) φ x
          ∂(Measure.pi fun _ : Fin (r + 1) => positiveLebesgue)

noncomputable def hardEdgeLaguerreKernel (ν : ℝ) (N : ℕ) (x y : Positive) : ℝ :=
  if hN : 0 < N then
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    (1 / (4 * (N : ℝ))) *
      laguerreKernel ν N
        ⟨x.val / (4 * (N : ℝ)), div_pos x.property (mul_pos (by norm_num : (0 : ℝ) < 4) hN')⟩
        ⟨y.val / (4 * (N : ℝ)), div_pos y.property (mul_pos (by norm_num : (0 : ℝ) < 4) hN')⟩
  else 0

/-- The external hard-edge kernel input in the proof of Proposition 4.2, including the diagonal. -/
def LaguerreHardEdgeLimit : Prop :=
  ∀ ν : ℝ, -1 < ν → ∀ C : Set (Positive × Positive), IsCompact C →
    TendstoUniformlyOn (fun N (p : Positive × Positive) => hardEdgeLaguerreKernel ν N p.1 p.2)
      (fun p => besselKernel ν p.1 p.2) atTop C

/-- The kernel-convergence assertion of Proposition 4.2. -/
def InverseLaguerreKernelLimit : Prop :=
  ∀ ν : ℝ, -1 < ν → ∀ C : Set (Positive × Positive), IsCompact C →
    TendstoUniformlyOn (fun N (p : Positive × Positive) => scaledInverseLaguerreKernel ν N p.1 p.2)
      (fun p => inverseBesselKernel ν p.1 p.2) atTop C

/-- Integral representation, including the diagonal, used by the hard-edge route. -/
def BesselKernelIntegralRepresentation : Prop :=
  ∀ ν : ℝ, -1 < ν → ∀ x y : Positive,
    IntervalIntegrable (fun t : ℝ =>
      besselJ ν (Real.sqrt (t * x.val)) * besselJ ν (Real.sqrt (t * y.val))) volume 0 1 ∧
    besselKernel ν x y =
      (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1,
        besselJ ν (Real.sqrt (t * x.val)) * besselJ ν (Real.sqrt (t * y.val))

/-- Sufficient analytic form of the Bessel infinite-particle input in Proposition 4.4. -/
def BesselDiagonalMassDiverges : Prop :=
  ∀ ν : ℝ, -1 < ν →
    Tendsto (fun R : ℝ =>
      ∫ x in {x : Positive | 1 ≤ x.val ∧ x.val ≤ R}, besselKernel ν x x ∂positiveLebesgue)
        atTop atTop

noncomputable def laguerreWavefunctionSq (ν : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (monicLaguerre ν n x)^2 * laguerreWeight ν x / laguerreNormSq ν n

/-- Lemma 5.3 on the positive axis for n≥1. The explicit n=0 term is separate. -/
def LaguerreWavefunctionBounds : Prop :=
  ∀ (ν : ℝ), -1 < ν →
    (∀ (w : ℝ), 1 ≤ w → ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), (n : ℝ)⁻¹ ≤ x → x ≤ w →
        laguerreWavefunctionSq ν n x ≤ A * x ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), 0 < x → x ≤ (n : ℝ)⁻¹ →
      laguerreWavefunctionSq ν n x ≤ B * x ^ ν * (n : ℝ) ^ ν)

/-- Proposition 5.1 with the uniformity in rank made explicit. -/
def UniformSmallParticles : Prop :=
  ∀ (ν : ℝ), -1 < ν → ∀ (ε : ℝ), 0 < ε →
    ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, 0 < N →
      IntegrableOn (fun x : Positive => x.val * scaledInverseLaguerreKernel ν N x x)
        {x : Positive | x.val < d} positiveLebesgue ∧
      (∫ x in {x : Positive | x.val < d}, x.val * scaledInverseLaguerreKernel ν N x x
        ∂positiveLebesgue) < ε

end InverseWishart.Draft
