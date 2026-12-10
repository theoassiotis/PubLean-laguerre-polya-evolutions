module

public import OrbitalBeta.Boundary.JointDiagonalClassification
public import OrbitalBeta.Foundations.FiniteJointLaplaceAnalytic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The explicit imaginary-axis Fourier limit of the ACTUAL finite orbital
prefix diagonal vectors is equivalent to the joint weak-limit obligation.
The pointwise analytic limit is a displayed hypothesis, not a theorem supplied
here. Existing tightness supplies actual coherent subsubsequential limits;
ordinary Fourier uniqueness identifies their diagonal-vector laws. No joint
symmetry, independence, Bessel representation or new inner-product instance
is assumed. This is the probability-law bridge for the imaginary-axis part of
paper Theorem6.7, not a proof of its analytic asymptotics. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta
open Draft Foundations

/-- The ordinary coordinate linear form on the existing sup-norm finite Pi space. -/
def jointDiagonalLinearForm {K : ℕ} (z : Fin K → ℝ) :
    StrongDual ℝ (Fin K → ℝ) :=
  ∑ i : Fin K, z i • ContinuousLinearMap.proj (R := ℝ) i

lemma jointDiagonalLinearForm_apply {K : ℕ} (z x : Fin K → ℝ) :
    jointDiagonalLinearForm z x = ∑ i, z i * x i := by
  simp [jointDiagonalLinearForm]

/-- Ordinary joint Fourier transform, expressed with the continuous dual so
no Euclidean inner product is installed on the finite Pi space. -/
def jointDiagonalFourier {K : ℕ} (μ : Measure (Fin K → ℝ)) (z : Fin K → ℝ) : ℂ :=
  charFunDual μ (jointDiagonalLinearForm z)

lemma jointDiagonalFourier_eq_integral {K : ℕ} (μ : Measure (Fin K → ℝ)) (z : Fin K → ℝ) :
    jointDiagonalFourier μ z =
      ∫ x, Complex.exp ((∑ i, (z i : ℂ) * (x i : ℂ)) * Complex.I) ∂μ := by
  simp only [jointDiagonalFourier, charFunDual_apply, jointDiagonalLinearForm_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]

lemma charFunDual_real_eq_charFun (μ : Measure ℝ) (L : StrongDual ℝ ℝ) :
    charFunDual μ L = charFun μ (L 1) := by
  rw [charFunDual_apply, charFun_apply_real]
  congr 1
  funext x
  have hx : L x = x * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
  rw [hx, Complex.ofReal_mul]
  congr 1
  ring

/-- Finite products use the actual scalar Gaussian/Gamma law already proved. -/
theorem jointDiagonalFourier_finiteDiagonalLaw_pi (t : PositiveTheta) (ω : Omega)
    {K : ℕ} (z : Fin K → ℝ) :
    jointDiagonalFourier (Measure.pi (fun _ : Fin K => finiteDiagonalLaw t ω)) z =
      ∏ i, characteristic ω (.finite t) (z i) := by
  rw [jointDiagonalFourier, charFunDual_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [charFunDual_real_eq_charFun, charFun_finiteDiagonalLaw]
  congr 1
  simp [jointDiagonalLinearForm, ContinuousLinearMap.comp_apply, Pi.single_apply, mul_ite]

lemma jointDiagonalLinearForm_coefficients {K : ℕ} (L : StrongDual ℝ (Fin K → ℝ)) :
    jointDiagonalLinearForm (fun i => L (Pi.single i 1)) = L := by
  classical
  ext x
  rw [jointDiagonalLinearForm_apply]
  have hx : x = ∑ i : Fin K, x i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma tendsto_jointDiagonalFourier_of_tendsto {K : ℕ}
    {μ : ℕ → ProbabilityMeasure (Fin K → ℝ)} {ν : ProbabilityMeasure (Fin K → ℝ)}
    (h : Tendsto μ atTop (𝓝 ν)) (z : Fin K → ℝ) :
    Tendsto (fun n => jointDiagonalFourier (μ n : Measure (Fin K → ℝ)) z) atTop
      (𝓝 (jointDiagonalFourier (ν : Measure (Fin K → ℝ)) z)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (BoundedContinuousFunction.probCharDual (jointDiagonalLinearForm z))

/-- The Fourier transform of the actual orbital prefix law at source rank N. -/
def orbitalPrefixJointFourier (t : PositiveTheta) (a : Draft.Array) (k N : ℕ)
    (z : Fin (k+1) → ℝ) : ℂ :=
  jointDiagonalFourier
    (((orbitalPrefixAt (.finite t) a k N).map (prefixDiagonalVector k) :
      ProbabilityMeasure (Fin (k+1) → ℝ)) : Measure (Fin (k+1) → ℝ)) z

/-- This is an integral over the actual finite orbital prefix distribution,
not a product or any stipulated independent diagonal law. -/
theorem orbitalPrefixJointFourier_eq_integral (t : PositiveTheta) (a : Draft.Array)
    (k N : ℕ) (z : Fin (k+1) → ℝ) :
    orbitalPrefixJointFourier t a k N z =
      ∫ p, Complex.exp ((∑ i, (z i : ℂ) * (prefixDiagonal k i p : ℂ)) * Complex.I)
        ∂(orbitalPrefixAt (.finite t) a k N : Measure (OrbitalPrefix (k+1))) := by
  rw [orbitalPrefixJointFourier, jointDiagonalFourier_eq_integral,
    ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_prefixDiagonalVector k).aemeasurable
      (show AEStronglyMeasurable
        (fun x : Fin (k+1) → ℝ => Complex.exp ((∑ i, (z i : ℂ) * (x i : ℂ)) * Complex.I)) _ from
        (show Continuous (fun x : Fin (k+1) → ℝ =>
          Complex.exp ((∑ i, (z i : ℂ) * (x i : ℂ)) * Complex.I)) by fun_prop).aestronglyMeasurable)]
  rfl

/-- Exact remaining imaginary-axis analytic input, with every actual source
law and every real Fourier vector displayed. It is not assumed globally. -/
def OrbitalJointFourierLimit (t : PositiveTheta) : Prop :=
  ∀ (a : Draft.Array) (ω : Omega), OVLimit a ω → ∀ (k : ℕ) (z : Fin (k+1) → ℝ),
    Tendsto (fun N => orbitalPrefixJointFourier t a k N z) atTop
      (𝓝 (∏ i, characteristic ω (.finite t) (z i)))

/-- Actual orbital tightness and ordinary Fourier uniqueness turn the
explicit pointwise input into the full joint weak-limit obligation. -/
theorem orbitalJointDiagonalLimit_of_fourier (t : PositiveTheta)
    (hfourier : OrbitalJointFourierLimit t) : OrbitalJointDiagonalLimit t := by
  intro a ω hω k
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ, _hρ, hnsρ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨M, _hM, ψ, hψ, hlim⟩ :=
    exists_coherent_orbitalPrefix_subsubsequence t hω (ns ∘ ρ) hnsρ
  have hdiag : Tendsto
      (fun n => (orbitalPrefixAt (.finite t) a k ((ns ∘ ρ) (ψ n))).map (prefixDiagonalVector k))
      atTop (𝓝 (prefixJointDiagonalLaw M k)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hlim k)
      (continuous_prefixDiagonalVector k)
  have heq : prefixJointDiagonalLaw M k =
      (Measure.pi (fun _ : Fin (k+1) => finiteDiagonalLaw t ω)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFunDual
    funext L
    let z : Fin (k+1) → ℝ := fun i => L (Pi.single i 1)
    have hw := tendsto_jointDiagonalFourier_of_tendsto hdiag z
    have hf := (hfourier a ω hω k z).comp (hnsρ.comp hψ).tendsto_atTop
    have hu := tendsto_nhds_unique hw hf
    rw [← jointDiagonalLinearForm_coefficients L]
    exact hu.trans (jointDiagonalFourier_finiteDiagonalLaw_pi t ω z).symm
  rw [heq] at hdiag
  refine ⟨ρ ∘ ψ, ?_⟩
  simpa only [Function.comp_apply] using hdiag

/-- Conversely, weak convergence gives precisely the same actual Fourier
limit; this uses no additional analytic regularity input. -/
theorem orbitalJointFourierLimit_of_diagonal (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) : OrbitalJointFourierLimit t := by
  intro a ω hω k z
  have h := tendsto_jointDiagonalFourier_of_tendsto (hjoint a ω hω k) z
  simpa only [orbitalPrefixJointFourier, Measure.coe_toProbabilityMeasure,
    jointDiagonalFourier_finiteDiagonalLaw_pi] using h

theorem orbitalJointDiagonalLimit_iff_fourier (t : PositiveTheta) :
    OrbitalJointDiagonalLimit t ↔ OrbitalJointFourierLimit t :=
  ⟨orbitalJointFourierLimit_of_diagonal t, orbitalJointDiagonalLimit_of_fourier t⟩

end OrbitalBeta
