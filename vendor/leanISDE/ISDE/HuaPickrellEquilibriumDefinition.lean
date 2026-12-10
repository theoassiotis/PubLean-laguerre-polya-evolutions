import CauchyMoments.RealBessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Basic.Real.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OrbitalBeta.Foundations.Omega






open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The Lebesgue point space of the signed equilibrium, embedded in ℝ. -/
def huaPickrellPointSpace : Set ℝ := {z | z ≠ 0}

/-- The first Bessel factor in Definition 5.2. -/
noncomputable def huaPickrellBesselY1 (s z : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s - 1 / 2) * Real.Gamma (s + 1 / 2) *
    ((1 / Real.sqrt |z|) * CauchyMoments.realBesselJ (s - 1 / 2) (1 / |z|))

 
noncomputable def huaPickrellBesselY2 (s z : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s + 1 / 2) * Real.Gamma (s + 3 / 2) *
    ((Real.sign z / Real.sqrt |z|) * CauchyMoments.realBesselJ (s + 1 / 2) (1 / |z|))

noncomputable def huaPickrellBesselCoefficient (s : ℝ) : ℝ :=
  (1 / Real.pi) * Real.Gamma (s + 1) ^ 2 /
    (Real.Gamma (2 * s + 1) * Real.Gamma (2 * s + 2))

/-- The coefficient left after removing the gamma and power-of-two constants
from both Bessel factors. This is the coefficient of Qiu (58). -/
theorem huaPickrellBesselCoefficient_mul_factors (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    huaPickrellBesselCoefficient s *
      ((2 : ℝ) ^ (2 * s - 1 / 2) * Real.Gamma (s + 1 / 2)) *
      ((2 : ℝ) ^ (2 * s + 1 / 2) * Real.Gamma (s + 3 / 2)) = 1 / 2 := by
  have hπ := Real.pi_pos.ne'
  have hΓ₁ : Real.Gamma (2 * s + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ₂ : Real.Gamma (2 * s + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have first :
      Real.Gamma (s + 1 / 2) * Real.Gamma (s + 1) =
        Real.Gamma (2 * s + 1) * (2 : ℝ) ^ (-2 * s) * Real.sqrt Real.pi := by
    simpa only [show s + 1 / 2 + 1 / 2 = s + 1 by ring,
      show 2 * (s + 1 / 2) = 2 * s + 1 by ring,
      show 1 - (2 * s + 1) = -2 * s by ring] using
      Real.Gamma_mul_Gamma_add_half (s + 1 / 2)
  have second :
      Real.Gamma (s + 1) * Real.Gamma (s + 3 / 2) =
        Real.Gamma (2 * s + 2) * (2 : ℝ) ^ (-2 * s - 1) * Real.sqrt Real.pi := by
    simpa only [show s + 1 + 1 / 2 = s + 3 / 2 by ring,
      show 2 * (s + 1) = 2 * s + 2 by ring,
      show 1 - (2 * s + 2) = -2 * s - 1 by ring] using
      Real.Gamma_mul_Gamma_add_half (s + 1)
  have powers :
      (2 : ℝ) ^ (2 * s - 1 / 2) * (2 : ℝ) ^ (2 * s + 1 / 2) *
        (2 : ℝ) ^ (-2 * s) * (2 : ℝ) ^ (-2 * s - 1) = (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [show 2 * s - 1 / 2 + (2 * s + 1 / 2) + -2 * s + (-2 * s - 1) = -1 by ring]
    exact Real.rpow_neg_one _
  unfold huaPickrellBesselCoefficient
  calc
    _ = ((Real.Gamma (s + 1 / 2) * Real.Gamma (s + 1)) *
          (Real.Gamma (s + 1) * Real.Gamma (s + 3 / 2))) *
        ((2 : ℝ) ^ (2 * s - 1 / 2) * (2 : ℝ) ^ (2 * s + 1 / 2)) /
        (Real.pi * (Real.Gamma (2 * s + 1) * Real.Gamma (2 * s + 2))) := by ring
    _ = ((2 : ℝ) ^ (2 * s - 1 / 2) * (2 : ℝ) ^ (2 * s + 1 / 2) *
        (2 : ℝ) ^ (-2 * s) * (2 : ℝ) ^ (-2 * s - 1)) := by
      rw [first, second]
      calc
        _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) *
            (Real.Gamma (2 * s + 1) * Real.Gamma (2 * s + 2)) *
            ((2 : ℝ) ^ (2 * s - 1 / 2) * (2 : ℝ) ^ (2 * s + 1 / 2) *
              (2 : ℝ) ^ (-2 * s) * (2 : ℝ) ^ (-2 * s - 1)) /
            (Real.pi * (Real.Gamma (2 * s + 1) * Real.Gamma (2 * s + 2))) := by ring
        _ = _ := by
          rw [Real.mul_self_sqrt Real.pi_pos.le, mul_div_cancel_left₀]
          exact mul_ne_zero hπ (mul_ne_zero hΓ₁ hΓ₂)
    _ = 1 / 2 := by rw [powers, one_div]

private noncomputable def wronskianQuotient (F G : ℝ → ℝ) (z w : ℝ) : ℝ :=
  if z = w then deriv F z * G z - F z * deriv G z
  else (F z * G w - F w * G z) / (z - w)

private theorem wronskianQuotient_const_mul (F G : ℝ → ℝ) (a b z w : ℝ) :
    wronskianQuotient (fun z => a * F z) (fun z => b * G z) z w =
      a * b * wronskianQuotient F G z w := by
  unfold wronskianQuotient
  split <;> simp only [deriv_const_mul_field, div_eq_mul_inv] <;> ring

/-- The corrected kernel on the punctured real line, with the derivative
value used on the diagonal. Its values at the excluded point are immaterial. -/
noncomputable def huaPickrellBesselKernel (s z w : ℝ) : ℝ :=
  huaPickrellBesselCoefficient s * wronskianQuotient
    (huaPickrellBesselY1 s) (huaPickrellBesselY2 s) z w

/-- The same kernel in the Bessel normalization of Qiu (58). -/
noncomputable def qiuHuaPickrellBesselKernel (s z w : ℝ) : ℝ :=
  (1 / 2) * wronskianQuotient
    (fun x => (1 / Real.sqrt |x|) * CauchyMoments.realBesselJ (s - 1 / 2) (1 / |x|))
    (fun x => (Real.sign x / Real.sqrt |x|) *
      CauchyMoments.realBesselJ (s + 1 / 2) (1 / |x|)) z w

theorem huaPickrellBesselKernel_eq_qiu (s z w : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    huaPickrellBesselKernel s z w = qiuHuaPickrellBesselKernel s z w := by
  unfold huaPickrellBesselKernel qiuHuaPickrellBesselKernel huaPickrellBesselY1 huaPickrellBesselY2
  rw [wronskianQuotient_const_mul, ← mul_assoc, ← mul_assoc,
    huaPickrellBesselCoefficient_mul_factors s hs]

noncomputable def huaPickrellCorrelation {k : ℕ} (s : ℝ) (y : Fin k → ℝ) : ℝ :=
  Matrix.det (fun i j => huaPickrellBesselKernel s (y i) (y j))

/-- The two signed rows of an enhanced state, with zero padding. -/
def huaPickrellSignedPoint (ω : Omega) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim ω.alphaPlus (fun i => -ω.alphaMinus i)

/-- Ordered factorial statistics, excluding zero padding even for tests
defined on all real tuples. The same statistic records multiplicities. -/
noncomputable def huaPickrellFactorialStatistic {k : ℕ}
    (f : (Fin k → ℝ) → ℝ≥0∞) (ω : Omega) : ℝ≥0∞ :=
  ∑' e : Fin k ↪ (ℕ ⊕ ℕ),
    {y : Fin k → ℝ | ∀ i, y i ∈ huaPickrellPointSpace}.indicator f
      (fun i => huaPickrellSignedPoint ω (e i))

/-- The signed configuration of an augmented law has the stated correlation
determinants with respect to Lebesgue measure on the punctured line. -/
def IsHuaPickrellDeterminantal (s : ℝ) (μ : Measure Omega) : Prop :=
  ∀ k : ℕ,
    let v := volume.restrict {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ huaPickrellPointSpace}
    (∀ᵐ y ∂v, 0 ≤ huaPickrellCorrelation s y) ∧
    ∀ f : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable f →
      (∫⁻ ω, huaPickrellFactorialStatistic f ω ∂μ) =
        ∫⁻ y, f y * ENNReal.ofReal (huaPickrellCorrelation s y) ∂v

/-- Qiu (31) uses the strict cutoff in both rows. -/
noncomputable def huaPickrellPrincipalValueCutoff (r : ℝ) (ω : Omega) : ℝ :=
  (∑' i, if r < ω.alphaPlus i then ω.alphaPlus i else 0) -
    ∑' i, if r < ω.alphaMinus i then ω.alphaMinus i else 0

/-- Definition 5.2 uses a closed cutoff in both rows. -/
noncomputable def huaPickrellClosedPrincipalValueCutoff (r : ℝ) (ω : Omega) : ℝ :=
  (∑' i, if r ≤ ω.alphaPlus i then ω.alphaPlus i else 0) -
    ∑' i, if r ≤ ω.alphaMinus i then ω.alphaMinus i else 0

/-- The index starts at the first positive integer. -/
noncomputable def huaPickrellPrincipalValueRadius (m : ℕ) : ℝ :=
  ((m + 1 : ℝ) ^ 2)⁻¹

def HuaPickrellPrincipalValueExact (ω : Omega) : Prop :=
  Tendsto (fun m => huaPickrellPrincipalValueCutoff (huaPickrellPrincipalValueRadius m) ω)
    atTop (𝓝 ω.gamma1)

/-- The printed subset Ω⁰, expressed using the Gaussian remainder.
Vanishing of that remainder means that δ equals the sum of the two
squared-coordinate series. -/
def huaPickrellExactLift : Set Omega :=
  {ω | ω.gamma2 = 0 ∧
    Tendsto (fun m => huaPickrellClosedPrincipalValueCutoff
      (huaPickrellPrincipalValueRadius m) ω) atTop (𝓝 ω.gamma1)}

/-- The projection π of Definition 5.2, using the ambient sequence spaces. -/
def huaPickrellParticleProjection (ω : Omega) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (ω.alphaPlus, ω.alphaMinus)

theorem measurable_huaPickrellParticleProjection : Measurable huaPickrellParticleProjection :=
  measurable_alphaPlus.prodMk measurable_alphaMinus

end ISDE
