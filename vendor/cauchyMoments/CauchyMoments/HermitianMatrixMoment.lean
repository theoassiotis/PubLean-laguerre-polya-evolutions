module
public import CauchyMoments.HermitianSpectralMeasure
public import CauchyMoments.HermitianObservableMeasurability
public import CauchyMoments.AllParameterHahn
/-!
# Actual Hermitian Cauchy matrix moments and continuous Hahn polynomials

The moment is the literal trace integral of the actual matrix
functional-calculus observable against the determinant-density Hermitian
Cauchy measure with entry-coordinate Lebesgue measure. Its constructor
retains the complete complex convergence strip.

Characteristic-polynomial invariance proves the trace is a class function.
The proved spectral transport, actual diagonal trace formula, and existing
full-strip eigenvalue integrability establish matrix integrability and the
matrix/eigenvalue moment equality internally. The all-positive-parameter
Hahn identification then yields the explicit phase, Gamma factors, and Hahn
argument for this actual matrix integral in every positive size.
-/

public section
noncomputable section
open Matrix MeasureTheory
namespace CauchyMoments

theorem hermitianClassFunction_trace_hermitianMomentObservable (N : ℕ) (k : ℂ) :
    HermitianClassFunction (fun H : HermitianMatrix N => Matrix.trace
      (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k)) := by
  intro U H
  exact trace_hermitianMomentObservable_eq_of_charpoly_eq
    (hermitianConjugate U H:Matrix (Fin N) (Fin N) ℂ) (H:Matrix (Fin N) (Fin N) ℂ)
    (hermitianConjugate U H).isHermitian H.isHermitian (charpoly_hermitianConjugate U H) k

theorem integrable_hermitianMomentObservable (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    Integrable (fun H : HermitianMatrix N => Matrix.trace
      (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k))
        (hermitianCauchyMeasure s N hs) := by
  apply (integrable_hermitianCauchyMeasure_class_iff s N hs _
    (measurable_trace_hermitianMomentObservable N k)
    (hermitianClassFunction_trace_hermitianMomentObservable N k)).mpr
  rw [integrable_cauchyEigenvalueMeasure_iff]
  simpa only [trace_hermitianMomentObservable_diagonal, Complex.real_smul, mul_comm] using
    integrable_cauchyEigenvalueMoment s N hs k hk hsk

/-- The actual Hermitian Cauchy trace moment, retaining its full complex
convergence strip in the constructor. -/
@[expose] def hermitianCauchyMoment (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (_hk : -1/2<k.re) (_hsk : k.re<s-1/2) : ℂ :=
  ∫ H : HermitianMatrix N, Matrix.trace
    (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k)
      ∂hermitianCauchyMeasure s N hs

theorem hermitianCauchyMoment_eq_eigenvalueMoment (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    hermitianCauchyMoment s N hs k hk hsk=cauchyEigenvalueMoment s N hs k hk hsk := by
  unfold hermitianCauchyMoment
  rw [integral_hermitianCauchyMeasure_class s N hs _
    (measurable_trace_hermitianMomentObservable N k)
    (hermitianClassFunction_trace_hermitianMomentObservable N k),
    integral_cauchyEigenvalueMeasure]
  simp only [trace_hermitianMomentObservable_diagonal, Complex.real_smul]
  unfold cauchyEigenvalueMoment
  congr 1
  funext x
  exact mul_comm _ _

theorem hermitianCauchyMoment_eq_continuousHahn_all_s
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    hermitianCauchyMoment s N hs k hk hsk =
      Complex.I^(N-1)*Complex.ofReal (s*(2*s+(N:ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+(N:ℝ)+1/2)))*
          Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
            (continuousHahn s hs (N-1)).eval (-Complex.I*(k+1)) := by
  rw [hermitianCauchyMoment_eq_eigenvalueMoment]
  exact cauchyEigenvalueMoment_eq_continuousHahn_all_s s N hs hN k hk hsk

/-- The all-positive-parameter Hahn identity with the literal Hermitian
matrix trace integral displayed in the conclusion. -/
theorem integral_hermitianMomentObservable_eq_continuousHahn_all_s
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    (∫ H : HermitianMatrix N, Matrix.trace
      (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k)
        ∂hermitianCauchyMeasure s N hs) =
      Complex.I^(N-1)*Complex.ofReal (s*(2*s+(N:ℝ)) /
        (2*Real.sqrt Real.pi*Real.Gamma (s+(N:ℝ)+1/2)))*
          Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
            (continuousHahn s hs (N-1)).eval (-Complex.I*(k+1)) :=
  hermitianCauchyMoment_eq_continuousHahn_all_s s N hs hN k hk hsk

end CauchyMoments
end
