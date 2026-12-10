module
public import CauchyMoments.CircularEigenangles
public import CauchyMoments.CircularJacobiChart
public import CauchyMoments.MomentZeros

/-! Source equation (39), its strip integrability and its all-positive-parameter Hahn continuation. -/

public section
noncomputable section
open Matrix MeasureTheory Polynomial
namespace CauchyMoments

theorem measurable_circularMomentObservable {N : ℕ} (k : ℂ) (hk : -1/2<k.re) :
    Measurable (@circularMomentObservable N k) := by
  have he : (@circularMomentObservable N k)=
      (fun H : HermitianMatrix N => Matrix.trace (hermitianMomentObservable
        (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k)) ∘ unitaryInverseCayley :=
    funext (fun U => circularMomentObservable_eq_trace_inverse k hk U)
  rw [he]
  exact (measurable_trace_hermitianMomentObservable N k).comp (continuous_unitaryInverseCayley N).measurable

theorem integrable_circularMomentObservable (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    Integrable (circularMomentObservable k) (circularJacobiChartMeasure s N hs) := by
  apply (integrable_circularJacobiChartMeasure_iff s N hs _).mpr
  have he : (fun H : HermitianMatrix N => circularMomentObservable k (hermitianCayleyChart H))=
      (fun H : HermitianMatrix N => Matrix.trace (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k)) :=
    funext (fun H => circularMomentObservable_cayley k hk H)
  rw [he]
  exact integrable_hermitianMomentObservable s N hs k hk hsk

/-- Source equation (39), integrated on its genuine full-probability chart.
The summands are literal absolute tangent powers times reciprocal cosine
squared of actual unitary eigenangles. The source strip is retained. -/
@[expose] def circularCauchyMoment (s : ℝ) (N : ℕ) (hs : 0<s) (k : ℂ)
    (_hk : -1/2<k.re) (_hsk : k.re<s-1/2) : ℂ :=
  ∫ U : CayleyUnitaryChart N,circularMomentObservable k U ∂circularJacobiChartMeasure s N hs

theorem circularCauchyMoment_eq_hermitianCauchyMoment (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    circularCauchyMoment s N hs k hk hsk=hermitianCauchyMoment s N hs k hk hsk := by
  rw [circularCauchyMoment,integral_circularJacobiChartMeasure]
  simp_rw [circularMomentObservable_cayley k hk]
  rfl

/-- Corollary4.4 for every positive parameter, with the regular Gamma
coefficient valid also at the removable poles in the printed prefactor. -/
theorem circularCauchyMoment_eq_continuousHahn (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    circularCauchyMoment s N hs k hk hsk=
      Complex.I^(N-1)*Complex.ofReal (s*(2*s+(N:ℝ))/
        (2*Real.sqrt Real.pi*Real.Gamma (s+(N:ℝ)+1/2)))*
          Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
            (continuousHahn s hs (N-1)).eval (-Complex.I*(k+1)) := by
  rw [circularCauchyMoment_eq_hermitianCauchyMoment]
  exact hermitianCauchyMoment_eq_continuousHahn_all_s s N hs hN k hk hsk

theorem normalized_circularCauchyMoment (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    circularCauchyMoment s N hs k hk hsk /
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=
        (pseudoJacobiWholeLineMomentPolynomial s N hs).eval k := by
  rw [circularCauchyMoment_eq_hermitianCauchyMoment]
  exact normalized_hermitianCauchyMoment s N hs hN k hk hsk

/-- The normalized actual circular expectation has one entire polynomial
continuation, the source reflection and the claimed vertical zero line. -/
theorem exists_entire_normalized_circularCauchyMoment (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    ∃ q : ℂ[X],q.natDegree=N-1 ∧
      AnalyticOnNhd ℂ (fun k : ℂ => q.eval k) Set.univ ∧
      (∀ k : ℂ,q.eval (-k-2)=(-1:ℂ)^(N-1)*q.eval k) ∧
      (∀ k : ℂ,q.eval k=0 → k.re=-1) ∧
      ∀ (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2),
        circularCauchyMoment s N hs k hk hsk /
          (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  obtain ⟨q,hdegree,hanalytic,hreflection,hzeros,hmoment⟩ := exists_entire_normalized_hermitianCauchyMoment s N hs hN
  refine ⟨q,hdegree,hanalytic,hreflection,hzeros,?_⟩
  intro k hk hsk
  rw [circularCauchyMoment_eq_hermitianCauchyMoment]
  exact hmoment k hk hsk

theorem circularCauchyMoment_ne_zero (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2) :
    circularCauchyMoment s N hs k hk hsk≠0 := by
  rw [circularCauchyMoment_eq_hermitianCauchyMoment]
  exact hermitianCauchyMoment_ne_zero s N hs hN k hk hsk

end CauchyMoments
end
