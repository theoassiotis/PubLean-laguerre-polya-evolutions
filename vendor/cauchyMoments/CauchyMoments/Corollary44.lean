module
public import CauchyMoments.CircularCauchyMoment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Corollary 4.4, literal Haar-relative expectation and printed equation (40) comparison. -/

public section
noncomputable section
open Matrix MeasureTheory Polynomial
namespace CauchyMoments

/-- Source equation (39) as an actual Haar-relative expectation on its
proved full-measure chart, independent of the choice of Haar probability. -/
theorem circularCauchyMoment_eq_source_haar_integral (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    circularCauchyMoment s N hs k hk hsk=
      ∫ U : CayleyUnitaryChart N,
        (∑ i : Fin N,((|Real.tan (circularEigenangles U i/2)|:ℝ):ℂ)^(2*k)*
          (((Real.cos (circularEigenangles U i/2)^2)⁻¹:ℝ):ℂ))
        ∂(ν.withDensity (fun V : Matrix.unitaryGroup (Fin N) ℂ => ENNReal.ofReal
          (‖Matrix.det (1+(V:Matrix (Fin N) (Fin N) ℂ))‖^(2*s)/printedCircularNormalizer s N))).comap
            (Subtype.val : CayleyUnitaryChart N → Matrix.unitaryGroup (Fin N) ℂ) := by
  rw [circularCauchyMoment,circularJacobiChartMeasure_eq_haar_comap s N hs ν]
  rfl

/-- The printed equation (40) normalized by its two k-dependent Gamma
factors, on the explicit nonpole domain of the printed prefactor. -/
theorem normalized_circularCauchyMoment_eq_printedEq40 (s : ℝ) (n : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2)
    (hnonpole : ∀ m : ℕ,(s:ℂ)+1/2≠(m:ℂ)) :
    circularCauchyMoment s (n+1) hs k hk hsk /
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=
      (Complex.I^(-(n:ℤ))*Complex.Gamma (1/2-(s:ℂ)-((n+1:ℕ):ℂ)) /
        (Complex.Gamma ((s:ℂ)+3/2)*Complex.Gamma (-(s:ℂ)-1/2)) *
          ((s:ℂ)*(2*(s:ℂ)+((n+1:ℕ):ℂ)))/(2*(Real.sqrt Real.pi:ℂ)))*
            (continuousHahn s hs n).eval (-Complex.I*(k+1)) := by
  rw [circularCauchyMoment_eq_hermitianCauchyMoment,hermitianCauchyMoment_eq_eigenvalueMoment]
  exact cauchyEigenvalueMoment_eq_printedEq37_off_poles s n hs k hk hsk hnonpole

/-- Literal printed equation (40), with its original Gamma quotient and
phase, wherever those printed Gamma factors have no poles. -/
theorem circularCauchyMoment_eq_printedEq40 (s : ℝ) (n : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2)
    (hnonpole : ∀ m : ℕ,(s:ℂ)+1/2≠(m:ℂ)) :
    circularCauchyMoment s (n+1) hs k hk hsk=
      (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2) /
        (Complex.Gamma ((s:ℂ)+3/2)*Complex.Gamma (-(s:ℂ)-1/2)*(Real.sqrt Real.pi:ℂ)))*
          (Complex.I^(-(n:ℤ))/2)*Complex.Gamma (1/2-(s:ℂ)-((n+1:ℕ):ℂ))*
            ((s:ℂ)*(2*(s:ℂ)+((n+1:ℕ):ℂ)))*
              (continuousHahn s hs n).eval (-Complex.I*(k+1)) := by
  have he := normalized_circularCauchyMoment_eq_printedEq40 s n hs k hk hsk hnonpole
  have hd : Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)≠0 := by
    apply mul_ne_zero
    · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num; linarith)
    · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num; linarith)
  apply (div_eq_iff hd).mp at he
  rw [he]
  ring

/-- The source Hahn variable is exactly x when k=ix-1. The all-positive
regular formula includes the removable printed-prefactor poles. -/
theorem circularCauchyMoment_eq_continuousHahn_source_variable (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N)
    (x : ℂ) (hk : -1/2<(Complex.I*x-1).re) (hsk : (Complex.I*x-1).re<s-1/2) :
    circularCauchyMoment s N hs (Complex.I*x-1) hk hsk=
      Complex.I^(N-1)*Complex.ofReal (s*(2*s+(N:ℝ))/
        (2*Real.sqrt Real.pi*Real.Gamma (s+(N:ℝ)+1/2)))*
          Complex.Gamma (Complex.I*x-1+1/2)*Complex.Gamma ((s:ℂ)-(Complex.I*x-1)-1/2)*
            (continuousHahn s hs (N-1)).eval x := by
  rw [circularCauchyMoment_eq_continuousHahn s N hs hN]
  have hx : -Complex.I*(Complex.I*x-1+1)=x := by
    ring_nf
    norm_num [Complex.I_sq]
  rw [hx]

/-- Any everywhere-defined version agreeing with the intrinsic source sum
on its full-mass chart has the same actual circular expectation. -/
theorem integral_circularMoment_extension (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2)
    (g : Matrix.unitaryGroup (Fin N) ℂ → ℂ)
    (hg : ∀ U : CayleyUnitaryChart N,g U.val=circularMomentObservable k U) :
    (∫ U,g U ∂circularJacobiMeasure s N hs)=circularCauchyMoment s N hs k hk hsk := by
  let i : CayleyUnitaryChart N → Matrix.unitaryGroup (Fin N) ℂ := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe (isOpen_cayleyUnitaryChart N).measurableSet
  have he := hi.integral_map (μ := circularJacobiChartMeasure s N hs) g
  rw [map_circularJacobiChartMeasure_subtype] at he
  rw [he,circularCauchyMoment]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall hg

theorem integrable_circularMoment_extension (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2)
    (g : Matrix.unitaryGroup (Fin N) ℂ → ℂ)
    (hg : ∀ U : CayleyUnitaryChart N,g U.val=circularMomentObservable k U) :
    Integrable g (circularJacobiMeasure s N hs) := by
  let i : CayleyUnitaryChart N → Matrix.unitaryGroup (Fin N) ℂ := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe (isOpen_cayleyUnitaryChart N).measurableSet
  rw [←map_circularJacobiChartMeasure_subtype s N hs]
  apply hi.integrable_map_iff.mpr
  exact (integrable_circularMomentObservable s N hs k hk hsk).congr (Filter.Eventually.of_forall (fun U => (hg U).symm))

/-- Corollary 4.4: the literal circular observable is integrable on the
source strip, has the continuous-Hahn moment formula for every s>0, and
its Gamma-normalized moment has the entire continuation, reflection and
vertical zero line claimed in the source. -/
theorem corollary4_4 (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (∀ (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2),
      Integrable (circularMomentObservable k) (circularJacobiChartMeasure s N hs) ∧
      circularCauchyMoment s N hs k hk hsk=
        Complex.I^(N-1)*Complex.ofReal (s*(2*s+(N:ℝ))/
          (2*Real.sqrt Real.pi*Real.Gamma (s+(N:ℝ)+1/2)))*
            Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2)*
              (continuousHahn s hs (N-1)).eval (-Complex.I*(k+1))) ∧
    ∃ q : ℂ[X],q.natDegree=N-1 ∧
      AnalyticOnNhd ℂ (fun k : ℂ => q.eval k) Set.univ ∧
      (∀ k : ℂ,q.eval (-k-2)=(-1:ℂ)^(N-1)*q.eval k) ∧
      (∀ k : ℂ,q.eval k=0 → k.re=-1) ∧
      ∀ (k : ℂ) (hk : -1/2<k.re) (hsk : k.re<s-1/2),
        circularCauchyMoment s N hs k hk hsk /
          (Complex.Gamma (k+1/2)*Complex.Gamma ((s:ℂ)-k-1/2))=q.eval k := by
  refine ⟨?_,exists_entire_normalized_circularCauchyMoment s N hs hN⟩
  intro k hk hsk
  exact ⟨integrable_circularMomentObservable s N hs k hk hsk,
    circularCauchyMoment_eq_continuousHahn s N hs hN k hk hsk⟩

end CauchyMoments
end
