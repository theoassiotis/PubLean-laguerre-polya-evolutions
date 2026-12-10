module
public import CauchyMoments.HermitianAbsoluteMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real absolute-power traces, the zero exponent, and the actual complex Q moment. -/
public section
noncomputable section
open Matrix MeasureTheory
namespace CauchyMoments

theorem hermitianAbsolutePowerTrace_eq_spectral {N : ℕ} (y : ℝ) (H : HermitianMatrix N) :
    hermitianAbsolutePowerTrace y H=∑i : Fin N,|H.isHermitian.eigenvalues i|^y := by
  unfold hermitianAbsolutePowerTrace
  rw [trace_real_cfc_of_isHermitian _ H.isHermitian]
  simp only [Complex.re_sum,Complex.ofReal_re]

/-- At exponent zero the source functional-calculus trace is exactly N,
including matrices with zero eigenvalues. -/
theorem hermitianAbsolutePowerTrace_zero {N : ℕ} (H : HermitianMatrix N) :
    hermitianAbsolutePowerTrace 0 H=(N:ℝ) := by
  rw [hermitianAbsolutePowerTrace_eq_spectral]
  simp only [Real.rpow_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem hermitianAbsoluteMoment_zero (s : ℝ) (N : ℕ) (hs : 0<s) :
    hermitianAbsoluteMoment s 0 N hs=(N:ℝ) := by
  unfold hermitianAbsoluteMoment
  simp only [hermitianAbsolutePowerTrace_zero,integral_const,probReal_univ,one_smul]

theorem integrable_hermitianAbsolutePowerTrace_nonneg (s y : ℝ) (N : ℕ)
    (hs : 1/2<s) (hy : 0≤y) (hys : y<2*s+1) :
    Integrable (hermitianAbsolutePowerTrace y) (hermitianCauchyMeasure s N (by linarith)) := by
  rcases hy.eq_or_lt with rfl|hy
  · change Integrable (fun H : HermitianMatrix N => hermitianAbsolutePowerTrace 0 H) _
    simp_rw [hermitianAbsolutePowerTrace_zero]
    exact integrable_const _
  · exact integrable_hermitianAbsolutePowerTrace s y N hs hy hys

/-- The existing source Q observable at a real exponent is the actual sum
of two real functional-calculus absolute-power traces. -/
theorem trace_hermitianMomentObservable_ofReal {N : ℕ} (k : ℝ) (H : HermitianMatrix N) :
    Matrix.trace (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian (k:ℂ))=
      ((hermitianAbsolutePowerTrace (2*k+2) H+hermitianAbsolutePowerTrace (2*k) H:ℝ):ℂ) := by
  rw [trace_hermitianMomentObservable,hermitianAbsolutePowerTrace_eq_spectral,
    hermitianAbsolutePowerTrace_eq_spectral,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (2:ℂ)*(k:ℂ)+2=((2*k+2:ℝ):ℂ) by push_cast;rfl,
    show (2:ℂ)*(k:ℂ)=((2*k:ℝ):ℂ) by push_cast;rfl,
    ←Complex.ofReal_cpow (abs_nonneg _),←Complex.ofReal_cpow (abs_nonneg _)]

/-- The actual matrix Q expectation decomposes into actual absolute moments;
all integrability, including k=0, is proved internally. -/
theorem hermitianCauchyMoment_ofReal_eq_absoluteMoments (s k : ℝ) (N : ℕ)
    (hs : 1/2<s) (hk : 0≤k) (hks : k<s-1/2) :
    hermitianCauchyMoment s N (by linarith) (k:ℂ) (by simpa using (show -1/2<k by linarith))
      (by simpa using hks)=
      ((hermitianAbsoluteMoment s (2*k+2) N (by linarith)+
        hermitianAbsoluteMoment s (2*k) N (by linarith):ℝ):ℂ) := by
  unfold hermitianCauchyMoment
  simp_rw [trace_hermitianMomentObservable_ofReal]
  rw [integral_complex_ofReal,integral_add
    (integrable_hermitianAbsolutePowerTrace_nonneg s (2*k+2) N hs (by linarith) (by linarith))
    (integrable_hermitianAbsolutePowerTrace_nonneg s (2*k) N hs (by linarith) (by linarith))]
  rfl

end CauchyMoments
end
