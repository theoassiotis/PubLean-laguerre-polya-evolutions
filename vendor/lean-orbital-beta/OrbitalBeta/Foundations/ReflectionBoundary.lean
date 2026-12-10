module

public import OrbitalBeta.Foundations.Reflection
public import OrbitalBeta.Foundations.OVStatistics
public import OrbitalBeta.Foundations.DiagonalCharacteristic



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

theorem alphaPlusAt_reflectArray (a : Draft.Array) (n k : ℕ) :
    alphaPlusAt (reflectArray a) n k = alphaMinusAt a n k := by
  by_cases hk : k < n+1
  · have hrev : (⟨k,hk⟩ : Fin (n+1)).rev = ⟨n-k, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    simp only [alphaPlusAt, alphaMinusAt, dite_eq_left hk, reflectArray, reflectRow_val, hrev]
  · simp only [alphaPlusAt, alphaMinusAt, dite_eq_right hk]

theorem alphaMinusAt_reflectArray (a : Draft.Array) (n k : ℕ) :
    alphaMinusAt (reflectArray a) n k = alphaPlusAt a n k := by
  simpa only [reflectArray_involutive] using
    (alphaPlusAt_reflectArray (reflectArray a) n k).symm

theorem gamma1At_reflectArray (a : Draft.Array) (n : ℕ) :
    gamma1At (reflectArray a) n = -gamma1At a n := by
  simp only [gamma1At, reflectArray, rowSum_reflectRow, neg_div]

theorem deltaAt_reflectArray (a : Draft.Array) (n : ℕ) :
    deltaAt (reflectArray a) n = deltaAt a n := by
  simp only [deltaAt, reflectArray, reflectRow_val, neg_div, neg_sq]
  exact Equiv.sum_comp Fin.revPerm (fun i => ((a n).val i / (n+1 : ℕ))^2)

theorem ovLimit_reflectArray {a : Draft.Array} {ω : Omega} (h : OVLimit a ω) :
    OVLimit (reflectArray a) (reflectOmega ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simpa only [alphaPlusAt_reflectArray, reflectOmega] using h.2.1 k
  · intro k
    simpa only [alphaMinusAt_reflectArray, reflectOmega] using h.1 k
  · change Tendsto (fun n => gamma1At (reflectArray a) n) atTop (𝓝 (-ω.gamma1))
    simpa only [gamma1At_reflectArray] using h.2.2.1.neg
  · change Tendsto (fun n => deltaAt (reflectArray a) n) atTop (𝓝 (reflectOmega ω).delta)
    simpa only [deltaAt_reflectArray, reflectOmega_delta] using h.2.2.2

theorem ovLimit_reflectArray_iff (a : Draft.Array) (ω : Omega) :
    OVLimit (reflectArray a) (reflectOmega ω) ↔ OVLimit a ω := by
  constructor
  · intro h
    simpa only [reflectArray_involutive, reflectOmega_involutive] using ovLimit_reflectArray h
  · exact ovLimit_reflectArray

theorem continuous_reflectOmega : Continuous reflectOmega := by
  apply continuous_induced_rng.mpr
  have h := continuous_alphaMinus.prodMk
    (continuous_alphaPlus.prodMk (continuous_gamma1.neg.prodMk continuous_delta))
  change Continuous (fun ω : Omega =>
    (ω.alphaMinus, ω.alphaPlus, -ω.gamma1, (reflectOmega ω).delta))
  simp_rw [reflectOmega_delta]
  exact h

theorem measurable_reflectOmega : Measurable reflectOmega :=
  continuous_reflectOmega.measurable

theorem gammaFactor_neg_argument (α θ x : ℝ) :
    gammaFactor α θ (-x) = gammaFactor (-α) θ x := by
  unfold gammaFactor
  push_cast
  congr 1
  · congr 1
    ring
  · congr 1
    ring

theorem characteristic_reflectOmega (ω : Omega) (θ : Theta) (x : ℝ) :
    characteristic (reflectOmega ω) θ x = characteristic ω θ (-x) := by
  cases θ with
  | infinity =>
    simp only [characteristic, reflectOmega, Complex.ofReal_neg]
    congr 1
    ring
  | finite t =>
    have he : Complex.exp (Complex.I * ((-ω.gamma1 : ℝ) : ℂ) * (x : ℂ) -
        (ω.gamma2 : ℂ) * (x : ℂ)^2 / (2 * (t.val : ℂ))) =
        Complex.exp (Complex.I * (ω.gamma1 : ℂ) * ((-x : ℝ) : ℂ) -
        (ω.gamma2 : ℂ) * ((-x : ℝ) : ℂ)^2 / (2 * (t.val : ℂ))) := by
      congr 1
      push_cast
      ring
    simp only [characteristic, reflectOmega]
    rw [he]
    simp_rw [gammaFactor_neg_argument, neg_neg]
    ring

theorem finiteDiagonalLaw_reflectOmega (t : PositiveTheta) (ω : Omega) :
    finiteDiagonalLaw t (reflectOmega ω) = (finiteDiagonalLaw t ω).map Neg.neg := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_finiteDiagonalLaw, characteristic_reflectOmega]
  rw [show (Neg.neg : ℝ → ℝ) = (fun y : ℝ => (-1 : ℝ)*y) by funext y; ring,
    charFun_map_mul, neg_one_mul, charFun_finiteDiagonalLaw]
  simp only [neg_one_mul]

end OrbitalBeta.Foundations
