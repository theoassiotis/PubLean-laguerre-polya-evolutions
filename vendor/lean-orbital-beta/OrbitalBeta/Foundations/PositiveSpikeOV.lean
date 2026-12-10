module

public import OrbitalBeta.Foundations.PositiveSpikeBoundary
public import OrbitalBeta.Foundations.OVStatistics
public import OrbitalBeta.Foundations.DiagonalCharacteristic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact O-V criterion for nonnegative rank-one spikes above a flat background. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal
namespace OrbitalBeta.Foundations
open Draft

@[simp] theorem positiveSpikeOmega_delta (a : ℝ≥0) (c : ℝ) :
    (positiveSpikeOmega a c).delta = (a : ℝ)^2 := by
  simp [Omega.delta,positiveSpikeOmega]

lemma gamma1At_positiveSpikeRow (c : ℝ) (s : ℕ → ℝ≥0) (n : ℕ) :
    gamma1At (fun n => positiveSpikeRow n c (s n)) n = c+(s n : ℝ)/(n+1 : ℕ) := by
  unfold gamma1At
  rw [rowSum_positiveSpikeRow]
  have hN : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

lemma deltaAt_positiveSpikeRow (c : ℝ) (s : ℕ → ℝ≥0) (n : ℕ) :
    deltaAt (fun n => positiveSpikeRow n c (s n)) n =
      ((s n : ℝ)/(n+1 : ℕ))^2 +
        2*c*((s n : ℝ)/(n+1 : ℕ))*(1/(n+1 : ℕ))+c^2*(1/(n+1 : ℕ)) := by
  unfold deltaAt
  rw [Fin.sum_univ_succ]
  simp only [positiveSpikeRow_zero,positiveSpikeRow_succ,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hN : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma alphaPlusAt_positiveSpikeRow_zero (c : ℝ) (s : ℕ → ℝ≥0) (n : ℕ) :
    alphaPlusAt (fun n => positiveSpikeRow n c (s n)) n 0 =
      max ((c+(s n : ℝ))/(n+1 : ℕ)) 0 := by
  simp only [alphaPlusAt,Nat.zero_lt_succ,dite_true]
  change max (c+(s n : ℝ)) 0/(n+1 : ℕ) = _
  rw [← max_div_div_right (by positivity : (0 : ℝ) ≤ (n+1 : ℕ))]
  simp only [zero_div]

lemma alphaPlusAt_positiveSpikeRow_of_pos (c : ℝ) (s : ℕ → ℝ≥0) {n k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) :
    alphaPlusAt (fun n => positiveSpikeRow n c (s n)) n k = max c 0/(n+1 : ℕ) := by
  have hlt : k < n+1 := by omega
  have hidx : (⟨k,hlt⟩ : Fin (n+1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero] at this
    omega
  simp only [alphaPlusAt,dite_eq_left hlt,positiveSpikeRow,ite_eq_right hidx]

lemma alphaMinusAt_positiveSpikeRow_of_lt (c : ℝ) (s : ℕ → ℝ≥0) {n k : ℕ}
    (hkn : k < n) :
    alphaMinusAt (fun n => positiveSpikeRow n c (s n)) n k = max (-c) 0/(n+1 : ℕ) := by
  have hlt : k < n+1 := by omega
  have hidx : (⟨n-k,by omega⟩ : Fin (n+1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero] at this
    omega
  simp only [alphaMinusAt,dite_eq_left hlt,positiveSpikeRow,ite_eq_right hidx]

/-- The normalized nonnegative spike amplitude is exactly the O-V parameter. -/
theorem ovLimit_positiveSpikeRow (c : ℝ) (s : ℕ → ℝ≥0) (a : ℝ≥0)
    (hs : Tendsto (fun n => (s n : ℝ)/(n+1 : ℕ)) atTop (𝓝 (a : ℝ))) :
    OVLimit (fun n => positiveSpikeRow n c (s n)) (positiveSpikeOmega a c) := by
  have hinv : Tendsto (fun n : ℕ => 1/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hflat (x : ℝ) : Tendsto (fun n : ℕ => x/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_one_div] using hinv.const_mul x
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    by_cases hk : k = 0
    · subst k
      have h := ((hflat c).add hs).max (tendsto_const_nhds (x := (0 : ℝ)))
      simp only [zero_add] at h
      have hmax : max (a : ℝ) 0 = (a : ℝ) := max_eq_left a.property
      rw [hmax] at h
      change Tendsto (fun n => alphaPlusAt (fun n => positiveSpikeRow n c (s n)) n 0) atTop (𝓝 (a : ℝ))
      convert h using 1
      funext n
      rw [alphaPlusAt_positiveSpikeRow_zero,add_div]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      simp only [positiveSpikeOmega_alphaPlus,ite_eq_right hk]
      apply (hflat (max c 0)).congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (alphaPlusAt_positiveSpikeRow_of_pos c s hkpos hn).symm
  · intro k
    apply (hflat (max (-c) 0)).congr'
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    exact (alphaMinusAt_positiveSpikeRow_of_lt c s (by omega)).symm
  · change Tendsto (gamma1At (fun n => positiveSpikeRow n c (s n))) atTop (𝓝 (c+(a : ℝ)))
    convert hs.const_add c using 1
    funext n
    exact gamma1At_positiveSpikeRow c s n
  · have h := ((hs.pow 2).add (((hs.const_mul (2*c)).mul hinv))).add (hinv.const_mul (c^2))
    simp only [mul_zero,add_zero] at h
    rw [positiveSpikeOmega_delta]
    convert h using 1
    funext n
    exact deltaAt_positiveSpikeRow c s n

theorem ovLimit_positiveSpikeRow_iff (c : ℝ) (s : ℕ → ℝ≥0) (a : ℝ≥0) :
    OVLimit (fun n => positiveSpikeRow n c (s n)) (positiveSpikeOmega a c) ↔
      Tendsto (fun n => (s n : ℝ)/(n+1 : ℕ)) atTop (𝓝 (a : ℝ)) := by
  constructor
  · intro h
    have hmean := h.2.2.1.sub_const c
    simpa only [gamma1At_positiveSpikeRow,positiveSpikeOmega_gamma1,add_sub_cancel_left] using hmean
  · exact ovLimit_positiveSpikeRow c s a

/-- The actual scalar law of this restricted boundary family is an affine Gamma law. -/
theorem finiteDiagonalLaw_positiveSpikeOmega (t : PositiveTheta) (a : ℝ≥0) (c : ℝ) :
    finiteDiagonalLaw t (positiveSpikeOmega a c) =
      (gammaMeasure t.val t.val).map (fun y : ℝ => c+(a : ℝ)*y) := by
  let : IsProbabilityMeasure (gammaMeasure t.val t.val) :=
    isProbabilityMeasure_gammaMeasure t.property t.property
  apply Measure.ext_of_charFun
  funext x
  have hz : gammaFactor 0 t.val x = 1 := by simp [gammaFactor]
  have hp : (∏' k, gammaFactor ((positiveSpikeOmega a c).alphaPlus k) t.val x) =
      gammaFactor (a : ℝ) t.val x := by
    have hfac (k : ℕ) : gammaFactor ((positiveSpikeOmega a c).alphaPlus k) t.val x =
        if k = 0 then gammaFactor (a : ℝ) t.val x else 1 := by
      by_cases hk : k = 0
      · simp only [positiveSpikeOmega_alphaPlus,hk,ite_true]
      · simp only [positiveSpikeOmega_alphaPlus,ite_eq_right hk,hz]
    simp_rw [hfac]
    exact tprod_ite_eq 0 (fun _ => gammaFactor (a : ℝ) t.val x)
  have hm : (∏' k, gammaFactor (-((positiveSpikeOmega a c).alphaMinus k)) t.val x) = 1 := by
    simp only [positiveSpikeOmega_alphaMinus,neg_zero,hz,tprod_one]
  rw [charFun_finiteDiagonalLaw]
  have hfun : (fun y : ℝ => c+(a : ℝ)*y) =
      (fun y : ℝ => y+(c+(a : ℝ))) ∘ (fun y : ℝ => (a : ℝ)*(y-1)) := by
    funext y
    simp only [Function.comp_apply]
    ring
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_add_const,
    charFun_centered_scaled_gammaMeasure t.property]
  simp only [characteristic,positiveSpikeOmega_gamma1,positiveSpikeOmega_gamma2,hp,hm,
    Complex.ofReal_zero,zero_mul,zero_div,sub_zero,mul_one,RCLike.inner_apply,conj_trivial]
  rw [mul_comm]
  congr 1
  congr 1
  push_cast
  ring

end OrbitalBeta.Foundations
