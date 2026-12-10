import ISDE.Characteristic.OmittedParticle
import OV.Zeros
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The branch-independent logarithmic-derivative convergence in (129).
The proof uses locally uniform entire-function convergence, Weierstrass
differentiation, and the nonvanishing of the omitted product. -/

open Filter Finset Metric Set Topology
open scoped Topology

namespace ISDE

open OrbitalBetaRandomEntire

/-- The paper's Proposition 4.2 in the equivalent unscaled-row convention. -/
theorem tendstoLocallyUniformlyOn_unscaledReverseCharacteristic {N : ℕ → ℕ}
    (x : (n : ℕ) → WFin (N n)) (a : OmegaPlus)
    (hx : Tendsto (fun n => embedUnscaled (x n)) atTop (𝓝 a)) :
    TendstoLocallyUniformlyOn (fun n z => reverseCharacteristic (x n) (z / (N n : ℂ)))
      (positiveEntire a) atTop univ := by
  have h := tendstoLocallyUniformlyOn_reverseCharacteristic (fun n => scaleFiniteRow (x n)) a hx
  have he : (fun n => reverseCharacteristic (scaleFiniteRow (x n))) =
      (fun n z => reverseCharacteristic (x n) (z / (N n : ℂ))) := by
    funext n z
    unfold reverseCharacteristic
    apply prod_congr rfl
    intro i _
    change (1 - (↑((x n).val i / (N n : ℝ)) : ℂ) * z) = 1 - ((x n).val i : ℂ) * (z / (N n : ℂ))
    push_cast
    ring
  exact he ▸ h

/-- All zeros in the positive entire function are exactly the reciprocal
nonzero particle coordinates. The enhanced mass contributes no zeros. -/
theorem positiveEntire_eq_zero_iff (a : OmegaPlus) (z : ℂ) :
    positiveEntire a z = 0 ↔ ∃ i, z * ((particles a).val i : ℂ) = 1 := by
  have h : positiveEntire a z = OV.E (toParameters (orbitalPositive a)) z := by
    simp [positiveEntire, OV.E, OV.canonicalProduct]
  rw [h, OV.E_eq_zero_iff]
  simp

theorem positiveEntire_omitParticle_ne_zero_of_isolated (a : OmegaPlus) (i : ℕ)
    (hpos : 0 < (particles a).val i)
    (hsep : ∀ j ≠ i, (particles a).val j ≠ (particles a).val i) :
    positiveEntire (omitParticle i a) (((particles a).val i : ℂ)⁻¹) ≠ 0 := by
  have hi : ((particles a).val i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [ne_eq, positiveEntire_eq_zero_iff]
  rintro ⟨j,hj⟩
  have he : ((particles (omitParticle i a)).val j : ℂ) = ((particles a).val i : ℂ) := by
    apply mul_left_cancel₀ (inv_ne_zero hi)
    rw [hj, inv_mul_cancel₀ hi]
  have he' : (particles (omitParticle i a)).val j = (particles a).val i := Complex.ofReal_inj.mp he
  by_cases hji : j < i
  · rw [particles_omitParticle_of_lt hji] at he'
    exact hsep j hji.ne he'
  · rw [particles_omitParticle_of_le (not_lt.mp hji)] at he'
    exact hsep (j+1) (by omega) he'

theorem positiveEntire_omitParticle_ne_zero (a : OmegaPlus) (ha : IsStrict (particles a)) (i : ℕ) :
    positiveEntire (omitParticle i a) (((particles a).val i : ℂ)⁻¹) ≠ 0 :=
  positiveEntire_omitParticle_ne_zero_of_isolated a i (ha.2 i)
    (fun _ hji he => hji (ha.1.injective he))

private theorem tendsto_at_moving_point {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z : ℕ → ℂ} {z₀ : ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop univ) (hf : ContinuousAt f z₀)
    (hz : Tendsto z atTop (𝓝 z₀)) : Tendsto (fun n => F n (z n)) atTop (𝓝 (f z₀)) := by
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hF
    (closedBall z₀ 1) (subset_univ _) (isCompact_closedBall _ _)
  have hm : ∀ᶠ n in atTop, z n ∈ closedBall z₀ 1 := hz (closedBall_mem_nhds _ zero_lt_one)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h₁ := (Metric.tendstoUniformlyOn_iff.mp hU) (ε/2) (half_pos hε)
  have h₂ := (Metric.tendsto_atTop.mp (hf.tendsto.comp hz)) (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.and (h₁.and (eventually_atTop.mpr h₂)))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨hnmem, hn₁, hn₂⟩ := hN n hn
  have h₃ := hn₁ (z n) hnmem
  rw [dist_comm] at h₃
  change dist (f (z n)) (f z₀) < ε/2 at hn₂
  exact (dist_triangle _ (f (z n)) _).trans_lt (by linarith)

private theorem differentiable_omittedCharacteristicSquare {N : ℕ} (i : Fin (N+1)) (x : WFin (N+1)) :
    Differentiable ℂ (omittedCharacteristicSquare i x) := by
  rw [show omittedCharacteristicSquare i x = (fun z => reverseCharacteristic (omitFiniteParticle i x) z ^ 2) from
    funext (omittedCharacteristicSquare_eq i x)]
  unfold reverseCharacteristic
  fun_prop

/-- Equation (129) in branch-independent form: both derivatives are taken
before evaluation at the moving reciprocal coordinate. -/
theorem tendsto_omittedCharacteristic_logDerivative {N : ℕ → ℕ} {i : ℕ}
    (x : (n : ℕ) → WFin (N n+1)) (indexExists : ∀ n, i < N n+1) (a : OmegaPlus)
    (hx : Tendsto (fun n => embedScaled (x n)) atTop (𝓝 a)) (ha : IsStrict (particles a)) :
    let F (n : ℕ) := omittedCharacteristicSquare ⟨i,indexExists n⟩ (x n)
    let f (z : ℂ) := positiveEntire (omitParticle i a) z ^ 2
    let z (n : ℕ) := (((x n).val ⟨i,indexExists n⟩ : ℝ) : ℂ)⁻¹
    let z₀ := ((particles a).val i : ℂ)⁻¹
    Tendsto (fun n => deriv (F n) (z n) / F n (z n)) atTop (𝓝 (deriv f z₀ / f z₀)) := by
  dsimp only
  let F (n : ℕ) := omittedCharacteristicSquare ⟨i,indexExists n⟩ (x n)
  let f (z : ℂ) := positiveEntire (omitParticle i a) z ^ 2
  let z (n : ℕ) := (((x n).val ⟨i,indexExists n⟩ : ℝ) : ℂ)⁻¹
  let z₀ := ((particles a).val i : ℂ)⁻¹
  change Tendsto (fun n => deriv (F n) (z n) / F n (z n)) atTop (𝓝 (deriv f z₀ / f z₀))
  have h := tendstoLocallyUniformlyOn_omittedCharacteristicSquare x indexExists a hx
  have hD : TendstoLocallyUniformlyOn (fun n => deriv (F n)) (deriv f) atTop univ :=
    h.deriv (.of_forall fun n => (differentiable_omittedCharacteristicSquare _ _).differentiableOn) isOpen_univ
  have hparticle := (((continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)).tendsto a).comp hx
  have hcoord : Tendsto (fun n => (x n).val ⟨i,indexExists n⟩) atTop (𝓝 ((particles a).val i)) := by
    exact hparticle.congr fun n => dite_eq_left (indexExists n)
  have hz : Tendsto z atTop (𝓝 z₀) :=
    ((Complex.continuous_ofReal.tendsto _).comp hcoord).inv₀ (Complex.ofReal_ne_zero.mpr (ha.2 i).ne')
  have hfd : Differentiable ℂ f := (differentiable_positiveEntire _).pow 2
  have hfn : f z₀ ≠ 0 := pow_ne_zero _ (positiveEntire_omitParticle_ne_zero a ha i)
  exact (tendsto_at_moving_point hD (hfd.analyticAt z₀).deriv.continuousAt hz).div
    (tendsto_at_moving_point h hfd.continuous.continuousAt hz) hfn

end ISDE
