module

public import HuaPickrell.LampertiBarrier
public import HuaPickrell.ScalarSiegmund
public import LaguerreEvolution.Internal.EndpointSymmetricOccupationTest
import Mathlib.Tactic

/-! The literal Vandermonde Doob generator calculation of Lemma 4.2.
Only coordinate product rules, the checked Vandermonde logarithmic derivative,
and the checked scalar-generator eigenfunction identity are used. -/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace HuaPickrell
namespace DoobGenerator

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

noncomputable def independentGenerator (s : ℂ) (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i, generator s n (fun t => f (Function.update z i t)) (z i)

noncomputable def particleGenerator (s : ℂ) (f : (Fin n → ℝ) → ℝ) (x : Chamber n) : ℝ :=
  ∑ i, (a (x.val i) * deriv (deriv (fun t => f (Function.update x.val i t))) (x.val i) +
    particleDrift s n i x * deriv (fun t => f (Function.update x.val i t)) (x.val i))

theorem particleDrift_eq_drift_add_a_reciprocal (s : ℂ) (x : Chamber n) (i : Fin n) :
    particleDrift s n i x = drift s n (x.val i) + a (x.val i) * reciprocalDrift i x.val := by
  unfold particleDrift reciprocalDrift
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Ordinary product rule for the source scalar diffusion generator. -/
theorem scalar_generator_mul (s : ℂ) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : ℝ) :
    generator s n (fun t => f t * g t) z =
      g z * generator s n f z + f z * generator s n g z +
        2 * a z * deriv f z * deriv g z := by
  have hdf := hf.differentiable (by norm_num)
  have hdg := hg.differentiable (by norm_num)
  have he : deriv (fun t => f t * g t) = fun t => deriv f t * g t + f t * deriv g t :=
    funext fun t => deriv_mul (hdf t) (hdg t)
  have hsecond := (((hf.differentiable_deriv_two z).hasDerivAt.mul (hdg z).hasDerivAt).add
    ((hdf z).hasDerivAt.mul (hg.differentiable_deriv_two z).hasDerivAt)).deriv
  change deriv (fun t => deriv f t * g t + f t * deriv g t) z =
    deriv (deriv f) z * g z + deriv f z * deriv g z +
      (deriv f z * deriv g z + f z * deriv (deriv g) z) at hsecond
  unfold generator
  rw [he, hsecond]
  ring

private theorem contDiff_vandermonde_line (z : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ 2 (fun t => vandermonde (Function.update z i t)) := by
  classical
  have hu (j : Fin n) : ContDiff ℝ 2 (fun t : ℝ => Function.update z i t j) := by
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      exact contDiff_id
    · simpa only [Function.update_of_ne h] using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => z j))
  unfold vandermonde
  exact contDiff_prod fun k _ => contDiff_prod fun j _ => (hu j).sub (hu k)

/-- The coordinate product expansion already has the interacting drift. -/
theorem vandermonde_product_generator_coordinate (s : ℂ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Chamber n) (hx : Strict x) (i : Fin n) :
    generator s n (fun t => vandermonde (Function.update x.val i t) * f (Function.update x.val i t)) (x.val i) =
      f x.val * generator s n (fun t => vandermonde (Function.update x.val i t)) (x.val i) +
        vandermonde x.val *
          (a (x.val i) * deriv (deriv (fun t => f (Function.update x.val i t))) (x.val i) +
            particleDrift s n i x * deriv (fun t => f (Function.update x.val i t)) (x.val i)) := by
  have hline : ContDiff ℝ 2 (fun t => f (Function.update x.val i t)) :=
    hf.comp (contDiff_update 2 x.val i)
  rw [scalar_generator_mul s _ _ (contDiff_vandermonde_line x.val i) hline,
    Function.update_eq_self, deriv_vandermonde_update x hx i,
    particleDrift_eq_drift_add_a_reciprocal]
  unfold generator
  ring

/-- Before division, the eigenvalue removes precisely the Vandermonde term. -/
theorem independentGenerator_vandermonde_mul (s : ℂ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Chamber n) (hx : Strict x) :
    independentGenerator s (fun z => vandermonde z * f z) x.val =
      eigenvalue s n * vandermonde x.val * f x.val + vandermonde x.val * particleGenerator s f x := by
  unfold independentGenerator
  simp_rw [vandermonde_product_generator_coordinate s f hf x hx]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, generator_vandermonde]
  unfold particleGenerator
  ring

/-- The exact finite Vandermonde Doob generator formula at every strict point. -/
theorem vandermonde_doob_generator (s : ℂ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Chamber n) (hx : Strict x) :
    (independentGenerator s (fun z => vandermonde z * f z) x.val -
      eigenvalue s n * vandermonde x.val * f x.val) / vandermonde x.val =
        particleGenerator s f x := by
  have hne : vandermonde x.val ≠ 0 := (vandermonde_pos_of_strictMono hx).ne'
  rw [independentGenerator_vandermonde_mul s f hf x hx, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hne]

/-- The same formula uses the literal Fréchet coordinate derivatives employed
by the actual vector Itô theorem. -/
theorem vandermonde_doob_generator_vector (s : ℂ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Chamber n) (hx : Strict x) :
    (independentGenerator s (fun z => vandermonde z * f z) x.val -
      eigenvalue s n * vandermonde x.val * f x.val) / vandermonde x.val =
        ∑ i, (a (x.val i) * vectorSecondPartial f i i x.val +
          particleDrift s n i x * vectorPartial f i x.val) := by
  rw [vandermonde_doob_generator s f hf x hx]
  unfold particleGenerator
  apply Finset.sum_congr rfl
  intro i _
  rw [endpoint_vectorPartial_line n f x.val i ((hf.differentiable (by norm_num)).differentiableAt),
    endpoint_vectorSecondPartial_line n f hf x.val i,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- The same positive eigenfunction after the inverse Lamperti map. -/
noncomputable def sinhVandermonde (y : Fin n → ℝ) : ℝ :=
  vandermonde (fun i => Real.sinh (y i))

private theorem sinhVandermonde_line (y : Fin n → ℝ) (i : Fin n) :
    (fun t => sinhVandermonde (Function.update y i t)) =
      fun t => vandermonde (Function.update (fun j => Real.sinh (y j)) i (Real.sinh t)) := by
  classical
  funext t
  unfold sinhVandermonde
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

private theorem deriv_comp_sinh (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v) :
    deriv (fun t => v (Real.sinh t)) = fun t => deriv v (Real.sinh t) * Real.cosh t := by
  funext t
  exact (((hv.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp t
    (Real.hasDerivAt_sinh t)).deriv

private theorem second_deriv_comp_sinh (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v) (t : ℝ) :
    deriv (deriv (fun r => v (Real.sinh r))) t =
      deriv (deriv v) (Real.sinh t) * Real.cosh t ^ 2 + deriv v (Real.sinh t) * Real.sinh t := by
  rw [deriv_comp_sinh v hv]
  have h := (((hv.differentiable_deriv_two (Real.sinh t)).hasDerivAt.comp t
    (Real.hasDerivAt_sinh t)).mul (Real.hasDerivAt_cosh t)).deriv
  change deriv (fun r => deriv v (Real.sinh r) * Real.cosh r) t = _ at h
  rw [h]
  simp only [Function.comp_def]
  ring

/-- Exact first and second coordinate jets of the hyperbolic Vandermonde. -/
theorem sinhVandermonde_coordinate_jets (y : Fin n → ℝ) (i : Fin n) :
    deriv (fun t => sinhVandermonde (Function.update y i t)) (y i) =
      deriv (fun t => vandermonde (Function.update (fun j => Real.sinh (y j)) i t)) (Real.sinh (y i)) *
        Real.cosh (y i) ∧
    deriv (deriv (fun t => sinhVandermonde (Function.update y i t))) (y i) =
      deriv (deriv (fun t => vandermonde (Function.update (fun j => Real.sinh (y j)) i t)))
          (Real.sinh (y i)) * Real.cosh (y i) ^ 2 +
        deriv (fun t => vandermonde (Function.update (fun j => Real.sinh (y j)) i t))
          (Real.sinh (y i)) * Real.sinh (y i) := by
  rw [sinhVandermonde_line]
  exact ⟨congrFun (deriv_comp_sinh _ (contDiff_vandermonde_line _ i)) (y i),
    second_deriv_comp_sinh _ (contDiff_vandermonde_line _ i) (y i)⟩

theorem scalar_lamperti_drift_identity (s : ℂ) (n : ℕ) (y : ℝ) :
    Real.sinh y + ScalarSiegmund.hpLampertiDrift s n y * Real.cosh y = drift s n (Real.sinh y) := by
  unfold ScalarSiegmund.hpLampertiDrift drift
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos y).ne']
  ring

/-- The independent additive scalar generator has the same Vandermonde
eigenvalue after applying `sinh` to every coordinate. -/
theorem additiveGenerator_sinhVandermonde (s : ℂ) (y : Fin n → ℝ) :
    (∑ i, (deriv (deriv (fun t => sinhVandermonde (Function.update y i t))) (y i) +
      ScalarSiegmund.hpLampertiDrift s n (y i) *
        deriv (fun t => sinhVandermonde (Function.update y i t)) (y i))) =
      eigenvalue s n * sinhVandermonde y := by
  have hi (i : Fin n) :
      deriv (deriv (fun t => sinhVandermonde (Function.update y i t))) (y i) +
        ScalarSiegmund.hpLampertiDrift s n (y i) *
          deriv (fun t => sinhVandermonde (Function.update y i t)) (y i) =
      generator s n (fun t => vandermonde (Function.update (fun j => Real.sinh (y j)) i t))
        (Real.sinh (y i)) := by
    rw [(sinhVandermonde_coordinate_jets y i).1, (sinhVandermonde_coordinate_jets y i).2]
    have hb := scalar_lamperti_drift_identity s n (y i)
    unfold generator a
    rw [← Real.cosh_sq']
    linear_combination deriv (fun t => vandermonde
      (Function.update (fun j => Real.sinh (y j)) i t)) (Real.sinh (y i)) * hb
  simp_rw [hi]
  exact generator_vandermonde s (fun j => Real.sinh (y j))

theorem sinhVandermonde_pos (y : Chamber n) (hy : Strict y) : 0 < sinhVandermonde y.val :=
  vandermonde_pos_of_strictMono (Real.sinh_strictMono.comp hy)

/-- At strict points the first hyperbolic jet is the eigenfunction times its
logarithmic derivative, with no denominator at a collision. -/
theorem deriv_sinhVandermonde_update (y : Chamber n) (hy : Strict y) (i : Fin n) :
    deriv (fun t => sinhVandermonde (Function.update y.val i t)) (y.val i) =
      (Real.cosh (y.val i) * reciprocalDrift i (sinhChamber y).val / 2) * sinhVandermonde y.val := by
  have hx : Strict (sinhChamber y) := Real.sinh_strictMono.comp hy
  rw [(sinhVandermonde_coordinate_jets y.val i).1]
  have h := deriv_vandermonde_update (sinhChamber y) hx i
  change deriv (fun t => vandermonde (Function.update (fun j => Real.sinh (y.val j)) i t))
    (Real.sinh (y.val i)) = _ at h
  rw [h]
  change _ = (Real.cosh (y.val i) * reciprocalDrift i (sinhChamber y).val / 2) *
    vandermonde (sinhChamber y).val
  ring

/-- The Lamperti interacting drift is precisely the independent additive
scalar drift plus twice the logarithmic derivative of `Δ(sinh y)`. -/
theorem additiveParticleDrift_eq_doob_drift (s : ℂ) (y : Chamber n) (hy : Strict y) (i : Fin n) :
    additiveParticleDrift s i y = ScalarSiegmund.hpLampertiDrift s n (y.val i) +
      2 * deriv (fun t => sinhVandermonde (Function.update y.val i t)) (y.val i) /
        sinhVandermonde y.val := by
  have hne : sinhVandermonde y.val ≠ 0 := (sinhVandermonde_pos y hy).ne'
  have hc : Real.cosh (y.val i) ≠ 0 := (Real.cosh_pos _).ne'
  have hs := sinh_particleDrift s i y hy
  rw [particleDrift_eq_drift_add_a_reciprocal] at hs
  have hb := scalar_lamperti_drift_identity s n (y.val i)
  rw [deriv_sinhVandermonde_update y hy i]
  have hcancel : 2 * ((Real.cosh (y.val i) * reciprocalDrift i (sinhChamber y).val / 2) *
      sinhVandermonde y.val) / sinhVandermonde y.val =
      Real.cosh (y.val i) * reciprocalDrift i (sinhChamber y).val := by
    field_simp [hne]
  rw [hcancel]
  change reciprocalDrift i y.val + lampertiRemainder s n i y.val = _
  change Real.cosh (y.val i) * (reciprocalDrift i y.val + lampertiRemainder s n i y.val) +
      Real.sinh (y.val i) = drift s n (Real.sinh (y.val i)) +
        a (Real.sinh (y.val i)) * reciprocalDrift i (sinhChamber y).val at hs
  have ha : a (Real.sinh (y.val i)) = Real.cosh (y.val i) ^ 2 := by
    rw [a, Real.cosh_sq']
  rw [ha] at hs
  apply (mul_left_cancel₀ hc)
  nlinarith only [hs, hb]

theorem additiveParticleDrift_eq_lamperti_add_logDeriv (s : ℂ)
    (y : Chamber n) (hy : Strict y) (i : Fin n) :
    additiveParticleDrift s i y = ScalarSiegmund.hpLampertiDrift s n (y.val i) +
      2 * logDeriv (fun t => sinhVandermonde (Function.update y.val i t)) (y.val i) := by
  rw [logDeriv_apply, Function.update_eq_self, additiveParticleDrift_eq_doob_drift s y hy i]
  ring

end DoobGenerator
end HuaPickrell
