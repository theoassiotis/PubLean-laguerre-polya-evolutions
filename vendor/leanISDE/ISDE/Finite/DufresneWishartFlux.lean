import ISDE.Finite.SymmetricGenerator
import CauchyMoments.CauchyEigenvalueEnsemble
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! Boundary flux for the isotropic complex Dufresne diffusion. The inverse
coordinates follow Rider–Valkó (45) at β = 2. The full positive orthant
avoids artificial collision-boundary terms in the squared Vandermonde. -/

open Filter MeasureTheory Set Polynomial
open scoped ContDiff Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

/-- The unnormalized complex Wishart density in inverse coordinates. -/
noncomputable def dufresneWishartWeight (η : ℝ) (p : Fin N → ℝ) : ℝ :=
  (∏ j, (p j) ^ η * Real.exp (-(p j))) * CauchyMoments.eigenvalueVandermonde p ^ 2

/-- The reciprocal-coordinate probability flux for a physical compact test. -/
noncomputable def dufresneWishartFlux (η : ℝ) (u : (Fin N → ℝ) → ℝ)
    (i : Fin N) (p : Fin N → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * dufresneWishartWeight η p * vectorPartial u i (fun j => (p j)⁻¹)

private noncomputable def coordinateSlicePolynomial (p : Fin N → ℝ) (i : Fin N) : ℝ[X] :=
  (∏ j : Fin N, ∏ k ∈ Finset.Ioi j,
    ((if k = i then X else C (p k)) - (if j = i then X else C (p j)))) ^ 2

private theorem coordinateSlicePolynomial_eval (p : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    (coordinateSlicePolynomial p i).eval t =
      CauchyMoments.eigenvalueVandermonde (Function.update p i t) ^ 2 := by
  simp only [coordinateSlicePolynomial, CauchyMoments.eigenvalueVandermonde,
    eval_pow, eval_prod, eval_sub]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro k _
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [hj, hk]

private theorem tendsto_polynomial_rpow_exp_neg (P : ℝ[X]) (η : ℝ) :
    Tendsto (fun t : ℝ => P.eval t * t ^ η * Real.exp (-t)) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ k ∈ P.support, (0 : ℝ) from by simp]
  have h (k : ℕ) : Tendsto (fun t : ℝ => P.coeff k * (t ^ k * t ^ η * Real.exp (-t)))
      atTop (𝓝 0) := by
    have hr := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) + η) 1 zero_lt_one
    have he : (fun t : ℝ => t ^ k * t ^ η * Real.exp (-t)) =ᶠ[atTop]
        (fun t : ℝ => t ^ ((k : ℝ) + η) * Real.exp (-1 * t)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.rpow_add ht, Real.rpow_natCast]
      simp only [neg_mul, one_mul]
    simpa using (hr.congr' he.symm).const_mul (P.coeff k)
  have hs := tendsto_finsetSum P.support (fun k _ => h k)
  apply hs.congr
  intro t
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The polynomial and gamma factor make the reciprocal Wishart weight
vanish at an infinite endpoint, for every real parameter. -/
theorem tendsto_dufresneWishartWeight_update_atTop (η : ℝ) (p : Fin N → ℝ) (i : Fin N) :
    Tendsto (fun t => dufresneWishartWeight η (Function.update p i t)) atTop (𝓝 0) := by
  let c := ∏ j ∈ Finset.univ.erase i, (p j) ^ η * Real.exp (-(p j))
  have he (t : ℝ) : dufresneWishartWeight η (Function.update p i t) =
      c * ((coordinateSlicePolynomial p i).eval t * t ^ η * Real.exp (-t)) := by
    rw [dufresneWishartWeight, ← coordinateSlicePolynomial_eval]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hprod : (∏ j ∈ Finset.univ.erase i,
        (Function.update p i t j) ^ η * Real.exp (-(Function.update p i t j))) = c := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod]
    ring
  simp_rw [he]
  simpa using (tendsto_polynomial_rpow_exp_neg (coordinateSlicePolynomial p i) η).const_mul c

private theorem hasCompactSupport_vectorPartial {u : (Fin N → ℝ) → ℝ}
    (hK : HasCompactSupport u) (i : Fin N) : HasCompactSupport (vectorPartial u i) :=
  hK.fderiv_apply ℝ (Pi.single i 1)

/-- Compactness of the physical test kills the reciprocal flux near zero. -/
theorem eventually_dufresneWishartFlux_update_zero {u : (Fin N → ℝ) → ℝ}
    (hK : HasCompactSupport u) (η : ℝ) (p : Fin N → ℝ) (i : Fin N) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dufresneWishartFlux η u i (Function.update p i t) = 0 := by
  obtain ⟨R,hR⟩ := (hK.isCompact.image (continuous_apply i)).bddAbove
  have hR' : ∀ x ∈ tsupport u, x i ≤ R := fun x hx => hR (mem_image_of_mem _ hx)
  have ht : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [ht.eventually (eventually_gt_atTop R)] with t ht
  have hnot : (fun j => (Function.update p i t j)⁻¹) ∉ tsupport u := by
    intro hx
    have hb := hR' _ hx
    simp only [Function.update_self] at hb
    exact (not_lt_of_ge hb) ht
  simp [dufresneWishartFlux, vectorPartial, fderiv_of_notMem_tsupport ℝ hnot]

/-- The upper endpoint of each reciprocal flux slice vanishes. -/
theorem tendsto_dufresneWishartFlux_update_atTop {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (hK : HasCompactSupport u)
    (η : ℝ) (p : Fin N → ℝ) (i : Fin N) :
    Tendsto (fun t => dufresneWishartFlux η u i (Function.update p i t)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (hasCompactSupport_vectorPartial hK i).exists_bound_of_continuous
    (vectorPartial_continuous u hu i)
  have hlim := ((tendsto_dufresneWishartWeight_update_atTop η p i).norm.const_mul (1/2 : ℝ)).mul_const C
  apply squeeze_zero_norm (fun t => ?_) (by simpa using hlim)
  calc
    _ = (1 / 2 : ℝ) * ‖dufresneWishartWeight η (Function.update p i t)‖ *
        ‖vectorPartial u i (fun j => (Function.update p i t j)⁻¹)‖ := by
      simp [dufresneWishartFlux, norm_mul]
    _ ≤ (1 / 2 : ℝ) * ‖dufresneWishartWeight η (Function.update p i t)‖ * C :=
      mul_le_mul_of_nonneg_left (hC _) (by positivity)
    _ = _ := by simp [Real.norm_eq_abs]

/-- The reciprocal flux is differentiable throughout the positive orthant. -/
theorem differentiableAt_dufresneWishartFlux {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (η : ℝ) (i : Fin N) {p : Fin N → ℝ}
    (hp : ∀ j, 0 < p j) : DifferentiableAt ℝ (dufresneWishartFlux η u i) p := by
  have huD : Differentiable ℝ (vectorPartial u i) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by simp)
  have hrec : DifferentiableAt ℝ (fun x : Fin N → ℝ => fun j => (x j)⁻¹) p :=
    differentiableAt_pi.mpr fun j => (differentiableAt_apply j p).inv (hp j).ne'
  have hw : DifferentiableAt ℝ (dufresneWishartWeight η) p := by
    unfold dufresneWishartWeight CauchyMoments.eigenvalueVandermonde
    apply DifferentiableAt.mul
    · have hprod (s : Finset (Fin N)) : DifferentiableAt ℝ
          (fun x : Fin N → ℝ => ∏ j ∈ s, (x j) ^ η * Real.exp (-(x j))) p := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          simp only [Finset.prod_insert hj]
          exact (((differentiableAt_apply j p).rpow_const (Or.inl (hp j).ne')).mul
            ((differentiableAt_apply j p).neg.exp)).mul ih
      exact hprod Finset.univ
    · fun_prop
  have huc : DifferentiableAt ℝ (fun q : Fin N → ℝ => vectorPartial u i (fun j => (q j)⁻¹)) p := by
    simpa only [Function.comp_def] using (huD (fun j => (p j)⁻¹)).comp p hrec
  exact (hw.const_mul (-(1/2 : ℝ))).mul huc

/-- The integral of one derivative slice is zero after its two endpoint
limits have been proved. Slice integrability follows from Fubini in the
full-orthant application. -/
theorem integral_dufresneWishartFlux_slice_eq_zero {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (hK : HasCompactSupport u)
    (η : ℝ) (p : Fin N → ℝ) (i : Fin N) (hp : ∀ j, j ≠ i → 0 < p j)
    (hInt : IntegrableOn
      (fun t => deriv (fun r => dufresneWishartFlux η u i (Function.update p i r)) t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ),
      deriv (fun r => dufresneWishartFlux η u i (Function.update p i r)) t) = 0 := by
  let f := fun r => dufresneWishartFlux η u i (Function.update p i r)
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt f (deriv f t) t := by
    apply DifferentiableAt.hasDerivAt
    apply (differentiableAt_dufresneWishartFlux hu η i ?_).comp t
      ((hasDerivAt_update p i t).differentiableAt)
    intro j
    by_cases hj : j = i
    · simpa [hj] using ht
    · simpa [Function.update_of_ne hj] using hp j hj
  have heq : f =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 :=
    eventually_dufresneWishartFlux_update_zero hK η p i
  have hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds.congr' heq.symm
  have htop : Tendsto f atTop (𝓝 0) := tendsto_dufresneWishartFlux_update_atTop hu hK η p i
  have h := integral_Ioi_deriv_mul_eq_sub (u := f) (u' := deriv f)
    (v := fun _ : ℝ => (1 : ℝ)) (v' := fun _ => (0 : ℝ)) hd
    (fun t _ => hasDerivAt_const t (1 : ℝ))
    (by simpa only [Pi.mul_def, Pi.add_def, mul_one, mul_zero, add_zero] using hInt)
    (by simpa only [Pi.mul_def, mul_one] using hzero)
    (by simpa only [Pi.mul_def, mul_one] using htop)
  simpa only [mul_one, mul_zero, add_zero, sub_self] using h

/-- Fubini for a coordinate derivative on the positive orthant. The
one-dimensional hypothesis is needed only for integrable slices. -/
theorem integral_positiveOrthant_eq_zero_of_slice {n : ℕ}
    (i : Fin (n + 1)) (G : (Fin (n + 1) → ℝ) → ℝ)
    (hG : Integrable G (Measure.pi fun _ : Fin (n+1) => volume.restrict (Ioi (0 : ℝ))))
    (hSlice : ∀ p : Fin (n+1) → ℝ, (∀ j, j ≠ i → 0 < p j) →
      IntegrableOn (fun t => G (Function.update p i t)) (Ioi 0) →
        (∫ t in Ioi (0 : ℝ), G (Function.update p i t)) = 0) :
    (∫ p, G p ∂Measure.pi fun _ : Fin (n+1) => volume.restrict (Ioi (0 : ℝ))) = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (n+1) => μ) (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) i
  have hInt : Integrable (fun z : ℝ × (Fin n → ℝ) => G (e.symm z)) (μ.prod ν) :=
    he.symm.integrable_comp_of_integrable hG
  rw [← he.symm.integral_comp' G, integral_prod_symm _ hInt]
  have hpos : ∀ᵐ y : Fin n → ℝ ∂ν, ∀ j, 0 < y j := by
    apply ae_all_iff.mpr
    intro j
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := j)
      (ae_restrict_mem measurableSet_Ioi)
  have hInner : ∀ᵐ y ∂ν, (∫ t, G (e.symm (t,y)) ∂μ) = 0 := by
    filter_upwards [hInt.prod_left_ae, hpos] with y hy hpy
    let p := e.symm (0,y)
    have hUpdate (t : ℝ) : Function.update p i t = e.symm (t,y) := by
      apply e.injective
      simp [p, e, MeasurableEquiv.piFinSuccAbove_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hp (j : Fin (n+1)) (hji : j ≠ i) : 0 < p j := by
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
      simpa [p, e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hpy k
    have h := hSlice p hp (by simpa only [hUpdate, μ, IntegrableOn] using hy)
    simpa only [hUpdate] using h
  rw [integral_congr_ae hInner, integral_zero]

/-- The reciprocal Wishart flux has zero integral on the positive orthant,
provided its actual coordinate derivative is integrable there. -/
theorem integral_vectorPartial_dufresneWishartFlux_eq_zero
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hK : HasCompactSupport u)
    (η : ℝ) (i : Fin N)
    (hInt : IntegrableOn (vectorPartial (dufresneWishartFlux η u i) i)
      {p : Fin N → ℝ | ∀ j, 0 < p j}) :
    (∫ p in {p : Fin N → ℝ | ∀ j, 0 < p j},
      vectorPartial (dufresneWishartFlux η u i) i p) = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let G := vectorPartial (dufresneWishartFlux η u i) i
    have hMeasure : volume.restrict {p : Fin (n+1) → ℝ | ∀ j, 0 < p j} =
        Measure.pi (fun _ : Fin (n+1) => volume.restrict (Ioi (0 : ℝ))) := by
      rw [← Measure.restrict_pi_pi, ← volume_pi]
      congr 1
      ext p
      simp
    change (∫ p, G p ∂volume.restrict {p : Fin (n+1) → ℝ | ∀ j, 0 < p j}) = 0
    rw [hMeasure]
    apply integral_positiveOrthant_eq_zero_of_slice i G
    · simpa only [IntegrableOn, hMeasure] using hInt
    · intro p hp hSliceInt
      let f := fun r => dufresneWishartFlux η u i (Function.update p i r)
      have hEq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : G (Function.update p i t) = deriv f t := by
        have hpos (j : Fin (n+1)) : 0 < Function.update p i t j := by
          by_cases hji : j = i
          · simpa [hji] using ht
          · simpa [Function.update_of_ne hji] using hp j hji
        have he := endpoint_vectorPartial_line (n+1) (dufresneWishartFlux η u i)
          (Function.update p i t) i (differentiableAt_dufresneWishartFlux hu η i hpos)
        simpa only [Function.update_self, Function.update_idem] using he
      have hAE : (fun t => G (Function.update p i t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] deriv f :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hEq t ht
      rw [integral_congr_ae hAE]
      exact integral_dufresneWishartFlux_slice_eq_zero hu hK η p i hp (hSliceInt.congr hAE)

/-- The full divergence has zero integral, with each coordinate flux
integrable at the actual inverse-eigenvalue density. -/
theorem integral_sum_vectorPartial_dufresneWishartFlux_eq_zero
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hK : HasCompactSupport u) (η : ℝ)
    (hInt : ∀ i, IntegrableOn (vectorPartial (dufresneWishartFlux η u i) i)
      {p : Fin N → ℝ | ∀ j, 0 < p j}) :
    (∫ p in {p : Fin N → ℝ | ∀ j, 0 < p j},
      ∑ i, vectorPartial (dufresneWishartFlux η u i) i p) = 0 := by
  rw [integral_finsetSum _ fun i _ => hInt i]
  simp only [integral_vectorPartial_dufresneWishartFlux_eq_zero hu hK η _ (hInt _), Finset.sum_const_zero]

end ISDE.Finite
