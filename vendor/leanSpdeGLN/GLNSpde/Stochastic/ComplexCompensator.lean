module

public import GLNSpde.Finite.ParticleIto
public import MatrixBougerol.ComplexItoProduct
public import MatrixBougerol.ContinuousBilinearIto

/-! The bilinear complex bracket from the real product Itô rule.
The noise in the compensated product is the sum of the two product-rule terms. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBilinearIto MatrixBougerol.ComplexItoProduct
open MatrixBougerol.ContinuousBilinearIto

namespace GLNSpde

open Draft

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time mΩ} {B : Fin n → Ω → Path ℝ}

/-- False selects the real part and true selects the imaginary part. -/
noncomputable def complexProjection (q : Bool) : ℂ →L[ℝ] ℝ :=
  if q then Complex.imCLM else Complex.reCLM

theorem complexCoordinate_eq_projection (X : Process Ω ℂ) (q : Bool) (t : Time) (ω : Ω) :
    complexCoordinate X q t ω = complexProjection q (X t ω) := by
  cases q <;> rfl

theorem complexCoordinate_adapted {X : Process Ω ℂ} (hX : StronglyAdapted F X) (q : Bool) :
    StronglyAdapted F (complexCoordinate X q) := by
  intro t
  have h := (complexProjection q).continuous.comp_stronglyMeasurable (hX t)
  change StronglyMeasurable[F t] (fun ω => complexCoordinate X q t ω)
  simpa only [complexCoordinate_eq_projection] using h

theorem complexCoordinate_continuous {X : Process Ω ℂ}
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (q : Bool) :
    ∀ᵐ ω ∂P, Continuous (fun t => complexCoordinate X q t ω) := by
  filter_upwards [hX] with ω hω
  simp_rw [complexCoordinate_eq_projection]
  exact (complexProjection q).continuous.comp hω

private theorem complex_bracket_drift (M N : Process Ω ℂ)
    (K H : Fin n → Process Ω ℂ) (q : Bool) :
    bilinearDrift (complexMulCoeff q) (complexCoordinate M) 0 (complexCoordinate N) 0
      (fun r j => complexCoordinate (K j) r) (fun r j => complexCoordinate (H j) r) =
      fun t ω => complexProjection q (∑ j, K j t ω * H j t ω) := by
  rw [bilinearDrift_complex_coordinates]
  have hzero (t : Time) (ω : Ω) : asComplex (0 : Bool → Process Ω ℝ) t ω = 0 := by rfl
  funext t ω
  simp only [complexCoordinate_eq_projection, asComplex_complexCoordinate, hzero, mul_zero,
    zero_mul, add_zero, zero_add]

/-- The fixed-time compensated product is a sum of actual local Itô
integrals with amplitudes given by the two product-rule terms. -/
theorem complex_compensatedProduct_ito [IsProbabilityMeasure P]
    (hB : isBrownianFamily P F B)
    (M N : Process Ω ℂ) (hMa : StronglyAdapted F M) (hNa : StronglyAdapted F N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hM0 : ∀ ω, M 0 ω = 0) (hN0 : ∀ ω, N 0 ω = 0)
    (K H : Fin n → Process Ω ℂ) (hKa : ∀ j, StronglyAdapted F (K j))
    (hHa : ∀ j, StronglyAdapted F (H j)) (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hHc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => H j t ω))
    (hM : ∀ q T, complexCoordinate M q T =ᵐ[P] fun ω => ∑ j,
      driverIto hB j (complexCoordinate (K j) q) (complexCoordinate_adapted (hKa j) q)
        (complexCoordinate_continuous (hKc j) q) T ω)
    (hN : ∀ q T, complexCoordinate N q T =ᵐ[P] fun ω => ∑ j,
      driverIto hB j (complexCoordinate (H j) q) (complexCoordinate_adapted (hHa j) q)
        (complexCoordinate_continuous (hHc j) q) T ω)
    (q : Bool) :
    let J₁ (j : Fin n) : Process Ω ℝ := complexCoordinate (fun t ω => M t ω * H j t ω) q
    let J₂ (j : Fin n) : Process Ω ℝ := complexCoordinate (fun t ω => K j t ω * N t ω) q
    let hJ₁a (j : Fin n) := complexCoordinate_adapted (fun t => (hMa t).mul (hHa j t)) q
    let hJ₂a (j : Fin n) := complexCoordinate_adapted (fun t => (hKa j t).mul (hNa t)) q
    let hJ₁c (j : Fin n) := complexCoordinate_continuous
      ((hMc.and (hHc j)).mono fun _ h => h.1.mul h.2) q
    let hJ₂c (j : Fin n) := complexCoordinate_continuous
      (((hKc j).and hNc).mono fun _ h => h.1.mul h.2) q
    ∀ᵐ ω ∂P, ∀ T, complexProjection q (M T ω * N T ω -
      timeIntegral (fun t => ∑ j, K j t ω * H j t ω) T) =
      (∑ j, driverIto hB j (J₁ j) (hJ₁a j) (hJ₁c j) T ω) +
        ∑ j, driverIto hB j (J₂ j) (hJ₂a j) (hJ₂c j) T ω := by
  dsimp only
  let X := complexCoordinate M
  let Y := complexCoordinate N
  let K' := fun r (j : Fin n) => complexCoordinate (K j) r
  let H' := fun r (j : Fin n) => complexCoordinate (H j) r
  let c := complexMulCoeff q
  have hXa := complexCoordinate_adapted hMa
  have hYa := complexCoordinate_adapted hNa
  have hXc := complexCoordinate_continuous hMc
  have hYc := complexCoordinate_continuous hNc
  have hK'a := fun r j => complexCoordinate_adapted (hKa j) r
  have hH'a := fun r j => complexCoordinate_adapted (hHa j) r
  have hK'c := fun r j => complexCoordinate_continuous (hKc j) r
  have hH'c := fun r j => complexCoordinate_continuous (hHc j) r
  have hX0 (r : Bool) (ω : Ω) : X r 0 ω = 0 := by
    simp only [X, complexCoordinate_eq_projection, hM0, map_zero]
  have hY0 (r : Bool) (ω : Ω) : Y r 0 ω = 0 := by
    simp only [Y, complexCoordinate_eq_projection, hN0, map_zero]
  have h := continuous_finite_bilinear_ito (fun j t ω => B j ω t) hB.2.2.1 F
    (isBrownianFamily_stronglyAdapted hB) (isBrownianFamily_increment_indep hB)
    (fun _ _ h s t _ => isBrownianFamily_cross_increment_indep hB h s t)
    (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
    c X 0 Y 0 hXa hYa hXc hYc
    (fun _ => Eventually.of_forall fun _ _ _ => by simp)
    (fun _ => Eventually.of_forall fun _ _ _ => by simp)
    K' H' hK'a hH'a hK'c hH'c
    (fun r T => by
      simpa only [hX0, X, K', Pi.zero_apply, integral_zero, sub_zero, driverIto] using hM r T)
    (fun r T => by
      simpa only [hY0, Y, H', Pi.zero_apply, integral_zero, sub_zero, driverIto] using hN r T)
  have hprod : bilinearProcess c X Y = complexCoordinate (fun t ω => M t ω * N t ω) q := by
    simpa only [c, X, Y, asComplex_complexCoordinate] using bilinearProcess_complex_coordinates X Y q
  have hleft (j : Fin n) :
      bilinearLeftDiffusion c X H' j = complexCoordinate (fun t ω => M t ω * H j t ω) q := by
    simpa only [c, X, H', asComplex_complexCoordinate] using
      bilinearLeftDiffusion_complex_coordinates X H' j q
  have hright (j : Fin n) :
      bilinearRightDiffusion c Y K' j = complexCoordinate (fun t ω => K j t ω * N t ω) q := by
    simpa only [c, Y, K', asComplex_complexCoordinate] using
      bilinearRightDiffusion_complex_coordinates Y K' j q
  have hdrift : bilinearDrift c X 0 Y 0 K' H' =
      fun t ω => complexProjection q (∑ j, K j t ω * H j t ω) :=
    complex_bracket_drift M N K H q
  filter_upwards [h, ae_all_iff.mpr hKc, ae_all_iff.mpr hHc] with ω hω hkc hhc
  intro T
  have hInt : IntervalIntegrable (fun r : ℝ => ∑ j, K j r.toNNReal ω * H j r.toNNReal ω)
      volume 0 (T : ℝ) :=
    ((continuous_finsetSum _ fun j _ => (hkc j).mul (hhc j)).comp
      continuous_real_toNNReal).intervalIntegrable 0 T
  have hh := hω T
  simp only [hprod, complexCoordinate_eq_projection, hM0, hN0, mul_zero, map_zero, sub_zero] at hh
  rw [hdrift, ← intervalIntegral.integral_of_le T.coe_nonneg,
    (complexProjection q).intervalIntegral_comp_comm hInt] at hh
  simp only [timeIntegral, map_sub, driverIto]
  simp_rw [hleft, hright] at hh
  linarith only [hh]

end GLNSpde
