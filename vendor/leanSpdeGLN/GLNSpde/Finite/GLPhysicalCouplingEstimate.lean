module

public import GLNSpde.Finite.ZeroTailMaximal
public import GLNSpde.Finite.GLSymmetricDynkin
public import GLNSpde.Finite.GLPhysicalDissipativity
import MatrixBougerol.FiniteDriverDifferenceEnergy
import MatrixBougerol.MultiplicativeAdjointDynamics

/-! Quantitative squared-distance control for finite GL solutions on one
Brownian basis. The construction of a common realization is separate. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousFiniteDriverItoProduct
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.MultiplicativeAdjointDynamics
open MatrixBougerol.DeterministicExponentialIto
namespace GLNSpde
open Draft

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ}
  {B : Fin n → Ω → Path ℝ}

def couplingEnergy (D : Fin n → Process Ω ℝ) : Process Ω ℝ :=
  fun t ω => ∑ i, (D i t ω)^2

def couplingEnergyDrift (D A : Fin n → Process Ω ℝ) : Process Ω ℝ :=
  fun t ω => ∑ i, (2 * D i t ω * A i t ω + (D i t ω)^2)

def couplingEnergyDiffusion (D : Fin n → Process Ω ℝ) (i : Fin n) : Process Ω ℝ :=
  fun t ω => 2 * (D i t ω)^2

/-- Exact diagonal same-driver squared-energy equation. Drift paths need
only interval integrability, so positive starting ties are allowed. -/
theorem couplingEnergy_residual (hB : isBrownianFamily P F B)
    (D A : Fin n → Process Ω ℝ) (hDa : ∀ i, StronglyAdapted F (D i))
    (hDc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => D i t ω))
    (hAi : ∀ i, ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => A i r.toNNReal ω) volume s t)
    (hDI : ∀ i T, (fun ω => D i T ω - D i 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), A i r.toNNReal ω) =ᵐ[P]
        driverIto hB i (D i) (hDa i) (hDc i) T) :
    let hKa : ∀ i, StronglyAdapted F (couplingEnergyDiffusion D i) :=
      fun i t => ((hDa i t).pow 2).const_mul 2
    let hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => couplingEnergyDiffusion D i t ω) :=
      fun i => (hDc i).mono fun _ h => continuous_const.mul (h.pow 2)
    ∀ᵐ ω ∂P, ∀ T, couplingEnergy D T ω - couplingEnergy D 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), couplingEnergyDrift D A r.toNNReal ω) =
        ∑ i, driverIto hB i (couplingEnergyDiffusion D i) (hKa i) (hKc i) T ω := by
  dsimp only
  let hQa i : StronglyAdapted F (fun t ω => (D i t ω)^2) := fun t => (hDa i t).pow 2
  let hQc i : ∀ᵐ ω ∂P, Continuous (fun t => (D i t ω)^2) :=
    (hDc i).mono fun _ h => h.pow 2
  have hp (i : Fin n) := continuous_finite_driver_product_ito
    (fun _ : Unit => fun t ω => B i ω t) (fun _ => hB.2.2.1 i) F
    (fun _ => isBrownianFamily_stronglyAdapted hB i)
    (fun _ => isBrownianFamily_increment_indep hB i)
    (fun k l h => (h (Subsingleton.elim k l)).elim)
    (fun k l h => (h (Subsingleton.elim k l)).elim)
    (D i) (D i) (A i) (A i) (hDa i) (hDa i) (hDc i) (hDc i) (hAi i) (hAi i)
    (fun _ => D i) (fun _ => D i) (fun _ => hDa i) (fun _ => hDa i)
    (fun _ => hDc i) (fun _ => hDc i)
    (fun T => by simpa only [Fintype.sum_unique, driverIto] using hDI i T)
    (fun T => by simpa only [Fintype.sum_unique, driverIto] using hDI i T)
  have hm (i : Fin n) := continuousLocalIto_const_mul (hB.2.2.1 i) F
    (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
    2 (fun t ω => (D i t ω)^2) (hQa i) (hQc i)
  have hW (i : Fin n) : weightedLocalIto (hB.2.2.1 i) F
      (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
      (D i) (D i) (hDa i) (hDa i) (hDc i) (hDc i) =
        driverIto hB i (fun t ω => (D i t ω)^2) (hQa i) (hQc i) := by
    unfold weightedLocalIto driverIto
    apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
    funext t ω
    exact (pow_two _).symm
  filter_upwards [ae_all_iff.mpr hp, ae_all_iff.mpr hm, ae_all_iff.mpr hDc,
    ae_all_iff.mpr hAi] with ω hp hm hc hi
  intro T
  have hInt (i : Fin n) : IntegrableOn (fun r : ℝ =>
      2 * D i r.toNNReal ω * A i r.toNNReal ω + (D i r.toNNReal ω)^2)
      (Ioc 0 (T : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    exact ((hi i 0 T).continuousOn_mul
      (continuous_const.mul ((hc i).comp continuous_real_toNNReal)).continuousOn).add
        ((((hc i).comp continuous_real_toNNReal).pow 2).intervalIntegrable 0 T)
  have hcoord (i : Fin n) : (D i T ω)^2 - (D i 0 ω)^2 -
      (∫ r in Ioc (0 : ℝ) (T : ℝ),
        2 * D i r.toNNReal ω * A i r.toNNReal ω + (D i r.toNNReal ω)^2) =
        driverIto hB i (couplingEnergyDiffusion D i)
          (fun t => ((hDa i t).pow 2).const_mul 2)
          ((hDc i).mono fun _ h => continuous_const.mul (h.pow 2)) T ω := by
    have ht := hp i T
    simp only [Fintype.sum_unique, hW] at ht
    have he (r : ℝ) : D i r.toNNReal ω * A i r.toNNReal ω +
        D i r.toNNReal ω * A i r.toNNReal ω + D i r.toNNReal ω * D i r.toNNReal ω =
        2 * D i r.toNNReal ω * A i r.toNNReal ω + (D i r.toNNReal ω)^2 := by ring
    simp_rw [he] at ht
    have hmi := hm i T
    change driverIto hB i (couplingEnergyDiffusion D i) _ _ T ω =
      2 * driverIto hB i (fun t ω => (D i t ω)^2) (hQa i) (hQc i) T ω at hmi
    rw [hmi]
    nlinarith only [ht]
  simp only [couplingEnergy, couplingEnergyDrift]
  rw [integral_finsetSum _ (fun i _ => hInt i), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => hcoord i

/-- Discounted squared Euclidean energy of actual continuous coordinates. -/
def discountedCouplingEnergy (c : ℝ) (D : Fin n → Ω → Path ℝ) (ω : Ω) : Path ℝ :=
  ⟨fun t => Real.exp (-c * (t : ℝ)) * ∑ i, (D i ω t)^2,
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (continuous_finsetSum _ fun i _ => (D i ω).continuous.pow 2)⟩

/-- Squared-energy maximal estimate for continuous diagonal multiplicative
noise, under an almost-everywhere one-sided energy-drift inequality. -/
theorem diagonalCouplingEnergy_maximal (hB : isBrownianFamily P F B)
    (D : Fin n → Ω → Path ℝ) (A : Fin n → Process Ω ℝ)
    (hDa : ∀ i, StronglyAdapted F (fun t ω => D i ω t))
    (hAi : ∀ i, ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => A i r.toNNReal ω) volume s t)
    (hDI : ∀ i T, (fun ω => D i ω T - D i ω 0 -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), A i r.toNNReal ω) =ᵐ[P]
        driverIto hB i (fun t ω => D i ω t) (hDa i)
          (ae_of_all _ fun ω => (D i ω).continuous) T)
    (c d : ℝ) (hd : 0 ≤ d) (hD0 : ∀ᵐ ω ∂P, ∑ i, (D i ω 0)^2 = d)
    (hbound : ∀ᵐ ω ∂P, ∀ T : Time,
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
        ∑ i, (2 * D i ω r.toNNReal * A i r.toNNReal ω + (D i ω r.toNNReal)^2) ≤
          c * ∑ i, (D i ω r.toNNReal)^2)
    (T : Time) {a : ℝ} (ha : 0 < a) :
    a * P.real {ω | a ≤ prefixNorm T (discountedCouplingEnergy c D ω)} ≤ d := by
  let U : Fin n → Process Ω ℝ := fun i t ω => D i ω t
  let S : Process Ω ℝ := couplingEnergy U
  let b : Process Ω ℝ := couplingEnergyDrift U A
  let K := couplingEnergyDiffusion U
  let hDc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => U i t ω) :=
    ae_of_all _ fun ω => (D i ω).continuous
  let hKa (i : Fin n) : StronglyAdapted F (K i) :=
    fun t => ((hDa i t).pow 2).const_mul 2
  let hKc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => K i t ω) :=
    (hDc i).mono fun _ h => continuous_const.mul (h.pow 2)
  have hSa : StronglyAdapted F S := fun t =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (hDa i t).pow 2
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω) :=
    ae_of_all _ fun ω => continuous_finsetSum _ fun i _ => (D i ω).continuous.pow 2
  have hb : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => b r.toNNReal ω) volume s t := by
    filter_upwards [ae_all_iff.mpr hAi] with ω hi s t
    have hii (i : Fin n) : IntervalIntegrable (fun r : ℝ =>
        2 * D i ω r.toNNReal * A i r.toNNReal ω + (D i ω r.toNNReal)^2) volume s t :=
      ((hi i s t).continuousOn_mul
        (continuous_const.mul ((D i ω).continuous.comp continuous_real_toNNReal)).continuousOn).add
          ((((D i ω).continuous.comp continuous_real_toNNReal).pow 2).intervalIntegrable s t)
    have hh := IntervalIntegrable.sum Finset.univ (fun i _ => hii i)
    convert hh using 1
    funext r
    exact (Finset.sum_apply (M := fun _ : ℝ => ℝ) r Finset.univ
      (fun i r => 2 * D i ω r.toNNReal * A i r.toNNReal ω + (D i ω r.toNNReal)^2)).symm
  have he := couplingEnergy_residual hB U A hDa hDc hAi hDI
  have hSI (T : Time) : (fun ω => S T ω - S 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), b r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ i, driverIto hB i (K i) (hKa i) (hKc i) T ω :=
    he.mono fun _ h => h T
  have hdisc := discounted_scalar_residual c hB S b hSa hSc hb K hKa hKc hSI
  let H := fun i => expScale (-c) (K i)
  let hHa := fun i => expScale_adapted F (-c) (K i) (hKa i)
  let hHc := fun i => expScale_continuous (-c) (K i) (hKc i)
  let Z := discountedCouplingEnergy c D
  have hZ0 : ∀ᵐ ω ∂P, Z ω 0 = d := by
    filter_upwards [hD0] with ω h0
    simpa only [Z, discountedCouplingEnergy, ContinuousMap.coe_mk, NNReal.coe_zero,
      mul_zero, Real.exp_zero, one_mul] using h0
  have hI : ∀ᵐ ω ∂P, ∀ T : Time,
      (∫ r in Ioc (0 : ℝ) (T : ℝ), Real.exp (-c * r.toNNReal) *
        (b r.toNNReal ω - c * S r.toNNReal ω)) ≤ 0 := by
    filter_upwards [hbound] with ω hω T
    apply integral_nonpos_of_ae
    filter_upwards [hω T] with r hr
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr hr)
  have hdom : ∀ᵐ ω ∂P, ∀ t,
      Z ω t ≤ d + ∑ i, driverIto hB i (H i) (hHa i) (hHc i) t ω := by
    filter_upwards [hdisc, hD0, hI] with ω he h0 hi t
    have ht := he t
    change expScale (-c) S t ω - (∑ i, (D i ω 0)^2) = _ at ht
    rw [h0] at ht
    change Z ω t - d = _ at ht
    linarith only [ht, hi t]
  have hZa (t : Time) : Measurable[F t] (fun ω => Z ω t) :=
    (hSa t).measurable.const_mul _
  have hZnonneg (ω : Ω) (t : Time) : 0 ≤ Z ω t :=
    mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hHbound : ∀ᵐ ω ∂P, ∀ i t, ‖H i t ω‖ ≤ 2 * Z ω t := by
    apply ae_of_all
    intro ω i t
    change ‖Real.exp (-c * (t : ℝ)) * (2 * (D i ω t)^2)‖ ≤
      2 * (Real.exp (-c * (t : ℝ)) * ∑ j, (D j ω t)^2)
    rw [Real.norm_of_nonneg (by positivity)]
    have hi := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => sq_nonneg (D j ω t)) (Finset.mem_univ i))
      (show 0 ≤ 2 * Real.exp (-c * (t : ℝ)) by positivity)
    nlinarith only [hi]
  exact path_maximal_of_finiteIto_domination_mul hB Z hZa hZnonneg d hd hZ0
    2 (by norm_num) H hHa hHc hdom hHbound T ha

/-- The finite physical squared distance, discounted at the one-sided
energy rate. It is a literal compact-open continuous real path. -/
def glDiscountedSquaredDistance (θ : ℝ) (x y : Path (WPlus n)) : Path ℝ :=
  ⟨fun t => Real.exp (-(θ + (n : ℝ) + 1) * (t : ℝ)) *
      ∑ i, ((x t).val i - (y t).val i)^2,
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (continuous_finsetSum _ fun i _ =>
        ((((continuous_apply i).comp continuous_subtype_val).comp x.continuous).sub
          (((continuous_apply i).comp continuous_subtype_val).comp y.continuous)).pow 2)⟩

/-- Quantitative common-noise estimate for arbitrary actual finite GL weak
realizations, with the one-sided drift inequality explicit. No common-flow
construction or closeness of initial rows is assumed. -/
theorem finiteGL_sameBrownian_maximal_of_oneSided (θ : ℝ)
    (hB : isBrownianFamily P F B) (X Y : Ω → Path (WPlus n))
    (hXa : ∀ t, Measurable[F t] (fun ω => X ω t))
    (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t))
    (hXi : ∀ᵐ ω ∂P, ∀ i (t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (X ω r.toNNReal).val i) volume 0 t)
    (hYi : ∀ᵐ ω ∂P, ∀ i (t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).val i) volume 0 t)
    (hXSDE : ∀ i t, TendstoInMeasure P
      (fun k => itoSum (fun r ω => (X ω r).val i) (fun r ω => B i ω r) t k) atTop
      (fun ω => (X ω t).val i - (X ω 0).val i -
        timeIntegral (fun r => glFiniteDrift θ (X ω r).val i) t))
    (hYSDE : ∀ i t, TendstoInMeasure P
      (fun k => itoSum (fun r ω => (Y ω r).val i) (fun r ω => B i ω r) t k) atTop
      (fun ω => (Y ω t).val i - (Y ω 0).val i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).val i) t))
    (x y : WPlus n) (hX0 : ∀ᵐ ω ∂P, X ω 0 = x) (hY0 : ∀ᵐ ω ∂P, Y ω 0 = y)
    (hOne : ∀ᵐ ω ∂P, ∀ T : Time,
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
        (∑ i, ((X ω r.toNNReal).val i - (Y ω r.toNNReal).val i) *
          (glFiniteDrift θ (X ω r.toNNReal).val i - glFiniteDrift θ (Y ω r.toNNReal).val i)) ≤
        ((θ + (n : ℝ)) / 2) * ∑ i, ((X ω r.toNNReal).val i - (Y ω r.toNNReal).val i)^2)
    (T : Time) {a : ℝ} (ha : 0 < a) :
    a * P.real {ω | a ≤ prefixNorm T (glDiscountedSquaredDistance θ (X ω) (Y ω))} ≤
      ∑ i, (x.val i - y.val i)^2 := by
  let V : Fin n → Process Ω ℝ := fun i t ω => (X ω t).val i
  let W : Fin n → Process Ω ℝ := fun i t ω => (Y ω t).val i
  let D : Fin n → Ω → Path ℝ := fun i ω =>
    ⟨fun t => V i t ω - W i t ω,
      ((((continuous_apply i).comp continuous_subtype_val).comp (X ω).continuous).sub
        (((continuous_apply i).comp continuous_subtype_val).comp (Y ω).continuous))⟩
  let A : Fin n → Process Ω ℝ := fun i t ω =>
    glFiniteDrift θ (X ω t).val i - glFiniteDrift θ (Y ω t).val i
  have hVa (i : Fin n) : StronglyAdapted F (V i) := fun t =>
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp (hXa t))).stronglyMeasurable
  have hWa (i : Fin n) : StronglyAdapted F (W i) := fun t =>
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp (hYa t))).stronglyMeasurable
  have hVc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => V i t ω) :=
    ae_of_all _ fun ω => (((continuous_apply i).comp continuous_subtype_val).comp (X ω).continuous)
  have hWc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => W i t ω) :=
    ae_of_all _ fun ω => (((continuous_apply i).comp continuous_subtype_val).comp (Y ω).continuous)
  have hDa (i : Fin n) : StronglyAdapted F (fun t ω => D i ω t) :=
    fun t => (hVa i t).sub (hWa i t)
  have hAi (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => A i r.toNNReal ω) volume s t := by
    filter_upwards [hXi, hYi] with ω hx hy s t
    exact ((hx i s).symm.trans (hx i t)).sub ((hy i s).symm.trans (hy i t))
  have hDI (i : Fin n) (T : Time) : (fun ω => D i ω T - D i ω 0 -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), A i r.toNNReal ω) =ᵐ[P]
        driverIto hB i (fun t ω => D i ω t) (hDa i)
          (ae_of_all _ fun ω => (D i ω).continuous) T := by
    have hx := dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F
      (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
      (V i) (hVa i) (hVc i) T (hXSDE i T)
    have hy := dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F
      (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
      (W i) (hWa i) (hWc i) T (hYSDE i T)
    have hs := MatrixBougerol.FiniteDriverDifferenceEnergy.continuousLocalIto_sub
      (hB.2.2.1 i) F (isBrownianFamily_stronglyAdapted hB i)
      (isBrownianFamily_increment_indep hB i) (V i) (W i) (hVa i) (hWa i) (hVc i) (hWc i)
    filter_upwards [hx, hy, hs, hXi, hYi] with ω hx hy hs hxi hyi
    have hix := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hxi i T)
    have hiy := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hyi i T)
    change _ = continuousLocalIto (hB.2.2.1 i) F _ _ (fun t ω => V i t ω - W i t ω) _ _ T ω
    rw [hs T]
    simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg] at hx hy
    change ((X ω T).val i - (Y ω T).val i) - ((X ω 0).val i - (Y ω 0).val i) -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X ω r.toNNReal).val i -
        glFiniteDrift θ (Y ω r.toNNReal).val i) = _
    rw [integral_sub hix hiy]
    linarith only [hx, hy]
  have hD0 : ∀ᵐ ω ∂P, ∑ i, (D i ω 0)^2 = ∑ i, (x.val i - y.val i)^2 := by
    filter_upwards [hX0, hY0] with ω hx hy
    change (∑ i, ((X ω 0).val i - (Y ω 0).val i)^2) = _
    rw [hx, hy]
  have hbound : ∀ᵐ ω ∂P, ∀ T : Time,
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
        (∑ i, (2 * D i ω r.toNNReal * A i r.toNNReal ω + (D i ω r.toNNReal)^2)) ≤
          (θ + (n : ℝ) + 1) * ∑ i, (D i ω r.toNNReal)^2 := by
    filter_upwards [hOne] with ω hω T
    filter_upwards [hω T] with r hr
    have he : (∑ i, (2 * D i ω r.toNNReal * A i r.toNNReal ω + (D i ω r.toNNReal)^2)) =
        2 * (∑ i, D i ω r.toNNReal * A i r.toNNReal ω) + ∑ i, (D i ω r.toNNReal)^2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    change (∑ i, D i ω r.toNNReal * A i r.toNNReal ω) ≤
      ((θ + (n : ℝ)) / 2) * ∑ i, (D i ω r.toNNReal)^2 at hr
    nlinarith only [hr]
  exact diagonalCouplingEnergy_maximal hB D A hDa hAi hDI (θ + (n : ℝ) + 1)
    (∑ i, (x.val i - y.val i)^2) (Finset.sum_nonneg fun i _ => sq_nonneg _) hD0 hbound T ha

/-- The exact squared-distance maximal bound for any two finite GL weak
realizations driven by the same Brownian family. It holds at every closed
nonnegative initial row and every real drift parameter. -/
theorem finiteGL_sameBrownian_maximal (θ : ℝ)
    (hB : isBrownianFamily P F B) (X Y : Ω → Path (WPlus n))
    (hXa : ∀ t, Measurable[F t] (fun ω => X ω t))
    (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t))
    (hXi : ∀ᵐ ω ∂P, ∀ i (t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (X ω r.toNNReal).val i) volume 0 t)
    (hYi : ∀ᵐ ω ∂P, ∀ i (t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).val i) volume 0 t)
    (hXSDE : ∀ i t, TendstoInMeasure P
      (fun k => itoSum (fun r ω => (X ω r).val i) (fun r ω => B i ω r) t k) atTop
      (fun ω => (X ω t).val i - (X ω 0).val i -
        timeIntegral (fun r => glFiniteDrift θ (X ω r).val i) t))
    (hYSDE : ∀ i t, TendstoInMeasure P
      (fun k => itoSum (fun r ω => (Y ω r).val i) (fun r ω => B i ω r) t k) atTop
      (fun ω => (Y ω t).val i - (Y ω 0).val i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).val i) t))
    (x y : WPlus n) (hX0 : ∀ᵐ ω ∂P, X ω 0 = x) (hY0 : ∀ᵐ ω ∂P, Y ω 0 = y)
    (T : Time) {a : ℝ} (ha : 0 < a) :
    a * P.real {ω | a ≤ prefixNorm T (glDiscountedSquaredDistance θ (X ω) (Y ω))} ≤
      ∑ i, (x.val i - y.val i)^2 := by
  let V : Process Ω (Fin n → ℝ) := fun t ω => (X ω t).val
  let W : Process Ω (Fin n → ℝ) := fun t ω => (Y ω t).val
  have hVa : StronglyAdapted F V := fun t =>
    (measurable_subtype_coe.comp (hXa t)).stronglyMeasurable
  have hWa : StronglyAdapted F W := fun t =>
    (measurable_subtype_coe.comp (hYa t)).stronglyMeasurable
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) :=
    ae_of_all _ fun ω => continuous_subtype_val.comp (X ω).continuous
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) :=
    ae_of_all _ fun ω => continuous_subtype_val.comp (Y ω).continuous
  have hVi (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => glFiniteDrift θ (V r.toNNReal ω) i) volume s t := by
    filter_upwards [hXi] with ω hi s t
    exact (hi i s).symm.trans (hi i t)
  have hWi (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => glFiniteDrift θ (W r.toNNReal ω) i) volume s t := by
    filter_upwards [hYi] with ω hi s t
    exact (hi i s).symm.trans (hi i t)
  have hVties (T : Time) := finiteGL_nonzero_ties_time_null hB θ V hVa hVc hVi
    (glFinite_diagonalParticle_residual θ X hB hXa hXSDE) T
  have hWties (T : Time) := finiteGL_nonzero_ties_time_null hB θ W hWa hWc hWi
    (glFinite_diagonalParticle_residual θ Y hB hYa hYSDE) T
  apply finiteGL_sameBrownian_maximal_of_oneSided θ hB X Y hXa hYa hXi hYi
    hXSDE hYSDE x y hX0 hY0 ?_ T ha
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => hVties (k : Time)),
    ae_all_iff.mpr (fun k : ℕ => hWties (k : Time))] with ω hx hy T
  obtain ⟨k, hk⟩ := exists_nat_ge T
  have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Ioc (0 : ℝ) ((k : Time) : ℝ) :=
    Ioc_subset_Ioc_right (by exact_mod_cast hk)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hx k),
    ae_restrict_of_ae_restrict_of_subset hsub (hy k)] with r hrx hry
  exact glFiniteDrift_oneSided θ (X ω r.toNNReal).val (Y ω r.toNNReal).val
    (X ω r.toNNReal).property.1 (Y ω r.toNNReal).property.1 hrx hry

end GLNSpde
