module

public import GLNSpde.Finite.GLPhysicalCouplingEstimate
public import GLNSpde.Finite.RiderValkoItoOccupation
import MatrixBougerol.FiniteDriverDifferenceEnergy

/-! Same-driver uniqueness for the exact raw finite Rider–Valkó equation.
The common immigration disappears in the squared-distance comparison. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators

namespace GLNSpde
open Draft

private theorem rvFiniteDrift_sub_eq_gl {n : ℕ} (ν : ℝ) (x y : Fin n → ℝ) (i : Fin n) :
    rvFiniteDrift ν x i - rvFiniteDrift ν y i =
      glFiniteDrift (-ν) x i - glFiniteDrift (-ν) y i := by
  unfold rvFiniteDrift glFiniteDrift
  ring

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ}
  {B : Fin n → Ω → Path ℝ}

set_option maxHeartbeats 650000 in
/-- Arbitrary receiving weak realizations with the same Brownian family
and same initial row are indistinguishable, including from tied rows. -/
theorem riderValko_sameBrownian_ae_eq (ν : ℝ) (hB : isBrownianFamily P F B)
    (X Y : Ω → Path (WPlus n))
    (hXa : ∀ t, Measurable[F t] (fun ω => X ω t))
    (hYa : ∀ t, Measurable[F t] (fun ω => Y ω t))
    (hXi : ∀ᵐ ω ∂P, ∀ i (T : Time),
      IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (X ω r.toNNReal).val i) volume 0 T)
    (hYi : ∀ᵐ ω ∂P, ∀ i (T : Time),
      IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (Y ω r.toNNReal).val i) volume 0 T)
    (hXSDE : ∀ i T, TendstoInMeasure P
      (fun k => itoSum (fun t ω => (X ω t).val i) (fun t ω => B i ω t) T k) atTop
      (fun ω => (X ω T).val i - (X ω 0).val i -
        timeIntegral (fun t => rvFiniteDrift ν (X ω t).val i) T))
    (hYSDE : ∀ i T, TendstoInMeasure P
      (fun k => itoSum (fun t ω => (Y ω t).val i) (fun t ω => B i ω t) T k) atTop
      (fun ω => (Y ω T).val i - (Y ω 0).val i -
        timeIntegral (fun t => rvFiniteDrift ν (Y ω t).val i) T))
    (hStart : ∀ᵐ ω ∂P, X ω 0 = Y ω 0) : X =ᵐ[P] Y := by
  let V : Process Ω (Fin n → ℝ) := fun t ω => (X ω t).val
  let W : Process Ω (Fin n → ℝ) := fun t ω => (Y ω t).val
  have hVa : StronglyAdapted F V := fun t => (measurable_subtype_coe.comp (hXa t)).stronglyMeasurable
  have hWa : StronglyAdapted F W := fun t => (measurable_subtype_coe.comp (hYa t)).stronglyMeasurable
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) :=
    ae_of_all _ fun ω => continuous_subtype_val.comp (X ω).continuous
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) :=
    ae_of_all _ fun ω => continuous_subtype_val.comp (Y ω).continuous
  have hVi (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (V r.toNNReal ω) i) volume s t := by
    filter_upwards [hXi] with ω hi
    exact intervalIntegrable_timeExtension (g := fun t => rvFiniteDrift ν (V t ω) i) (hi i)
  have hWi (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (W r.toNNReal ω) i) volume s t := by
    filter_upwards [hYi] with ω hi
    exact intervalIntegrable_timeExtension (g := fun t => rvFiniteDrift ν (W t ω) i) (hi i)
  have hVtie (T : Time) := finiteRV_nonzero_ties_time_null hB ν V hVa hVc hVi
    (rvItoSDE_canonical_residual ν V hB hVa hVc hXSDE) T
  have hWtie (T : Time) := finiteRV_nonzero_ties_time_null hB ν W hWa hWc hWi
    (rvItoSDE_canonical_residual ν W hB hWa hWc hYSDE) T
  let D : Fin n → Ω → Path ℝ := fun i ω =>
    ⟨fun t => V t ω i - W t ω i,
      (((continuous_apply i).comp continuous_subtype_val).comp (X ω).continuous).sub
        (((continuous_apply i).comp continuous_subtype_val).comp (Y ω).continuous)⟩
  let A : Fin n → Process Ω ℝ := fun i t ω =>
    rvFiniteDrift ν (V t ω) i - rvFiniteDrift ν (W t ω) i
  let hVcoord (i : Fin n) : StronglyAdapted F (fun t ω => V t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hVa t)
  let hWcoord (i : Fin n) : StronglyAdapted F (fun t ω => W t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hWa t)
  let hVcont (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => V t ω i) :=
    hVc.mono fun _ h => (continuous_apply i).comp h
  let hWcont (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => W t ω i) :=
    hWc.mono fun _ h => (continuous_apply i).comp h
  have hDa (i : Fin n) : StronglyAdapted F (fun t ω => D i ω t) := fun t =>
    (hVcoord i t).sub (hWcoord i t)
  have hAi (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => A i r.toNNReal ω) volume s t := by
    filter_upwards [hVi i, hWi i] with ω hv hw s t
    exact (hv s t).sub (hw s t)
  have hDI (i : Fin n) (T : Time) : (fun ω => D i ω T - D i ω 0 -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), A i r.toNNReal ω) =ᵐ[P]
      driverIto hB i (fun t ω => D i ω t) (hDa i)
        (ae_of_all _ fun ω => (D i ω).continuous) T := by
    let ha := isBrownianFamily_stronglyAdapted hB i
    let hi := isBrownianFamily_increment_indep hB i
    have hx := dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F ha hi
      (fun t ω => V t ω i) (hVcoord i) (hVcont i) T (hXSDE i T)
    have hy := dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F ha hi
      (fun t ω => W t ω i) (hWcoord i) (hWcont i) T (hYSDE i T)
    have hSub := MatrixBougerol.FiniteDriverDifferenceEnergy.continuousLocalIto_sub
      (hB.2.2.1 i) F ha hi (fun t ω => V t ω i) (fun t ω => W t ω i)
      (hVcoord i) (hWcoord i) (hVcont i) (hWcont i)
    filter_upwards [hx, hy, hSub, hXi, hYi] with ω hx hy hSub hxi hyi
    have hxInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hxi i T)
    have hyInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hyi i T)
    change _ = continuousLocalIto (hB.2.2.1 i) F ha hi (fun t ω => V t ω i - W t ω i) _ _ T ω
    rw [hSub T]
    simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg] at hx hy
    change ((X ω T).val i - (Y ω T).val i) - ((X ω 0).val i - (Y ω 0).val i) -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), rvFiniteDrift ν (X ω r.toNNReal).val i -
        rvFiniteDrift ν (Y ω r.toNNReal).val i) = _
    rw [integral_sub hxInt hyInt]
    linarith only [hx, hy]
  have hD0 : ∀ᵐ ω ∂P, ∑ i, (D i ω 0)^2 = 0 := by
    filter_upwards [hStart] with ω h
    simp only [D, V, W, ContinuousMap.coe_mk, h, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  let c := -ν + (n : ℝ) + 1
  have hBound : ∀ᵐ ω ∂P, ∀ T : Time, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∑ i, (2 * D i ω r.toNNReal * A i r.toNNReal ω + (D i ω r.toNNReal)^2) ≤
        c * ∑ i, (D i ω r.toNNReal)^2 := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ => hVtie (k : Time),
      ae_all_iff.mpr fun k : ℕ => hWtie (k : Time)] with ω hx hy T
    obtain ⟨k, hk⟩ := exists_nat_ge T
    have hs : Ioc (0 : ℝ) (T : ℝ) ⊆ Ioc 0 ((k : Time) : ℝ) :=
      Ioc_subset_Ioc_right (by exact_mod_cast hk)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (hx k),
      ae_restrict_of_ae_restrict_of_subset hs (hy k)] with r hxr hyr
    have hL : (∑ i, D i ω r.toNNReal * A i r.toNNReal ω) ≤
        ((-ν + (n : ℝ)) / 2) * ∑ i, (D i ω r.toNNReal)^2 := by
      simpa only [D, A, ContinuousMap.coe_mk, rvFiniteDrift_sub_eq_gl] using
        glFiniteDrift_oneSided (-ν) (V r.toNNReal ω) (W r.toNNReal ω)
          (X ω r.toNNReal).property.1 (Y ω r.toNNReal).property.1 hxr hyr
    rw [Finset.sum_add_distrib, show (∑ i, 2 * D i ω r.toNNReal * A i r.toNNReal ω) =
        2 * ∑ i, D i ω r.toNNReal * A i r.toNNReal ω by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring]
    dsimp only [c]
    nlinarith only [hL]
  let Z := discountedCouplingEnergy c D
  have hSmall (T k : ℕ) : ∀ᵐ ω ∂P, prefixNorm (T : Time) (Z ω) < 1 / ((k : ℝ) + 1) := by
    let a := 1 / ((k : ℝ) + 1)
    have ha : 0 < a := by dsimp [a]; positivity
    let H : Set Ω := {ω | a ≤ prefixNorm (T : Time) (Z ω)}
    have h := diagonalCouplingEnergy_maximal hB D A hDa hAi hDI c 0 le_rfl hD0 hBound (T : Time) ha
    change a * P.real H ≤ 0 at h
    have hReal : P.real H = 0 := le_antisymm (nonpos_of_mul_nonpos_right h ha) measureReal_nonneg
    have hNull : P H = 0 := by
      simpa only [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top P H, or_false] using hReal
    exact (measure_eq_zero_iff_ae_notMem.mp hNull).mono fun _ h => lt_of_not_ge h
  filter_upwards [ae_all_iff.mpr fun T => ae_all_iff.mpr (hSmall T)] with ω hω
  apply ContinuousMap.ext
  intro t
  obtain ⟨T, hT⟩ := exists_nat_ge t
  have hZ : Z ω t = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
    exact (not_lt_of_ge hk.le) (prefixNorm_lt_iff.mp (hω T k) t hT)
  change Real.exp (-c * (t : ℝ)) * (∑ i, (D i ω t)^2) = 0 at hZ
  have hSum := (mul_eq_zero.mp hZ).resolve_left (Real.exp_pos _).ne'
  have hzero (i : Fin n) : D i ω t = 0 := sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (D j ω t))).mp hSum i (Finset.mem_univ i))
  apply Subtype.ext
  funext i
  exact sub_eq_zero.mp (hzero i)

end GLNSpde
