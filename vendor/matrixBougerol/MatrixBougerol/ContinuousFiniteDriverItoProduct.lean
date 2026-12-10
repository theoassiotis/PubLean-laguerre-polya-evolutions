module

public import MatrixBougerol.LocalFiniteDriverItoProduct

/-!
# The continuous finite-driver local product rule

State and diffusion amplitude bounds are both removed. The actual canonical
local integrals provide continuous bounded-coefficient clipped families.
Their proxy states satisfy the same drift equations. The bounded-diffusion
product rule and proved pathwise prefix locality then glue on compact time
intervals. No stopping-time, energy, moment or quadratic-variation premise is
added to the original continuous SDE data.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

namespace MatrixBougerol.ContinuousFiniteDriverItoProduct

open LaguerreGeneral.Internal LocalFiniteDriverItoSums LocalFiniteDriverItoProduct
open ContinuousLocalItoLocality

/-- The shared-driver local product rule with no state, diffusion or moment
bounds. Its residual equations use the actual canonical continuous local
integrals, and one probability-one event works simultaneously for all times. -/
theorem continuous_finite_driver_product_ito
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X Y a b : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (K H : ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ j, StronglyAdapted ℱ (K j)) (hHa : ∀ j, StronglyAdapted ℱ (H j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hHc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => H j t ω))
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) S ω)
    (hYJ : ∀ S, (fun ω => Y S ω - Y 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (H j) (hHa j) (hHc j) S ω) :
    ∀ᵐ ω ∂P, ∀ T, X T ω * Y T ω - X 0 ω * Y 0 ω =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), X r.toNNReal ω * b r.toNNReal ω +
        Y r.toNNReal ω * a r.toNNReal ω + ∑ j, K j r.toNNReal ω * H j r.toNNReal ω) +
        (∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) X (H j) hXa (hHa j) hXc (hHc j) T ω) +
        ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) Y (K j) hYa (hKa j) hYc (hKc j) T ω := by
  classical
  let LK := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  let LH := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (H j) (hHa j) (hHc j)
  have hsK (j) := continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hsH (j) := continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (H j) (hHa j) (hHc j)
  choose IK hIK hKprefix using fun j => (hsK j).2.2
  choose IH hIH hHprefix using fun j => (hsH j).2.2
  let Kn := fun (n : ℕ) j t ω => realAmplitudeClip n (K j t ω)
  let Hn := fun (n : ℕ) j t ω => realAmplitudeClip n (H j t ω)
  have hKna (n j) : StronglyAdapted ℱ (Kn n j) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa j t)
  have hHna (n j) : StronglyAdapted ℱ (Hn n j) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hHa j t)
  have hKnc (n j) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n j t ω) :=
    (hKc j).mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hHnc (n j) : ∀ᵐ ω ∂P, Continuous (fun t => Hn n j t ω) :=
    (hHc j).mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hKnb (n j) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n j t ω‖ ≤ (n : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K j t ω)
  have hHnb (n j) : ∀ᵐ ω ∂P, ∀ t, ‖Hn n j t ω‖ ≤ (n : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound n (H j t ω)
  let Xn := fun n t ω => X t ω - (∑ j, LK j t ω) + ∑ j, IK j n t ω
  let Yn := fun n t ω => Y t ω - (∑ j, LH j t ω) + ∑ j, IH j n t ω
  have hXna (n) : StronglyAdapted ℱ (Xn n) := fun t =>
    ((hXa t).sub (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hsK j).1 t)).add
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hIK j n).1 t)
  have hYna (n) : StronglyAdapted ℱ (Yn n) := fun t =>
    ((hYa t).sub (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hsH j).1 t)).add
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hIH j n).1 t)
  have hXnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Xn n t ω) := by
    filter_upwards [hXc, ae_all_iff.mpr fun j => (hsK j).2.1,
      ae_all_iff.mpr fun j => (hIK j n).2.2.1] with ω hx hl hi
    exact (hx.sub (continuous_finsetSum _ fun j _ => hl j)).add
      (continuous_finsetSum _ fun j _ => hi j)
  have hYnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Yn n t ω) := by
    filter_upwards [hYc, ae_all_iff.mpr fun j => (hsH j).2.1,
      ae_all_iff.mpr fun j => (hIH j n).2.2.1] with ω hy hl hi
    exact (hy.sub (continuous_finsetSum _ fun j _ => hl j)).add
      (continuous_finsetSum _ fun j _ => hi j)
  have hLK0 (j) : LK j 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hLH0 (j) : LH j 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (H j) (hHa j) (hHc j)
  have hIK0 (j n) : IK j n 0 =ᵐ[P] 0 := by
    obtain ⟨G, hG, hIG⟩ := (hIK j n).2.2.2.2 0
    exact hIG.trans (ito_terminal_cutoff_zero (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) _ G hG)
  have hIH0 (j n) : IH j n 0 =ᵐ[P] 0 := by
    obtain ⟨G, hG, hIG⟩ := (hIH j n).2.2.2.2 0
    exact hIG.trans (ito_terminal_cutoff_zero (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) _ G hG)
  have hXn0 (n) : Xn n 0 =ᵐ[P] X 0 := by
    filter_upwards [ae_all_iff.mpr hLK0, ae_all_iff.mpr fun j => hIK0 j n] with ω hl hi
    simp only [Xn, hl, hi, Pi.zero_apply, Finset.sum_const_zero, sub_zero, add_zero]
  have hYn0 (n) : Yn n 0 =ᵐ[P] Y 0 := by
    filter_upwards [ae_all_iff.mpr hLH0, ae_all_iff.mpr fun j => hIH0 j n] with ω hl hi
    simp only [Yn, hl, hi, Pi.zero_apply, Finset.sum_const_zero, sub_zero, add_zero]
  have hXnI (n S) : (fun ω => Xn n S ω - Xn n 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, IK j n S ω := by
    filter_upwards [hXI S, hXn0 n] with ω hx hz
    change X S ω - X 0 ω - _ = ∑ j, LK j S ω at hx
    rw [hz]
    dsimp only [Xn]
    linarith only [hx]
  have hYnJ (n S) : (fun ω => Yn n S ω - Yn n 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, IH j n S ω := by
    filter_upwards [hYJ S, hYn0 n] with ω hy hz
    change Y S ω - Y 0 ω - _ = ∑ j, LH j S ω at hy
    rw [hz]
    dsimp only [Yn]
    linarith only [hy]
  have hproduct (n) := local_finite_driver_product_ito B hB ℱ hBa hind hcross hjoint
    (Xn n) (Yn n) a b (hXna n) (hYna n) (hXnc n) (hYnc n) ha hb
    (Kn n) (Hn n) (hKna n) (hHna n) (hKnc n) (hHnc n) (fun _ => n) (fun _ => n)
    (hKnb n) (hHnb n) (fun j => IK j n) (fun j => IH j n)
    (fun j => (hIK j n).2.2.2.2) (fun j => (hIH j n).2.2.2.2) (hXnI n) (hYnJ n)
  have hPloc (n j) := continuousLocalIto_prefix_locality (hB j) ℱ (hBa j) (hind j)
    (fun t ω => X t ω * H j t ω) (fun t ω => Xn n t ω * Hn n j t ω)
    (fun t => (hXa t).mul (hHa j t)) (fun t => (hXna n t).mul (hHna n j t))
    ((hXc.and (hHc j)).mono fun _ h => h.1.mul h.2)
    (((hXnc n).and (hHnc n j)).mono fun _ h => h.1.mul h.2)
  have hQloc (n j) := continuousLocalIto_prefix_locality (hB j) ℱ (hBa j) (hind j)
    (fun t ω => Y t ω * K j t ω) (fun t ω => Yn n t ω * Kn n j t ω)
    (fun t => (hYa t).mul (hKa j t)) (fun t => (hYna n t).mul (hKna n j t))
    ((hYc.and (hKc j)).mono fun _ h => h.1.mul h.2)
    (((hYnc n).and (hKnc n j)).mono fun _ h => h.1.mul h.2)
  filter_upwards [ae_all_iff.mpr hKc, ae_all_iff.mpr hHc,
    ae_all_iff.mpr hKprefix, ae_all_iff.mpr hHprefix, ae_all_iff.mpr hproduct,
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hPloc n),
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hQloc n)]
    with ω hk hh hkp hhp hp hpl hql
  intro T
  let F := fun t => ∑ j, (‖K j t ω‖ + ‖H j t ω‖)
  have hFc : Continuous F := continuous_finsetSum _ fun j _ => (hk j).norm.add (hh j).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hFc.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hFn (t : ℝ≥0) (ht : t ≤ T) : F t ≤ (n : ℝ) :=
    (Real.le_norm_self _).trans ((hC t ⟨bot_le, ht⟩).trans (Nat.le_ceil C))
  have hsum (j t) : ‖K j t ω‖ + ‖H j t ω‖ ≤ F t := by
    change ‖K j t ω‖ + ‖H j t ω‖ ≤ ∑ k, (‖K k t ω‖ + ‖H k t ω‖)
    exact Finset.single_le_sum
      (fun k _ => add_nonneg (norm_nonneg (K k t ω)) (norm_nonneg (H k t ω))) (Finset.mem_univ j)
  have hKb (j t) (ht : t ≤ T) : ‖K j t ω‖ ≤ (n : ℝ) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans ((hsum j t).trans (hFn t ht))
  have hHb (j t) (ht : t ≤ T) : ‖H j t ω‖ ≤ (n : ℝ) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans ((hsum j t).trans (hFn t ht))
  have hKe (j t) (ht : t ≤ T) : Kn n j t ω = K j t ω :=
    realAmplitudeClip_eq_of_bound n _ (hKb j t ht)
  have hHe (j t) (ht : t ≤ T) : Hn n j t ω = H j t ω :=
    realAmplitudeClip_eq_of_bound n _ (hHb j t ht)
  have hXe (t : ℝ≥0) (ht : t ≤ T) : Xn n t ω = X t ω := by
    have he : (∑ j, LK j t ω) = ∑ j, IK j n t ω :=
      Finset.sum_congr rfl fun j _ => hkp j T n (hKb j) t ht
    dsimp only [Xn]
    rw [he]
    ring
  have hYe (t : ℝ≥0) (ht : t ≤ T) : Yn n t ω = Y t ω := by
    have he : (∑ j, LH j t ω) = ∑ j, IH j n t ω :=
      Finset.sum_congr rfl fun j _ => hhp j T n (hHb j) t ht
    dsimp only [Yn]
    rw [he]
    ring
  have hPe (j) : weightedLocalIto (hB j) ℱ (hBa j) (hind j)
      X (H j) hXa (hHa j) hXc (hHc j) T ω =
      weightedLocalIto (hB j) ℱ (hBa j) (hind j)
        (Xn n) (Hn n j) (hXna n) (hHna n j) (hXnc n) (hHnc n j) T ω :=
    hpl n j T (fun t ht => by rw [hXe t ht, hHe j t ht]) T le_rfl
  have hQe (j) : weightedLocalIto (hB j) ℱ (hBa j) (hind j)
      Y (K j) hYa (hKa j) hYc (hKc j) T ω =
      weightedLocalIto (hB j) ℱ (hBa j) (hind j)
        (Yn n) (Kn n j) (hYna n) (hKna n j) (hYnc n) (hKnc n j) T ω :=
    hql n j T (fun t ht => by rw [hYe t ht, hKe j t ht]) T le_rfl
  have hd : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      Xn n r.toNNReal ω * b r.toNNReal ω + Yn n r.toNNReal ω * a r.toNNReal ω +
        ∑ j, Kn n j r.toNNReal ω * Hn n j r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), X r.toNNReal ω * b r.toNNReal ω +
        Y r.toNNReal ω * a r.toNNReal ω + ∑ j, K j r.toNNReal ω * H j r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have ht : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only
    rw [hXe _ ht, hYe _ ht]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hKe j _ ht, hHe j _ ht]
  have ht := hp n T
  rw [hXe T le_rfl, hYe T le_rfl, hXe 0 bot_le, hYe 0 bot_le, hd] at ht
  rw [← Finset.sum_congr rfl (fun j _ => hPe j),
    ← Finset.sum_congr rfl (fun j _ => hQe j)] at ht
  exact ht

end MatrixBougerol.ContinuousFiniteDriverItoProduct
