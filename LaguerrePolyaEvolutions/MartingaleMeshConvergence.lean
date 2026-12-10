module

public import LaguerrePolyaEvolutions.CompensatedMesh
public import LaguerreEvolution.Internal.BrownianTaylorRemainderLimit
public import LaguerreEvolution.Internal.VectorTaylorMeshPath

/-! Uniform-mesh estimates for a stopped continuous martingale, used in the
reciprocal Itô step of Proposition 3.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft LaguerreGeneral.Internal

/-- For a bounded continuous martingale, the expectation of the sum of fourth
powers of the increments vanishes as the mesh tends to zero. -/
theorem integral_fourthMesh_tendsto_zero_of_bounded_martingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M : Process Ω ℝ} (hM : Martingale M F P) (T : Time)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) {C : ℝ} (hC : 0 ≤ C)
    (hMbd : ∀ t, ∀ᵐ ω ∂P, |M t ω| ≤ C) :
    Tendsto (fun n : ℕ => ∫ ω, ∑ j ∈ Finset.range (n + 1),
      (M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω) ^ 4 ∂P)
      atTop (𝓝 0) := by
  let D (n j : ℕ) (ω : Ω) := M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω
  let Q (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n + 1), D n j ω ^ 2
  let Z (n : ℕ) (ω : Ω) := ⨆ j : Fin (n + 1), D n j ω ^ 2
  let R (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n + 1), D n j ω ^ 4
  have hDm (n j : ℕ) : Measurable (D n j) :=
    ((hM.stronglyAdapted (uniformItoTime T n (j + 1))).mono (F.le _)).measurable.sub
      ((hM.stronglyAdapted (uniformItoTime T n j)).mono (F.le _)).measurable
  have hQm (n : ℕ) : Measurable (Q n) :=
    Finset.measurable_fun_sum _ fun j _ => (hDm n j).pow_const 2
  have hZm (n : ℕ) : Measurable (Z n) := Measurable.iSup fun j => (hDm n j).pow_const 2
  have hRm (n : ℕ) : Measurable (R n) :=
    Finset.measurable_fun_sum _ fun j _ => (hDm n j).pow_const 4
  have hDb (n : ℕ) : ∀ᵐ ω ∂P, ∀ j : ℕ, |D n j ω| ≤ C + C := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hMbd (uniformItoTime T n j), hMbd (uniformItoTime T n (j + 1))] with ω h₁ h₂
    exact (abs_sub _ _).trans (add_le_add h₂ h₁)
  have hsq {d : ℝ} (h : |d| ≤ C + C) : d ^ 2 ≤ (C + C) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hQ0 (n : ℕ) (ω : Ω) : 0 ≤ Q n ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hleZ (n : ℕ) (ω : Ω) (j : Fin (n + 1)) : D n j ω ^ 2 ≤ Z n ω :=
    le_ciSup (Finite.bddAbove_range (fun k : Fin (n + 1) => D n k ω ^ 2)) j
  have hZ0 (n : ℕ) (ω : Ω) : 0 ≤ Z n ω := (sq_nonneg _).trans (hleZ n ω 0)
  have hZb (n : ℕ) : ∀ᵐ ω ∂P, Z n ω ≤ (C + C) ^ 2 := by
    filter_upwards [hDb n] with ω hω
    exact ciSup_le fun j => hsq (hω j)
  have hQb (n : ℕ) : ∀ᵐ ω ∂P, Q n ω ≤ (n + 1 : ℝ) * (C + C) ^ 2 := by
    filter_upwards [hDb n] with ω hω
    calc
      Q n ω ≤ ∑ _j ∈ Finset.range (n + 1), (C + C) ^ 2 :=
        Finset.sum_le_sum fun j _ => hsq (hω j)
      _ = _ := by simp
  have hcontZ : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
    filter_upwards [hcont] with ω hω
    apply tendsto_order.2
    refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hZ0 n ω), ?_⟩
    intro b hb
    have hδ : 0 < Real.sqrt (b / 2) := Real.sqrt_pos.2 (by positivity)
    filter_upwards [uniform_vector_path_increments_small M T ω hω _ hδ] with n hn
    have hupper : Z n ω ≤ b / 2 := by
      apply ciSup_le
      intro j
      have hd : |D n j ω| < Real.sqrt (b / 2) := by
        simpa only [Real.dist_eq, D, abs_sub_comm] using hn j j.isLt
      have hh := pow_le_pow_left₀ (abs_nonneg _) hd.le 2
      simpa only [sq_abs, Real.sq_sqrt (show 0 ≤ b / 2 by positivity)] using hh
    linarith
  have hZint : Tendsto (fun n => ∫ ω, Z n ω ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ : Ω => (0 : ℝ))
      (fun _ : Ω => ((C + C) ^ 2) ^ 2)
      (fun n => ((hZm n).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n => (hZb n).mono fun ω hω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hZ0 n ω) hω 2)
      (hcontZ.mono fun ω hω => by simpa using hω.pow 2)
  have hQint (n : ℕ) : Integrable (fun ω => Q n ω ^ 2) P :=
    Integrable.of_bound ((hQm n).pow_const 2).aestronglyMeasurable _ <|
      (hQb n).mono fun ω hω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hQ0 n ω) hω 2
  have hZI (n : ℕ) : Integrable (fun ω => Z n ω ^ 2) P :=
    Integrable.of_bound ((hZm n).pow_const 2).aestronglyMeasurable _ <|
      (hZb n).mono fun ω hω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hZ0 n ω) hω 2
  have hQI (n : ℕ) : (∫ ω, Q n ω ^ 2 ∂P) ≤ 16 * C ^ 4 :=
    integral_squaredMesh_sq_le_of_bounded_martingale hM
      (uniformItoTime T n) (uniformItoTime_mono T n) (n + 1) hC (fun j => hMbd _)
  have hZQ (n : ℕ) : Integrable (fun ω => Z n ω * Q n ω) P := by
    apply Integrable.of_bound ((hZm n).mul (hQm n)).aestronglyMeasurable
      (((C + C) ^ 2) * ((n + 1 : ℝ) * (C + C) ^ 2))
    filter_upwards [hZb n, hQb n] with ω hz hq
    change ‖Z n ω * Q n ω‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hZ0 n ω) (hQ0 n ω))]
    exact mul_le_mul hz hq (hQ0 n ω) (sq_nonneg _)
  have hR0 (n : ℕ) (ω : Ω) : 0 ≤ R n ω := Finset.sum_nonneg fun _ _ => by positivity
  have hRle (n : ℕ) (ω : Ω) : R n ω ≤ Z n ω * Q n ω := by
    change ∑ j ∈ Finset.range (n + 1), D n j ω ^ 4 ≤
      Z n ω * ∑ j ∈ Finset.range (n + 1), D n j ω ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [show D n j ω ^ 4 = D n j ω ^ 2 * D n j ω ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hleZ n ω ⟨j, Finset.mem_range.mp hj⟩) (sq_nonneg _)
  have hRZ (n : ℕ) : (∫ ω, R n ω ∂P) ≤ ∫ ω, Z n ω * Q n ω ∂P := by
    have hRI := (hZQ n).mono ((hRm n).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hR0 n ω), Real.norm_of_nonneg (mul_nonneg (hZ0 n ω) (hQ0 n ω))]
        exact hRle n ω)
    exact integral_mono hRI (hZQ n) (hRle n)
  have hUV (n : ℕ) : (∫ ω, Z n ω * Q n ω ∂P) ≤
      Real.sqrt (∫ ω, Z n ω ^ 2 ∂P) * Real.sqrt (16 * C ^ 4) := by
    have hz := (memLp_two_iff_integrable_sq (hZm n).aestronglyMeasurable).2 (hZI n)
    have hq := (memLp_two_iff_integrable_sq (hQm n).aestronglyMeasurable).2 (hQint n)
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall (hZ0 n)) (Eventually.of_forall (hQ0 n))
      (by simpa only [ENNReal.ofReal_ofNat] using hz) (by simpa only [ENNReal.ofReal_ofNat] using hq)
    have hs : (∫ ω, Z n ω * Q n ω ∂P) ≤
        Real.sqrt (∫ ω, Z n ω ^ 2 ∂P) * Real.sqrt (∫ ω, Q n ω ^ 2 ∂P) := by
      simpa only [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, Nat.cast_ofNat] using h
    exact hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hQI n)) (Real.sqrt_nonneg _))
  change Tendsto (fun n => ∫ ω, R n ω ∂P) atTop (𝓝 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => Real.sqrt (∫ ω, Z n ω ^ 2 ∂P) * Real.sqrt (16 * C ^ 4))
  · simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp hZint).mul_const (Real.sqrt (16 * C ^ 4))
  · intro n
    exact integral_nonneg (hR0 n)
  · intro n
    exact (hRZ n).trans (hUV n)

/-- The predictable weighted quadratic errors converge to zero in `L²` on the
uniform grid, for a bounded stopped martingale with bounded bracket density. -/
theorem integral_weighted_compensated_mesh_sq_tendsto_zero
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M B : Process Ω ℝ} (hM : Martingale M F P)
    (hB : Martingale (fun t => M t * M t - B t) F P) (T : Time)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) {C D L K : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hMbd : ∀ t, ∀ᵐ ω ∂P, |M t ω| ≤ C) (hBbd : ∀ t, ∀ᵐ ω ∂P, |B t ω| ≤ D)
    (hLip : ∀ s t : Time, ∀ᵐ ω ∂P, |B t ω - B s ω| ≤ L * |(t : ℝ) - (s : ℝ)|)
    (W : ℕ → ℕ → Ω → ℝ) (hW : ∀ n j, StronglyMeasurable[F (uniformItoTime T n j)] (W n j))
    (hWbd : ∀ n j, ∀ᵐ ω ∂P, |W n j ω| ≤ K) :
    Tendsto (fun n : ℕ => ∫ ω, (∑ j ∈ Finset.range (n + 1), W n j ω *
      ((M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω) ^ 2 -
       (B (uniformItoTime T n (j + 1)) ω - B (uniformItoTime T n j) ω))) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let A (n j : ℕ) (ω : Ω) := (M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω) ^ 4
  let V (n j : ℕ) (ω : Ω) := (B (uniformItoTime T n (j + 1)) ω - B (uniformItoTime T n j) ω) ^ 2
  have hMm (t : Time) : Measurable (M t) := ((hM.stronglyAdapted t).mono (F.le _)).measurable
  have hBm (t : Time) : Measurable (B t) := by
    have he : B t = M t * M t - (M t * M t - B t) := by abel
    rw [he]
    exact ((hMm t).mul (hMm t)).sub ((hB.stronglyAdapted t).mono (F.le _)).measurable
  have hAi (n j : ℕ) : Integrable (A n j) P := by
    apply Integrable.of_bound (((hMm _).sub (hMm _)).pow_const 4).aestronglyMeasurable ((C + C) ^ 4)
    filter_upwards [hMbd (uniformItoTime T n (j + 1)), hMbd (uniformItoTime T n j)] with ω h₁ h₂
    let d := M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω
    change ‖d ^ 4‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ d ^ 4)]
    have hd : |d| ≤ C + C := (abs_sub _ _).trans (add_le_add h₁ h₂)
    simpa only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
      using pow_le_pow_left₀ (abs_nonneg _) hd 4
  have hVb (n j : ℕ) : ∀ᵐ ω ∂P, V n j ω ≤ (L * (T : ℝ) / (n + 1)) ^ 2 := by
    filter_upwards [hLip (uniformItoTime T n j) (uniformItoTime T n (j + 1))] with ω hω
    have he : (uniformItoTime T n (j + 1) : ℝ) - (uniformItoTime T n j : ℝ) =
        (T : ℝ) / (n + 1) := by rw [uniformItoTime_next]; ring
    rw [he, abs_of_nonneg (show 0 ≤ (T : ℝ) / (n + 1) by positivity), ← mul_div_assoc] at hω
    simpa only [sq_abs, V] using pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hVi (n j : ℕ) : Integrable (V n j) P := by
    apply Integrable.of_bound (((hBm _).sub (hBm _)).pow_const 2).aestronglyMeasurable
      ((L * (T : ℝ) / (n + 1)) ^ 2)
    exact (hVb n j).mono fun ω hω => by
      change ‖V n j ω‖ ≤ _
      rw [Real.norm_of_nonneg (show 0 ≤ V n j ω from sq_nonneg _)]
      exact hω
  have hVint (n j : ℕ) : (∫ ω, V n j ω ∂P) ≤ (L * (T : ℝ) / (n + 1)) ^ 2 := by
    simpa using integral_mono_ae (hVi n j) (integrable_const _) (hVb n j)
  have hsum (n : ℕ) : (∑ j ∈ Finset.range (n + 1), ∫ ω, A n j ω + V n j ω ∂P) ≤
      (∫ ω, ∑ j ∈ Finset.range (n + 1), A n j ω ∂P) + (L * (T : ℝ)) ^ 2 / (n + 1) := by
    simp_rw [integral_add (hAi n _) (hVi n _), Finset.sum_add_distrib]
    rw [integral_finsetSum _ (fun j _ => hAi n j)]
    apply add_le_add_right
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), (L * (T : ℝ) / (n + 1)) ^ 2 :=
        Finset.sum_le_sum fun j _ => hVint n j
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
  have hlimit : Tendsto (fun n : ℕ => 2 * K ^ 2 *
      ((∫ ω, ∑ j ∈ Finset.range (n + 1), A n j ω ∂P) + (L * (T : ℝ)) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ => (L * (T : ℝ)) ^ 2 / (n + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have ha := integral_fourthMesh_tendsto_zero_of_bounded_martingale hM T hcont hC hMbd
    simpa only [add_zero, mul_zero] using (ha.add hdiv).const_mul (2 * K ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimit ?_ ?_
  · intro n
    exact integral_nonneg fun _ => sq_nonneg _
  · intro n
    refine (integral_weighted_compensated_mesh_sq_le hM hB (uniformItoTime T n)
      (uniformItoTime_mono T n) (n + 1) (W n) (hW n) hC hD hK
      (fun _ => hMbd _) (fun _ => hBbd _) (hWbd n)).trans ?_
    exact mul_le_mul_of_nonneg_left (hsum n) (by positivity)

/-- Predictable weighted quadratic variations converge in measure to the
corresponding weighted bracket increments. -/
theorem weighted_compensated_mesh_tendstoInMeasure
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M B : Process Ω ℝ} (hM : Martingale M F P)
    (hB : Martingale (fun t => M t * M t - B t) F P) (T : Time)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) {C D L K : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hMbd : ∀ t, ∀ᵐ ω ∂P, |M t ω| ≤ C) (hBbd : ∀ t, ∀ᵐ ω ∂P, |B t ω| ≤ D)
    (hLip : ∀ s t : Time, ∀ᵐ ω ∂P, |B t ω - B s ω| ≤ L * |(t : ℝ) - (s : ℝ)|)
    (W : ℕ → ℕ → Ω → ℝ) (hW : ∀ n j, StronglyMeasurable[F (uniformItoTime T n j)] (W n j))
    (hWbd : ∀ n j, ∀ᵐ ω ∂P, |W n j ω| ≤ K) :
    TendstoInMeasure P (fun n ω => ∑ j ∈ Finset.range (n + 1), W n j ω *
      ((M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω) ^ 2 -
       (B (uniformItoTime T n (j + 1)) ω - B (uniformItoTime T n j) ω))) atTop (fun _ => 0) := by
  apply real_tendstoInMeasure_of_mean_square_tendsto
  · intro n
    simp only [sub_zero]
    apply memLp_finsetSum
    intro j _
    let ΔM := M (uniformItoTime T n (j + 1)) - M (uniformItoTime T n j)
    let ΔB := B (uniformItoTime T n (j + 1)) - B (uniformItoTime T n j)
    have hMMeas (t : Time) : StronglyMeasurable (M t) := (hM.stronglyAdapted t).mono (F.le _)
    have hBMeas (t : Time) : StronglyMeasurable (B t) := by
      rw [show B t = M t * M t - (M t * M t - B t) from by abel]
      exact ((hMMeas t).mul (hMMeas t)).sub ((hB.stronglyAdapted t).mono (F.le _))
    change MemLp (W n j * (ΔM ^ 2 - ΔB)) 2 P
    apply MemLp.of_bound (((hW n j).mono (F.le _)).mul
      (((hMMeas _).sub (hMMeas _)).pow 2 |>.sub ((hBMeas _).sub (hBMeas _)))).aestronglyMeasurable
      (K * ((C + C) ^ 2 + (D + D)))
    filter_upwards [hWbd n j, hMbd (uniformItoTime T n (j + 1)), hMbd (uniformItoTime T n j),
      hBbd (uniformItoTime T n (j + 1)), hBbd (uniformItoTime T n j)] with ω hω hm₁ hm₀ hb₁ hb₀
    change |W n j ω * (ΔM ω ^ 2 - ΔB ω)| ≤ _
    rw [abs_mul]
    apply mul_le_mul hω _ (abs_nonneg _) hK
    refine (abs_sub _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (add_le_add hb₁ hb₀)))
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (ΔM ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hm₁ hm₀)) 2
  · simpa only [sub_zero] using integral_weighted_compensated_mesh_sq_tendsto_zero
      hM hB T hcont hC hD hK hMbd hBbd hLip W hW hWbd

/-- The mesh quadratic sum of a bounded continuous martingale converges to its
bracket increment on the time interval. The bracket is given by a martingale
test on the original filtration. -/
theorem martingale_quadratic_mesh_tendstoInMeasure
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M B : Process Ω ℝ} (hM : Martingale M F P)
    (hB : Martingale (fun t => M t * M t - B t) F P) (T : Time)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) {C D L : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hMbd : ∀ t, ∀ᵐ ω ∂P, |M t ω| ≤ C) (hBbd : ∀ t, ∀ᵐ ω ∂P, |B t ω| ≤ D)
    (hLip : ∀ s t : Time, ∀ᵐ ω ∂P, |B t ω - B s ω| ≤ L * |(t : ℝ) - (s : ℝ)|) :
    TendstoInMeasure P (fun n ω => ∑ j ∈ Finset.range (n + 1),
      (M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω) ^ 2)
      atTop (fun ω => B T ω - B 0 ω) := by
  let Q (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n + 1),
    (M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω) ^ 2
  let J (ω : Ω) := B T ω - B 0 ω
  have h := weighted_compensated_mesh_tendstoInMeasure hM hB T hcont hC hD
    (K := 1) zero_le_one hMbd hBbd hLip (fun _ _ _ => 1)
    (fun _ _ => stronglyMeasurable_const) (fun _ _ => Eventually.of_forall fun _ => by simp)
  have he (n : ℕ) (ω : Ω) : (∑ j ∈ Finset.range (n + 1), (1 : ℝ) *
      ((M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω) ^ 2 -
       (B (uniformItoTime T n (j + 1)) ω - B (uniformItoTime T n j) ω))) = Q n ω - J ω := by
    have ht := Finset.sum_range_sub (fun k => B (uniformItoTime T n k) ω) (n + 1)
    rw [uniformItoTime_last, uniformItoTime_zero] at ht
    simp only [one_mul, Q, J]
    rw [Finset.sum_sub_distrib, ht]
  simp_rw [he] at h
  intro ε hε
  simpa only [edist_dist, Real.dist_eq, sub_zero] using h ε hε

end LaguerrePolyaEvolutions
