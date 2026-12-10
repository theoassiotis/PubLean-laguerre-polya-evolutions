module

public import LaguerrePolyaEvolutions.MartingaleTaylorRemainder
public import Mathlib.Algebra.Order.Chebyshev

/-! Passing a bounded-stopping mesh limit to tests against the original past.
The uniform squared integral required here is useful for Taylor remainders
when their pointwise bound is a multiple of the total quadratic mesh. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft LaguerreGeneral.Internal

/-- Adding a bounded Lipschitz drift on a fixed horizon preserves the uniform
second-moment bound for the quadratic mesh of a bounded martingale. -/
theorem integral_quadratic_mesh_sq_le_of_lipschitz_drift
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M A X : Process Ω ℝ} (hM : Martingale M F P)
    (hXa : StronglyAdapted F X) (hX : ∀ t ω, X t ω = X 0 ω + M t ω + A t ω)
    {C L : ℝ} (hC : 0 ≤ C) (hMb : ∀ t, ∀ᵐ ω ∂P, |M t ω| ≤ C)
    (hA : ∀ᵐ ω ∂P, ∀ s t : Time, |A t ω - A s ω| ≤ L * |(t : ℝ) - (s : ℝ)|)
    (T : Time) (n : ℕ) :
    let Q := fun ω => ∑ j ∈ Finset.range (n + 1),
      (X (uniformItoTime T n (j + 1)) ω - X (uniformItoTime T n j) ω) ^ 2;
    Integrable (fun ω => Q ω ^ 2) P ∧
      (∫ ω, Q ω ^ 2 ∂P) ≤ 128 * C ^ 4 + 8 * (L * (T : ℝ)) ^ 4 := by
  let Δ (Y : Process Ω ℝ) (j : ℕ) (ω : Ω) :=
    Y (uniformItoTime T n (j + 1)) ω - Y (uniformItoTime T n j) ω
  let Q (Y : Process Ω ℝ) (ω : Ω) := ∑ j ∈ Finset.range (n + 1), Δ Y j ω ^ 2
  have hm (Y : Process Ω ℝ) (hY : StronglyAdapted F Y) : Measurable (Q Y) := by
    have hYm (t : Time) : Measurable (Y t) := ((hY t).mono (F.le t)).measurable
    exact Finset.measurable_fun_sum _ fun j _ => ((hYm _).sub (hYm _)).pow_const 2
  have hMdiff (j : ℕ) : ∀ᵐ ω ∂P, |Δ M j ω| ≤ C + C := by
    filter_upwards [hMb (uniformItoTime T n (j + 1)), hMb (uniformItoTime T n j)] with ω h₁ h₀
    exact (abs_sub _ _).trans (add_le_add h₁ h₀)
  have hMQi : Integrable (fun ω => Q M ω ^ 2) P := by
    apply Integrable.of_bound ((hm M hM.stronglyAdapted).pow_const 2).aestronglyMeasurable
      (((n + 1 : ℝ) * (C + C) ^ 2) ^ 2)
    filter_upwards [ae_all_iff.mpr hMdiff] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      Q M ω ≤ ∑ _j ∈ Finset.range (n + 1), (C + C) ^ 2 := by
        exact Finset.sum_le_sum fun j _ => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hω j) 2
      _ = _ := by simp
  have hMbound : (∫ ω, Q M ω ^ 2 ∂P) ≤ 16 * C ^ 4 :=
    integral_squaredMesh_sq_le_of_bounded_martingale hM (uniformItoTime T n) (uniformItoTime_mono T n)
      (n + 1) hC (fun _ => hMb _)
  have hDA (ω : Ω) (hω : ∀ s t : Time, |A t ω - A s ω| ≤ L * |(t : ℝ) - (s : ℝ)|) :
      Q A ω ≤ (L * (T : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (n + 1), (L * (T : ℝ) / (n + 1)) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have h := hω (uniformItoTime T n j) (uniformItoTime T n (j + 1))
        have ht : (uniformItoTime T n (j + 1) : ℝ) - (uniformItoTime T n j : ℝ) =
            (T : ℝ) / (n + 1) := by rw [uniformItoTime_next]; ring
        rw [ht, abs_of_nonneg (show 0 ≤ (T : ℝ) / (n + 1) by positivity), ← mul_div_assoc] at h
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = (L * (T : ℝ)) ^ 2 / (n + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
      _ ≤ _ := div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hXcompare (ω : Ω) : Q X ω ≤ 2 * Q M ω + 2 * Q A ω := by
    simp only [Q, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have he : Δ X j ω = Δ M j ω + Δ A j ω := by
      simp only [Δ]
      rw [hX (uniformItoTime T n (j + 1)) ω, hX (uniformItoTime T n j) ω]
      ring
    rw [he]
    nlinarith [sq_nonneg (Δ M j ω - Δ A j ω)]
  have hXbd : ∀ᵐ ω ∂P, Q X ω ^ 2 ≤ 8 * Q M ω ^ 2 + 8 * (L * (T : ℝ)) ^ 4 := by
    filter_upwards [hA] with ω hω
    have hq := (hXcompare ω).trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hDA ω hω) (by norm_num)))
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg (s := Finset.range (n + 1))
      (fun j _ => sq_nonneg (Δ X j ω))) hq 2
    nlinarith [sq_nonneg (Q M ω - (L * (T : ℝ)) ^ 2)]
  have hDom : Integrable (fun ω => 8 * Q M ω ^ 2 + 8 * (L * (T : ℝ)) ^ 4) P :=
    (hMQi.const_mul 8).add (integrable_const _)
  change Integrable (fun ω => Q X ω ^ 2) P ∧ (∫ ω, Q X ω ^ 2 ∂P) ≤ _
  have hXi : Integrable (fun ω => Q X ω ^ 2) P := by
    apply hDom.mono' ((hm X hXa).pow_const 2).aestronglyMeasurable
    filter_upwards [hXbd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  refine ⟨hXi, (integral_mono_ae hXi hDom hXbd).trans ?_⟩
  rw [integral_add (hMQi.const_mul 8) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  linarith

/-- Coordinatewise stopped energy bounds give the uniform second moment of the
total quadratic mesh, which controls the vector Taylor remainder. -/
theorem integral_vector_quadratic_mesh_sq_le_of_lipschitz_drift
    {Ω ι : Type} [m : MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {X : Process Ω (ι → ℝ)} {M A : ι → Process Ω ℝ}
    (hXa : StronglyAdapted F X) (hM : ∀ i, Martingale (M i) F P)
    (hX : ∀ i t ω, X t ω i = X 0 ω i + M i t ω + A i t ω)
    {C L : ι → ℝ} (hC : ∀ i, 0 ≤ C i) (hMb : ∀ i t, ∀ᵐ ω ∂P, |M i t ω| ≤ C i)
    (hA : ∀ i, ∀ᵐ ω ∂P, ∀ s t : Time, |A i t ω - A i s ω| ≤ L i * |(t : ℝ) - (s : ℝ)|)
    (T : Time) (n : ℕ) :
    let Q := fun ω => ∑ j ∈ Finset.range (n + 1), ∑ i,
      (X (uniformItoTime T n (j + 1)) ω i - X (uniformItoTime T n j) ω i) ^ 2;
    Integrable (fun ω => Q ω ^ 2) P ∧ (∫ ω, Q ω ^ 2 ∂P) ≤
      (Fintype.card ι : ℝ) * ∑ i, (128 * C i ^ 4 + 8 * (L i * (T : ℝ)) ^ 4) := by
  let Q (i : ι) (ω : Ω) := ∑ j ∈ Finset.range (n + 1),
    (X (uniformItoTime T n (j + 1)) ω i - X (uniformItoTime T n j) ω i) ^ 2
  have hXi (i : ι) : StronglyAdapted F (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hq (i : ι) : Integrable (fun ω => Q i ω ^ 2) P ∧
      (∫ ω, Q i ω ^ 2 ∂P) ≤ 128 * C i ^ 4 + 8 * (L i * (T : ℝ)) ^ 4 :=
    integral_quadratic_mesh_sq_le_of_lipschitz_drift (hM i) (hXi i) (hX i) (hC i) (hMb i) (hA i) T n
  have hqm (i : ι) : Measurable (Q i) := by
    have hm (t : Time) : Measurable (fun ω => X t ω i) := (((hXi i) t).mono (F.le t)).measurable
    exact Finset.measurable_fun_sum _ fun j _ => ((hm _).sub (hm _)).pow_const 2
  have hDom : Integrable (fun ω => (Fintype.card ι : ℝ) * ∑ i, Q i ω ^ 2) P :=
    (integrable_finsetSum _ fun i _ => (hq i).1).const_mul _
  have hCS (ω : Ω) : (∑ i, Q i ω) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, Q i ω ^ 2 := by
    simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Q i ω)
  have hi : Integrable (fun ω => (∑ i, Q i ω) ^ 2) P := by
    apply hDom.mono' ((Finset.measurable_fun_sum Finset.univ fun i _ => hqm i).pow_const 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hCS ω
  have hsum : (∫ ω, (∑ i, Q i ω) ^ 2 ∂P) ≤
      (Fintype.card ι : ℝ) * ∑ i, (128 * C i ^ 4 + 8 * (L i * (T : ℝ)) ^ 4) := by
    refine (integral_mono hi hDom hCS).trans ?_
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hq i).1)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hq i).2) (by positivity)
  have he (ω : Ω) : (∑ j ∈ Finset.range (n + 1), ∑ i,
      (X (uniformItoTime T n (j + 1)) ω i - X (uniformItoTime T n j) ω i) ^ 2) = ∑ i, Q i ω :=
    Finset.sum_comm
  dsimp only
  simp_rw [he]
  exact ⟨hi, hsum⟩

/-- A sequence converging to zero in measure with bounded second moments has
vanishing integrals against any fixed event. -/
theorem tendsto_setIntegral_zero_of_inMeasure_of_secondMomentBound
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℕ → Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hfi : ∀ n, Integrable (fun ω => f n ω ^ 2) P)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ n, (∫ ω, f n ω ^ 2 ∂P) ≤ C)
    (hlim : TendstoInMeasure P f atTop (fun _ => 0)) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, f n ω ∂P) atTop (𝓝 0) := by
  have hFInt (n : ℕ) : Integrable (f n) P :=
    ((memLp_two_iff_integrable_sq (hf n)).2 (hfi n)).integrable (by norm_num)
  have hNorm (n : ℕ) : |∫ ω in A, f n ω ∂P| ≤ ∫ ω, |f n ω| ∂P := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact integral_mono_measure (Measure.restrict_le_self) (Eventually.of_forall fun _ => abs_nonneg _)
      (hFInt n).abs
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, _, hφAE⟩ := ((TendstoInMeasure.comp hlim hns) :
    TendstoInMeasure P (f ∘ ns) atTop (fun _ => 0)).exists_seq_tendsto_ae
  refine ⟨φ, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := 1 + 2 * C / ε
  have hR : 0 < R := by dsimp [R]; positivity
  have htail : C / R < ε / 2 := by
    apply (div_lt_iff₀ hR).2
    have he : ε / 2 * R = ε / 2 + C := by
      dsimp [R]
      field_simp
    rw [he]
    linarith
  let clip (n : ℕ) (ω : Ω) := min |f (ns (φ n)) ω| R
  have hclipm (n : ℕ) : AEStronglyMeasurable (clip n) P :=
    (continuous_abs.min continuous_const).comp_aestronglyMeasurable (hf (ns (φ n)))
  have hclip0 (n : ℕ) (ω : Ω) : 0 ≤ clip n ω := le_min (abs_nonneg _) hR.le
  have hclipb (n : ℕ) (ω : Ω) : ‖clip n ω‖ ≤ R := by
    rw [Real.norm_of_nonneg (hclip0 n ω)]
    exact min_le_right _ _
  have hcliplim : Tendsto (fun n => ∫ ω, clip n ω ∂P) atTop (𝓝 0) := by
    have hp : ∀ᵐ ω ∂P, Tendsto (fun n => clip n ω) atTop (𝓝 0) := by
      filter_upwards [hφAE] with ω hω
      have he := hω.abs.min (tendsto_const_nhds (x := R))
      simpa only [clip, Function.comp_apply, abs_zero, min_eq_left hR.le] using he
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ : Ω => (0 : ℝ))
      (fun _ => R) hclipm (integrable_const _) (fun n => Eventually.of_forall (hclipb n)) hp
  have hclipi (n : ℕ) : Integrable (clip n) P :=
    Integrable.of_bound (hclipm n) R (Eventually.of_forall (hclipb n))
  have hmain (n : ℕ) : (∫ ω, |f (ns (φ n)) ω| ∂P) ≤ (∫ ω, clip n ω ∂P) + C / R := by
    let g := f (ns (φ n))
    have hp (ω : Ω) : |g ω| ≤ clip n ω + g ω ^ 2 / R := by
      change |g ω| ≤ min |g ω| R + g ω ^ 2 / R
      by_cases h : |g ω| ≤ R
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
        have hsq : |g ω| ≤ g ω ^ 2 / R := by
          apply (le_div_iff₀ hR).2
          rw [← sq_abs (g ω), pow_two]
          exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) (abs_nonneg _)
        linarith
    calc
      _ ≤ ∫ ω, clip n ω + g ω ^ 2 / R ∂P :=
        integral_mono (hFInt _).abs ((hclipi n).add ((hfi _).div_const _)) hp
      _ = (∫ ω, clip n ω ∂P) + (∫ ω, g ω ^ 2 ∂P) / R := by
        rw [integral_add (hclipi n) ((hfi _).div_const _), integral_div]
      _ ≤ _ := by
        exact add_le_add_right (div_le_div_of_nonneg_right (hbound _) hR.le) _
  filter_upwards [hcliplim.eventually (Iio_mem_nhds (half_pos hε))] with n hn
  change (∫ ω, clip n ω ∂P) < ε / 2 at hn
  rw [Real.dist_eq, sub_zero]
  exact (hNorm _).trans_lt ((hmain n).trans_lt (by linarith))

/-- All Taylor increments in a compact convex set have a common quadratic
bound, including mesh intervals for which the two endpoints are far apart. -/
theorem exists_bound_vectorTaylorRemainder_compact
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖vectorTaylorRemainder f x y‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨δ, hδ, hδK⟩ := vectorTaylorRemainder_uniform f hf K hK hconv 1 zero_lt_one
  obtain ⟨D, hD⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (vectorTaylorRemainder_continuous f hf).continuousOn
  let C := max 1 (max D 0 / δ ^ 2)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  by_cases hxy : dist x y < δ
  · exact (hδK x hx y hy hxy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hgap : δ ≤ ‖y - x‖ := by simpa only [dist_comm x y, dist_eq_norm] using le_of_not_gt hxy
    have hgap' := pow_le_pow_left₀ hδ.le hgap 2
    have hDC : max D 0 ≤ C * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp (le_max_right _ _)
    exact ((hD (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)).trans
      (hDC.trans (mul_le_mul_of_nonneg_left hgap' hC))

/-- The compact stopped Taylor remainders can be removed inside every event
test once the total quadratic mesh has a uniform second-moment bound. -/
theorem tendsto_setIntegral_vectorTaylor_of_quadraticSecondMomentBound
    {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    (X : Process Ω (ι → ℝ)) (hXm : ∀ t, StronglyMeasurable (X t))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : Time) {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hXK : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ K)
    {Q : ℕ → Ω → ℝ}
    (hQ : ∀ n ω, Q n ω = ∑ j ∈ Finset.range (n + 1), ∑ i,
      (X (uniformItoTime T n (j + 1)) ω i - X (uniformItoTime T n j) ω i) ^ 2)
    (hQi : ∀ n, Integrable (fun ω => Q n ω ^ 2) P) {D : ℝ} (hD : 0 ≤ D)
    (hQD : ∀ n, (∫ ω, Q n ω ^ 2 ∂P) ≤ D)
    (hlim : TendstoInMeasure P (fun n ω => vectorTaylorSum f
      (fun j => X (uniformItoTime T n j) ω) (n + 1)) atTop (fun _ => 0)) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, vectorTaylorSum f (fun j => X (uniformItoTime T n j) ω) (n + 1) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_vectorTaylorRemainder_compact f hf hK hconv
  let R (n : ℕ) (ω : Ω) := vectorTaylorSum f (fun j => X (uniformItoTime T n j) ω) (n + 1)
  have hRm (n : ℕ) : StronglyMeasurable (R n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro j _
    exact (vectorTaylorRemainder_continuous f hf).comp_stronglyMeasurable ((hXm _).prodMk (hXm _))
  have hRbd (n : ℕ) : ∀ᵐ ω ∂P, ‖R n ω‖ ≤ C * Q n ω := by
    filter_upwards [hXK] with ω hω
    let x (j : ℕ) := X (uniformItoTime T n j) ω
    rw [hQ]
    change ‖∑ j ∈ Finset.range (n + 1), vectorTaylorRemainder f (x j) (x (j + 1))‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact (hbound (x j) (hω _ (uniformItoTime_le _ _ _ hj'.le))
      (x (j + 1)) (hω _ (uniformItoTime_le _ _ _ hj'))).trans
      (mul_le_mul_of_nonneg_left (finite_vector_norm_sq_le (x (j + 1) - x j)) hC)
  have hR_sq (n : ℕ) : ∀ᵐ ω ∂P, R n ω ^ 2 ≤ C ^ 2 * Q n ω ^ 2 := by
    filter_upwards [hRbd n] with ω hω
    calc
      R n ω ^ 2 = ‖R n ω‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (C * Q n ω) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
      _ = _ := mul_pow _ _ _
  have hRi (n : ℕ) : Integrable (fun ω => R n ω ^ 2) P := by
    apply ((hQi n).const_mul (C ^ 2)).mono' ((hRm n).pow 2).aestronglyMeasurable
    filter_upwards [hR_sq n] with ω hω
    change ‖R n ω ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  refine tendsto_setIntegral_zero_of_inMeasure_of_secondMomentBound
    (fun n => (hRm n).aestronglyMeasurable) hRi (C := C ^ 2 * D) (by positivity) ?_ hlim A
  intro n
  refine (integral_mono_ae (hRi n) ((hQi n).const_mul (C ^ 2)) (hR_sq n)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hQD n) (sq_nonneg _)

end LaguerrePolyaEvolutions
