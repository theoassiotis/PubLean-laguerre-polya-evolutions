import ISDE.Dynamics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Deterministic estimates underlying Proposition 2.33 of arXiv:2408.00717v2. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace ISDE

/-- Monotonicity and the trace bound control each particle at its one-based rank. -/
theorem rank_mul_particle_le_gamma (a : OmegaPlus) (i : ℕ) :
    ((i : ℝ) + 1) * (particles a).val i ≤ (gamma a : ℝ) := by
  calc
    ((i : ℝ) + 1) * (particles a).val i =
        ∑ _ ∈ range (i + 1), (particles a).val i := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ j ∈ range (i + 1), (particles a).val j := by
      exact sum_le_sum fun j hj =>
        (particles a).property.1 (Nat.le_of_lt_succ (mem_range.mp hj))
    _ ≤ (gamma a : ℝ) := a.property (i + 1)

/-- The square-summable tail is uniformly small on sets of bounded trace. -/
theorem tsum_particle_sq_tail_le (a : OmegaPlus) (k : ℕ) {M : ℝ}
    (ha : (gamma a : ℝ) ≤ M) :
    (∑' i : ℕ, (particles a).val (i + k) ^ 2) ≤ M ^ 2 / ((k : ℝ) + 1) := by
  let x := (particles a).val
  let B := M / ((k : ℝ) + 1)
  have hM : 0 ≤ M := (gamma a).property.trans ha
  have hB : 0 ≤ B := div_nonneg hM (by positivity)
  have hshift : Summable (fun i : ℕ => x (i + k)) :=
    (summable_nat_add_iff k).2 (summable_particles a)
  have hx (i : ℕ) : 0 ≤ x (i + k) := (particles a).property.2 _
  have hbound (i : ℕ) : x (i + k) ≤ B := by
    apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
    rw [mul_comm]
    calc
      ((k : ℝ) + 1) * x (i + k) ≤ (((i + k : ℕ) : ℝ) + 1) * x (i + k) := by
        gcongr <;> first | exact hx i | exact Nat.le_add_left k i
      _ ≤ (gamma a : ℝ) := rank_mul_particle_le_gamma a _
      _ ≤ M := ha
  have hcomp (i : ℕ) : x (i + k) ^ 2 ≤ B * x (i + k) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hbound i) (hx i)
  have hcompSum : Summable (fun i : ℕ => B * x (i + k)) := hshift.mul_left B
  have htail : (∑' i : ℕ, x (i + k)) ≤ (gamma a : ℝ) := by
    have hsplit := (summable_particles a).sum_add_tsum_nat_add k
    have hprefix : 0 ≤ ∑ i ∈ range k, x i :=
      sum_nonneg fun i _ => (particles a).property.2 i
    change (∑ i ∈ range k, x i) + (∑' i : ℕ, x (i + k)) = mass (particles a) at hsplit
    linarith [mass_le_gamma a]
  calc
    (∑' i : ℕ, x (i + k) ^ 2) ≤ ∑' i : ℕ, B * x (i + k) :=
      (hcompSum.of_nonneg_of_le (fun _ => sq_nonneg _) hcomp).tsum_le_tsum hcomp hcompSum
    _ = B * ∑' i : ℕ, x (i + k) := tsum_mul_left
    _ ≤ B * M := mul_le_mul_of_nonneg_left (htail.trans ha) hB
    _ = M ^ 2 / ((k : ℝ) + 1) := by unfold B; ring

theorem summable_particle_sq (a : OmegaPlus) :
    Summable (fun i : ℕ => (particles a).val i ^ 2) := by
  refine ((summable_particles a).mul_left (gamma a : ℝ)).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun i => ?_)
  have hi : (particles a).val i ≤ (gamma a : ℝ) :=
    ((summable_particles a).le_tsum i (fun j _ => (particles a).property.2 j)).trans
      (mass_le_gamma a)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right hi ((particles a).property.2 i)

private theorem square_sub_le (x y : ℝ) : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x + y)]

theorem summable_particleSquareDistance (a b : OmegaPlus) :
    Summable (fun i : ℕ => ((particles a).val i - (particles b).val i) ^ 2) :=
  (((summable_particle_sq a).add (summable_particle_sq b)).mul_left 2).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun _ => square_sub_le _ _)

theorem particleSquareDistance_le_sum_add (a b : OmegaPlus) (k : ℕ) {M : ℝ}
    (ha : (gamma a : ℝ) ≤ M) (hb : (gamma b : ℝ) ≤ M) :
    particleSquareDistance a b ≤
      (∑ i ∈ range k, ((particles a).val i - (particles b).val i) ^ 2)
        + 4 * (M ^ 2 / ((k : ℝ) + 1)) := by
  let x := (particles a).val
  let y := (particles b).val
  have hx := (summable_nat_add_iff k).2 (summable_particle_sq a)
  have hy := (summable_nat_add_iff k).2 (summable_particle_sq b)
  have hxy := (summable_nat_add_iff k).2 (summable_particleSquareDistance a b)
  unfold particleSquareDistance
  rw [← (summable_particleSquareDistance a b).sum_add_tsum_nat_add k]
  apply add_le_add_right
  change (∑' i : ℕ, (x (i + k) - y (i + k)) ^ 2) ≤ 4 * (M ^ 2 / ((k : ℝ) + 1))
  calc
    (∑' i : ℕ, (x (i + k) - y (i + k)) ^ 2) ≤
        ∑' i : ℕ, 2 * (x (i + k) ^ 2 + y (i + k) ^ 2) :=
      hxy.tsum_le_tsum (fun _ => square_sub_le _ _) ((hx.add hy).mul_left 2)
    _ = 2 * ((∑' i : ℕ, x (i + k) ^ 2) + (∑' i : ℕ, y (i + k) ^ 2)) := by
      rw [tsum_mul_left, hx.tsum_add hy]
    _ ≤ 4 * (M ^ 2 / ((k : ℝ) + 1)) := by
      linarith [tsum_particle_sq_tail_le a k ha, tsum_particle_sq_tail_le b k hb]

theorem particleSquareDistance_nonneg (a b : OmegaPlus) :
    0 ≤ particleSquareDistance a b := tsum_nonneg fun _ => sq_nonneg _

private def particleCoordinate (i : ℕ) : C(OmegaPlus, ℝ) :=
  ⟨fun a => (particles a).val i,
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)⟩

private theorem finiteSquareDistance_tendstoUniformlyOn {p : ℕ → Path OmegaPlus}
    {q : Path OmegaPlus} (hp : Tendsto p atTop (𝓝 q)) {K : Set Time} (hK : IsCompact K)
    (k : ℕ) :
    TendstoUniformlyOn
      (fun n t => ∑ i ∈ range k, ((particles (p n t)).val i - (particles (q t)).val i) ^ 2)
      (fun _ => 0) atTop K := by
  have hcoord (i : ℕ) : Tendsto (fun n =>
      ((particleCoordinate i).comp (p n) - (particleCoordinate i).comp q) ^ 2)
      atTop (𝓝 (0 : Path ℝ)) := by
    have h := ((ContinuousMap.continuous_postcomp (particleCoordinate i)).tendsto q).comp hp
    have hc : Tendsto (fun _ : ℕ => (particleCoordinate i).comp q) atTop
        (𝓝 ((particleCoordinate i).comp q)) := tendsto_const_nhds
    simpa using (h.sub hc).pow 2
  have hsum : Tendsto (fun n =>
      ∑ i ∈ range k, ((particleCoordinate i).comp (p n) - (particleCoordinate i).comp q) ^ 2)
      atTop (𝓝 (0 : Path ℝ)) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (s := range k) (fun i _ => hcoord i)
  have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hsum) K hK
  change TendstoUniformlyOn _ (fun _ => (0 : ℝ)) atTop K at hu
  simpa [particleCoordinate, ContinuousMap.sum_apply] using hu

/-- Locally uniform convergence in the enhanced state controls the square distance
uniformly on compact sets of times. This is the deterministic step of Proposition 2.33. -/
theorem particleSquareDistance_tendstoUniformlyOn {p : ℕ → Path OmegaPlus}
    {q : Path OmegaPlus} (hp : Tendsto p atTop (𝓝 q)) {K : Set Time} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n t => particleSquareDistance (p n t) (q t))
      (fun _ => 0) atTop K := by
  let Γ : C(OmegaPlus, ℝ) :=
    ⟨fun a => (gamma a : ℝ), continuous_subtype_val.comp continuous_gamma⟩
  have hΓ := ((ContinuousMap.continuous_postcomp Γ).tendsto q).comp hp
  have hΓu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hΓ) K hK
  obtain ⟨B, hB⟩ := hK.bddAbove_image (Γ.comp q).continuous.continuousOn
  let M := B + 1
  have hq (t : Time) (ht : t ∈ K) : (gamma (q t) : ℝ) ≤ B :=
    hB (mem_image_of_mem (Γ.comp q) ht)
  have hbound : ∀ᶠ n in atTop, ∀ t ∈ K, (gamma (p n t) : ℝ) ≤ M := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hΓu 1 one_pos] with n hn t ht
    have h := hn t ht
    change dist ((gamma (q t) : ℝ)) (gamma (p n t) : ℝ) < 1 at h
    rw [Real.dist_eq, abs_lt] at h
    dsimp [M]
    linarith [hq t ht, h.1]
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have htail : Tendsto (fun k : ℕ => 4 * (M ^ 2 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M ^ 2)).const_mul 4)
  obtain ⟨k, hk⟩ := (htail.eventually_lt_const (by linarith : 0 < ε / 2)).exists
  have hprefix := Metric.tendstoUniformlyOn_iff.mp
    (finiteSquareDistance_tendstoUniformlyOn hp hK k) (ε / 2) (by linarith)
  filter_upwards [hbound, hprefix] with n hn hpre t ht
  have hdist := particleSquareDistance_le_sum_add (p n t) (q t) k (hn t ht)
    (le_trans (hq t ht) (by dsimp [M]; linarith))
  have h := hpre t ht
  simp only [dist_zero_left, Real.norm_eq_abs] at h ⊢
  rw [abs_of_nonneg (particleSquareDistance_nonneg _ _)]
  linarith [le_abs_self (∑ i ∈ range k, ((particles (p n t)).val i - (particles (q t)).val i) ^ 2)]

private theorem isCompact_time_Icc (T : Time) : IsCompact (Icc 0 T) := by
  convert isCompact_closedBall (0 : Time) (T : ℝ) using 1
  ext t
  rw [Set.mem_Icc, Metric.mem_closedBall, and_iff_right (show (0 : Time) ≤ t from bot_le)]
  have hd : dist t 0 = (t : ℝ) := by
    change dist (t : ℝ) (0 : ℝ) = (t : ℝ)
    rw [Real.dist_eq, sub_zero]
    exact abs_of_nonneg (show 0 ≤ (t : ℝ) from t.property)
  rw [hd]
  rfl

/-- The deterministic implication used in (12), in the form consumed by
`HasL2Coupling`. It holds for every time horizon for the same convergent sequence. -/
theorem tendsto_sup_particleSquareDistance {p : ℕ → Path OmegaPlus} {q : Path OmegaPlus}
    (hp : Tendsto p atTop (𝓝 q)) (T : Time) :
    Tendsto (fun n => sSup ((fun t => particleSquareDistance (p n t) (q t)) '' Icc 0 T))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := Metric.tendstoUniformlyOn_iff.mp
    (particleSquareDistance_tendstoUniformlyOn hp (isCompact_time_Icc T))
    (ε / 2) (by linarith)
  filter_upwards [hu] with n hn
  let S := (fun t => particleSquareDistance (p n t) (q t)) '' Icc 0 T
  have hzero : particleSquareDistance (p n 0) (q 0) ∈ S :=
    mem_image_of_mem _ ⟨le_rfl, bot_le⟩
  have hupper : ∀ x ∈ S, x ≤ ε / 2 := by
    rintro x ⟨t, ht, rfl⟩
    have h := hn t ht
    simp only [dist_zero_left, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h.le
  have hs : sSup S ≤ ε / 2 := csSup_le ⟨_, hzero⟩ hupper
  have hnonneg : 0 ≤ sSup S :=
    (particleSquareDistance_nonneg _ _).trans (le_csSup ⟨ε / 2, hupper⟩ hzero)
  change dist (sSup S) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- A single almost surely convergent coupling of enhanced paths has the
square-distance property of (12), with the same law and full-probability event. -/
theorem hasL2Coupling_of_path_tendsto
    {ν : ℕ → ProbabilityMeasure (Path OmegaPlus)} {μ : ProbabilityMeasure (Path OmegaPlus)}
    (c : ProbabilityMeasure ((ℕ → Path OmegaPlus) × Path OmegaPlus))
    (hν : ∀ n, c.map (fun p => p.1 n) = ν n) (hμ : c.map Prod.snd = μ)
    (hc : ∀ᵐ p ∂(c : Measure ((ℕ → Path OmegaPlus) × Path OmegaPlus)),
      Tendsto p.1 atTop (𝓝 p.2)) :
    HasL2Coupling ν μ :=
  ⟨c, hν, hμ, hc.mono fun _ hp T => tendsto_sup_particleSquareDistance hp T⟩

end ISDE
