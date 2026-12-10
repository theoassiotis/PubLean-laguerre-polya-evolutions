import ISDE.Intertwiners.OrbitalLinks
import ISDE.Probability.SkorokhodCoupling
import ISDE.Probability.PolishPath
import OrbitalBetaRandomEntire.StateAdapter
import OV.Majorant
import OV.ParameterFunctions

/-! The cubic coupling in Proposition 2.34 and Theorem 5.3 of
arXiv:2408.00717v2, on the full signed orbital boundary. -/

open Filter Finset MeasureTheory Set
open scoped Topology NNReal

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The literal sum of the two signed cubic discrepancies in Theorem 5.3. -/
noncomputable def orbitalCubicDistance (a b : Omega) : ℝ :=
  (∑' i, |a.alphaPlus i - b.alphaPlus i| ^ 3) +
  ∑' i, |a.alphaMinus i - b.alphaMinus i| ^ 3

private theorem alphaPlus_rank_sq_le (a : Omega) (i : ℕ) :
    ((i : ℝ) + 1) * a.alphaPlus i ^ 2 ≤ a.delta :=
  (OrbitalBetaRandomEntire.toParameters a).pos_rank_sq_le i

private theorem alphaMinus_rank_sq_le (a : Omega) (i : ℕ) :
    ((i : ℝ) + 1) * a.alphaMinus i ^ 2 ≤ a.delta :=
  (OrbitalBetaRandomEntire.toParameters a).neg_rank_sq_le i

private theorem abs_sub_cube_le_rank_bound {x y M : ℝ} (hM : 0 ≤ M) {i : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxs : ((i : ℝ) + 1) * x ^ 2 ≤ M)
    (hys : ((i : ℝ) + 1) * y ^ 2 ≤ M) :
    |x - y| ^ 3 ≤ M ^ (3 / 2 : ℝ) / ((i : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  apply OV.cube_le_rank_majorant hM i
  by_cases hxy : y ≤ x
  · have hb := pow_le_pow_left₀ (sub_nonneg.mpr hxy) (sub_le_self x hy) 2
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans hxs
  · have hb := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hxy)) (sub_le_self y hx) 2
    rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans hys

private theorem summable_cubic_rank_bound (M : ℝ) :
    Summable (fun i : ℕ => M ^ (3 / 2 : ℝ) / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
  have hs := ((Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)).mul_left
    (M ^ (3 / 2 : ℝ))
  have he (i : ℕ) : |(i : ℝ) + 1| = (i : ℝ) + 1 := abs_of_nonneg (by positivity)
  simpa only [he, mul_one_div] using hs

private theorem summable_orbital_cubic_difference
    (coord : Omega → ℕ → ℝ) (h₀ : ∀ a i, 0 ≤ coord a i)
    (hδ : ∀ (a : Omega) (i : ℕ), ((i : ℝ) + 1) * coord a i ^ 2 ≤ a.delta) (a b : Omega) :
    Summable (fun i => |coord a i - coord b i| ^ 3) := by
  let M := max a.delta b.delta
  have hM : 0 ≤ M := (omega_delta_nonneg a).trans (le_max_left _ _)
  apply Summable.of_nonneg_of_le (fun _ => pow_nonneg (abs_nonneg _) _) _ (summable_cubic_rank_bound M)
  intro i
  exact abs_sub_cube_le_rank_bound hM (h₀ a i) (h₀ b i)
    ((hδ a i).trans (le_max_left _ _)) ((hδ b i).trans (le_max_right _ _))

theorem summable_orbital_alphaPlus_cubic_difference (a b : Omega) :
    Summable (fun i => |a.alphaPlus i - b.alphaPlus i| ^ 3) :=
  summable_orbital_cubic_difference Omega.alphaPlus Omega.plus_nonneg alphaPlus_rank_sq_le a b

theorem summable_orbital_alphaMinus_cubic_difference (a b : Omega) :
    Summable (fun i => |a.alphaMinus i - b.alphaMinus i| ^ 3) :=
  summable_orbital_cubic_difference Omega.alphaMinus Omega.minus_nonneg alphaMinus_rank_sq_le a b

@[simp] theorem orbitalCubicDistance_self (a : Omega) : orbitalCubicDistance a a = 0 := by
  simp [orbitalCubicDistance]

theorem orbitalCubicDistance_nonneg (a b : Omega) : 0 ≤ orbitalCubicDistance a b :=
  add_nonneg (tsum_nonneg fun _ => pow_nonneg (abs_nonneg _) _)
    (tsum_nonneg fun _ => pow_nonneg (abs_nonneg _) _)

private theorem continuous_orbital_cubic_tsum
    (coord : Omega → ℕ → ℝ) (h₀ : ∀ a i, 0 ≤ coord a i)
    (hδ : ∀ (a : Omega) (i : ℕ), ((i : ℝ) + 1) * coord a i ^ 2 ≤ a.delta)
    (hc : ∀ i, Continuous (fun a => coord a i)) :
    Continuous (fun ab : Omega × Omega => ∑' i, |coord ab.1 i - coord ab.2 i| ^ 3) := by
  refine continuous_iff_continuousAt.mpr fun ab => ?_
  let M := max ab.1.delta ab.2.delta + 1
  have hM₁ : ab.1.delta < M := (le_max_left _ _).trans_lt (lt_add_one _)
  have hM₂ : ab.2.delta < M := (le_max_right _ _).trans_lt (lt_add_one _)
  have hM₀ : 0 ≤ M := (omega_delta_nonneg ab.1).trans hM₁.le
  have hNear₁ : ∀ᶠ q : Omega × Omega in 𝓝 ab, q.1.delta < M :=
    (continuous_delta.comp continuous_fst).continuousAt.eventually (Iio_mem_nhds hM₁)
  have hNear₂ : ∀ᶠ q : Omega × Omega in 𝓝 ab, q.2.delta < M :=
    (continuous_delta.comp continuous_snd).continuousAt.eventually (Iio_mem_nhds hM₂)
  apply tendsto_tsum_of_dominated_convergence (summable_cubic_rank_bound M)
  · intro i
    exact ((((hc i).comp continuous_fst).sub ((hc i).comp continuous_snd)).abs.pow 3).continuousAt
  · filter_upwards [hNear₁, hNear₂] with q hq₁ hq₂ i
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact abs_sub_cube_le_rank_bound hM₀ (h₀ q.1 i) (h₀ q.2 i)
      ((hδ q.1 i).trans hq₁.le) ((hδ q.2 i).trans hq₂.le)

/-- The signed cubic discrepancy is continuous in the delta topology,
even when squared particle mass is lost into the Gaussian coordinate. -/
theorem continuous_orbitalCubicDistance :
    Continuous (fun ab : Omega × Omega => orbitalCubicDistance ab.1 ab.2) :=
  (continuous_orbital_cubic_tsum Omega.alphaPlus Omega.plus_nonneg
    alphaPlus_rank_sq_le continuous_alphaPlus_eval).add
  (continuous_orbital_cubic_tsum Omega.alphaMinus Omega.minus_nonneg
    alphaMinus_rank_sq_le continuous_alphaMinus_eval)

theorem orbitalCubicDistance_tendstoUniformlyOn {p : ℕ → Path Omega} {q : Path Omega}
    (hp : Tendsto p atTop (𝓝 q)) {K : Set Time} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n t => orbitalCubicDistance (p n t) (q t)) (fun _ => 0) atTop K := by
  let v (u : Path Omega) : Path ℝ :=
    ⟨fun t => orbitalCubicDistance (u t) (q t),
      continuous_orbitalCubicDistance.comp (u.continuous.prodMk q.continuous)⟩
  have hv : Continuous v := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_orbitalCubicDistance.comp
      (continuous_eval.prodMk (q.continuous.comp continuous_snd))
  have he : v q = 0 := by
    ext t
    simp [v]
  have h := (hv.tendsto q).comp hp
  rw [he] at h
  exact (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h) K hK

/-- Proposition 2.34 on the full signed state. The same sequence works
for every compact time horizon. -/
theorem tendsto_sup_orbitalCubicDistance {p : ℕ → Path Omega} {q : Path Omega}
    (hp : Tendsto p atTop (𝓝 q)) (T : Time) :
    Tendsto (fun n => sSup ((fun t => orbitalCubicDistance (p n t) (q t)) '' Icc 0 T))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu := Metric.tendstoUniformlyOn_iff.mp
    (orbitalCubicDistance_tendstoUniformlyOn hp (K := Icc 0 T) isCompact_Icc)
    (ε / 2) (by positivity)
  filter_upwards [hu] with n hn
  let S := (fun t => orbitalCubicDistance (p n t) (q t)) '' Icc 0 T
  have hz : orbitalCubicDistance (p n 0) (q 0) ∈ S :=
    mem_image_of_mem _ ⟨le_rfl, bot_le⟩
  have hUpper : ∀ x ∈ S, x ≤ ε / 2 := by
    rintro x ⟨t, ht, rfl⟩
    have h := hn t ht
    simp only [dist_zero_left, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h.le
  have hs : sSup S ≤ ε / 2 := csSup_le ⟨_, hz⟩ hUpper
  have hnonneg : 0 ≤ sSup S :=
    (orbitalCubicDistance_nonneg _ _).trans (le_csSup ⟨ε / 2, hUpper⟩ hz)
  change dist (sSup S) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- The Skorokhod coupling on the signed continuous-path space supplies
the literal almost-sure cubic approximation in Theorem 5.3. -/
theorem exists_coupling_orbitalCubicDistance_of_weak_tendsto
    (ν : ℕ → ProbabilityMeasure (Path Omega)) (μ : ProbabilityMeasure (Path Omega))
    (hWeak : Tendsto ν atTop (𝓝 μ)) :
    ∃ c : ProbabilityMeasure ((ℕ → Path Omega) × Path Omega),
      (∀ n, c.map (fun p => p.1 n) = ν n) ∧ c.map Prod.snd = μ ∧
      ∀ᵐ p ∂c.toMeasure, ∀ T : Time,
        Tendsto (fun n => sSup ((fun t => orbitalCubicDistance (p.1 n t) (p.2 t)) '' Icc 0 T))
          atTop (𝓝 0) := by
  let _ := polishSpace_path Omega
  obtain ⟨c, hν, hμ, hc⟩ := Skorokhod.exists_coupling_of_weak_tendsto ν μ hWeak
  exact ⟨c, hν, hμ, hc.mono fun _ hp T => tendsto_sup_orbitalCubicDistance hp T⟩

end ISDE
