import ISDE.PathConvergence
import ISDE.StateTopology
import OrbitalBeta.Foundations.WeightedTraceLimit

/-! The chart (39) of arXiv:2408.00717v2 in the pinned orbital boundary.
The boundary topology uses the total second moment rather than the Gaussian
variance as its last coordinate. -/

open Filter Finset Set Topology
open scoped BigOperators NNReal

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

theorem continuous_particle_square_sum :
    Continuous (fun a : OmegaPlus => ∑' i, (particles a).val i ^ 2) := by
  let S (a : OmegaPlus) := ∑' i, (particles a).val i ^ 2
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M : ℝ := (gamma a : ℝ) + 1
  have ha : (gamma a : ℝ) ≤ M := by dsimp [M]; linarith
  have hγ : Continuous (fun b : OmegaPlus => (gamma b : ℝ)) :=
    continuous_subtype_val.comp continuous_gamma
  have hM : ∀ᶠ b : OmegaPlus in 𝓝 a, (gamma b : ℝ) < M :=
    (hγ.continuousAt (x := a)).tendsto.eventually
      (gt_mem_nhds (show (gamma a : ℝ) < M by dsimp [M]; linarith))
  have ht : Tendsto (fun k : ℕ => M ^ 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M ^ 2)
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  let P (b : OmegaPlus) := ∑ i ∈ range k, (particles b).val i ^ 2
  have hP : Continuous P :=
    continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_subtype_val).comp continuous_particles).pow 2
  filter_upwards [hM, Metric.tendsto_nhds.mp (hP.continuousAt (x := a))
    (ε / 2) (half_pos hε)] with b hb hpre
  have ha₁ := tsum_particle_sq_tail_le a k ha
  have hb₁ := tsum_particle_sq_tail_le b k hb.le
  have hPa : P a + (∑' i, (particles a).val (i + k) ^ 2) = S a :=
    (summable_particle_sq a).sum_add_tsum_nat_add k
  have hPb : P b + (∑' i, (particles b).val (i + k) ^ 2) = S b :=
    (summable_particle_sq b).sum_add_tsum_nat_add k
  have ha₀ : 0 ≤ ∑' i, (particles a).val (i + k) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hb₀ : 0 ≤ ∑' i, (particles b).val (i + k) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  change dist (S b) (S a) < ε
  rw [Real.dist_eq, abs_lt] at hpre ⊢
  constructor <;> linarith [hpre.1, hpre.2]

/-- The positive state is the point with no negative particles and no
Gaussian variance. Its `gamma1` coordinate is the enhanced trace. -/
noncomputable def orbitalPositive (a : OmegaPlus) : Omega where
  alphaPlus := (particles a).val
  alphaMinus := fun _ => 0
  gamma1 := gamma a
  gamma2 := 0
  plus_nonneg := (particles a).property.2
  minus_nonneg := fun _ => le_rfl
  plus_antitone := (particles a).property.1
  minus_antitone := fun _ _ _ => le_rfl
  plus_sq_summable := summable_particle_sq a
  minus_sq_summable := by simp
  gamma2_nonneg := le_rfl

@[simp] theorem orbitalPositive_alphaPlus (a : OmegaPlus) :
    (orbitalPositive a).alphaPlus = (particles a).val := rfl

@[simp] theorem orbitalPositive_alphaMinus (a : OmegaPlus) :
    (orbitalPositive a).alphaMinus = 0 := rfl

@[simp] theorem orbitalPositive_gamma1 (a : OmegaPlus) :
    (orbitalPositive a).gamma1 = (gamma a : ℝ) := rfl

@[simp] theorem orbitalPositive_gamma2 (a : OmegaPlus) :
    (orbitalPositive a).gamma2 = 0 := rfl

@[simp] theorem orbitalPositive_delta (a : OmegaPlus) :
    (orbitalPositive a).delta = ∑' i, (particles a).val i ^ 2 := by
  simp [orbitalPositive, Omega.delta]

theorem mem_range_orbitalPositive_iff (ω : Omega) :
    ω ∈ Set.range orbitalPositive ↔
      ω.alphaMinus = 0 ∧ ω.gamma2 = 0 ∧
        ∀ n : ℕ, ∑ i ∈ range n, ω.alphaPlus i ≤ ω.gamma1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨rfl, rfl, a.property⟩
  · rintro ⟨hm, h₂, hsum⟩
    have h₁ : 0 ≤ ω.gamma1 := by simpa using hsum 0
    let a : OmegaPlus := ⟨(⟨ω.alphaPlus, ω.plus_antitone, ω.plus_nonneg⟩, ⟨ω.gamma1, h₁⟩), hsum⟩
    exact ⟨a, omega_ext rfl hm.symm rfl h₂.symm⟩

theorem continuous_orbitalPositive : Continuous orbitalPositive := by
  apply continuous_induced_rng.mpr
  have ha : Continuous (fun a : OmegaPlus => (particles a).val) :=
    continuous_subtype_val.comp continuous_particles
  have hγ : Continuous (fun a : OmegaPlus => (gamma a : ℝ)) :=
    continuous_subtype_val.comp continuous_gamma
  simpa only [Function.comp_def, Omega.deltaCoordinates, orbitalPositive_alphaPlus,
    orbitalPositive_alphaMinus, orbitalPositive_gamma1, orbitalPositive_delta] using
    ha.prodMk (continuous_const (y := (0 : ℕ → ℝ)) |>.prodMk
      (hγ.prodMk continuous_particle_square_sum))

theorem isProperMap_orbitalPositive : IsProperMap orbitalPositive := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_orbitalPositive, ?_⟩
  intro K hK
  obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_gamma1.continuousOn
  apply (isCompact_gamma_sublevel M.toNNReal).of_isClosed_subset
    (hK.isClosed.preimage continuous_orbitalPositive)
  intro a ha
  exact (hM (mem_image_of_mem Omega.gamma1 ha)).trans (Real.le_coe_toNNReal M)

theorem isClosedEmbedding_orbitalPositive : IsClosedEmbedding orbitalPositive := by
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨continuous_orbitalPositive, ?_, isProperMap_orbitalPositive.isClosedMap⟩
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (congrArg Omega.alphaPlus h)
  · exact Subtype.ext (congrArg Omega.gamma1 h)

/-- Include a nonnegative descending row into the full descending chamber. -/
def orbitalRow {N : ℕ} (x : WFin N) : Row N := ⟨x.val, x.property.1⟩

theorem continuous_orbitalRow {N : ℕ} : Continuous (orbitalRow : WFin N → Row N) :=
  continuous_subtype_val.subtype_mk _

/-- The embedding (41) followed by the positive chart agrees with the
orbital finite embedding, including its trace and Gaussian coordinates. -/
theorem orbitalPositive_embedUnscaled_eq_rowBoundary (a : Array) (n : ℕ)
    (x : WFin (n + 1)) (hx : a n = orbitalRow x) :
    orbitalPositive (embedUnscaled x) = rowBoundary a n := by
  apply omega_ext
  · funext i
    rw [orbitalPositive_alphaPlus]
    change pad (scaleFiniteRow x) i = alphaPlusAt a n i
    by_cases hi : i < n + 1
    · simp only [pad, alphaPlusAt, dite_eq_left hi, hx, orbitalRow, scaleFiniteRow]
      rw [max_eq_left (x.property.2 _)]
    · simp [pad, alphaPlusAt, hi]
  · funext i
    change 0 = alphaMinusAt a n i
    by_cases hi : i < n + 1
    · simp only [alphaMinusAt, dite_eq_left hi, hx, orbitalRow]
      rw [max_eq_right (neg_nonpos.mpr (x.property.2 _)), zero_div]
    · simp [alphaMinusAt, hi]
  · rw [orbitalPositive_gamma1, gamma_embedUnscaled]
    change _ = gamma1At a n
    rw [gamma1At, hx]
    rfl
  · exact (rowBoundary_gamma2 a n).symm

end ISDE
