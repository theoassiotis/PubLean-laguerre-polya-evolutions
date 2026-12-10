module

public import GLNSpde.Draft.Statements
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Explicit external input for Assiotis–Li, arXiv:2611.08073v1,
Lemma 3.2, equations (36)–(40). The diffusion-law existence statement below
is a named proposition, not a theorem or an axiom. The potential in (35)
is included for the independent-dual expectation in (42). -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GLNSpde.Draft
open scoped BigOperators NNReal ENNReal

namespace LaguerrePolyaEvolutions

/-- The chamber with exactly `ℓ` negative coordinates, in increasing order.
`ℓ = 0` and `ℓ = n` allow the negative and positive blocks to be empty.
Using `Fin (n+1)` makes `0 ≤ ℓ ≤ n` part of the index type. -/
def signedDualChamber {n : ℕ} (ℓ : Fin (n + 1)) : Set (Fin n → ℝ) :=
  {u | StrictMono u ∧
    (∀ i, i.val < ℓ.val → u i < 0) ∧ (∀ i, ℓ.val ≤ i.val → 0 < u i)}

lemma signedDualChamber_zero_iff {n : ℕ} (u : Fin n → ℝ) :
    u ∈ signedDualChamber (0 : Fin (n + 1)) ↔ StrictMono u ∧ ∀ i, 0 < u i := by
  simp [signedDualChamber]

lemma signedDualChamber_last_iff {n : ℕ} (u : Fin n → ℝ) :
    u ∈ signedDualChamber (Fin.last n) ↔ StrictMono u ∧ ∀ i, u i < 0 := by
  simp [signedDualChamber, Fin.is_lt, not_le_of_gt (Fin.is_lt _)]

lemma signedDualChamber_ne_zero {n : ℕ} {ℓ : Fin (n + 1)} {u : Fin n → ℝ}
    (hu : u ∈ signedDualChamber ℓ) (i : Fin n) : u i ≠ 0 := by
  rcases lt_or_ge i.val ℓ.val with hi | hi
  · exact (hu.2.1 i hi).ne
  · exact (hu.2.2 i hi).ne'

lemma signedDualChamber_negative_iff {n : ℕ} {ℓ : Fin (n + 1)} {u : Fin n → ℝ}
    (hu : u ∈ signedDualChamber ℓ) (i : Fin n) : u i < 0 ↔ i.val < ℓ.val := by
  constructor
  · intro hi
    by_contra hn
    exact (hu.2.2 i (le_of_not_gt hn)).not_gt hi
  · exact hu.2.1 i

lemma isOpen_signedDualChamber {n : ℕ} (ℓ : Fin (n + 1)) :
    IsOpen (signedDualChamber ℓ) := by
  have hmono : IsOpen {u : Fin n → ℝ | StrictMono u} := by
    change IsOpen {u : Fin n → ℝ | ∀ i j, i < j → u i < u j}
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite (fun i : Fin n =>
        isOpen_iInter_of_finite (fun j : Fin n =>
          isOpen_iInter_of_finite (fun _ : i < j =>
            isOpen_lt (continuous_apply i) (continuous_apply j))))
  have hneg : IsOpen {u : Fin n → ℝ | ∀ i, i.val < ℓ.val → u i < 0} := by
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite (fun i : Fin n =>
        isOpen_iInter_of_finite (fun _ : i.val < ℓ.val =>
          isOpen_lt (continuous_apply i) continuous_const))
  have hpos : IsOpen {u : Fin n → ℝ | ∀ i, ℓ.val ≤ i.val → 0 < u i} := by
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite (fun i : Fin n =>
        isOpen_iInter_of_finite (fun _ : ℓ.val ≤ i.val =>
          isOpen_lt continuous_const (continuous_apply i)))
  exact hmono.inter (hneg.inter hpos)

/-- Independent standard Brownian drivers have coefficient `√2 uᵢ`. -/
def signedDualDiffusion {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt 2 * u i

/-- The signed dual's drift, with the factor two in the interaction. -/
def signedDualDrift {n : ℕ} (a : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  -2 * a * u i + 2 * ∑ j ∈ Finset.univ.erase i, u i * u j / (u i - u j)

lemma signedDualDrift_eq_glFiniteDrift {n : ℕ} (a : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    signedDualDrift a u i = 2 * glFiniteDrift (-2 * a) u i := by
  simp only [signedDualDrift, glFiniteDrift, finiteInteraction, add_zero]
  ring

lemma signedDualDiffusion_sq_half {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    (signedDualDiffusion u i) ^ 2 / 2 = (u i) ^ 2 := by
  unfold signedDualDiffusion
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The complex potential `C_HP` in (35), used in (42). -/
def signedDualPotential {n : ℕ} (b : ℝ) (u : Fin n → ℝ) : ℂ :=
  2 * Complex.I * (b : ℂ) * (∑ i, u i : ℝ) - (∑ i, (u i) ^ 2 : ℝ)

lemma signedDualPotential_eq_sum {n : ℕ} (b : ℝ) (u : Fin n → ℝ) :
    signedDualPotential b u =
      ∑ i, (2 * Complex.I * (b : ℂ) * (u i : ℂ) - (u i : ℂ) ^ 2) := by
  simp only [signedDualPotential, Complex.ofReal_sum, Complex.ofReal_pow,
    Finset.mul_sum, Finset.sum_sub_distrib]

lemma signedDualPotential_re {n : ℕ} (b : ℝ) (u : Fin n → ℝ) :
    (signedDualPotential b u).re = - ∑ i, (u i) ^ 2 := by
  simp only [signedDualPotential, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  norm_num

lemma signedDualPotential_re_nonpos {n : ℕ} (b : ℝ) (u : Fin n → ℝ) :
    (signedDualPotential b u).re ≤ 0 := by
  rw [signedDualPotential_re]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma norm_exp_signedDualPotential_le_one {n : ℕ} (b : ℝ) (u : Fin n → ℝ) :
    ‖Complex.exp (signedDualPotential b u)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  exact Real.exp_le_one_iff.mpr (signedDualPotential_re_nonpos b u)

@[fun_prop] lemma continuous_signedDualPotential {n : ℕ} (b : ℝ) :
    Continuous (signedDualPotential (n := n) b) := by
  unfold signedDualPotential
  fun_prop

/-- The Feynman–Kac multiplier appearing in the independent-dual expectation (42). -/
def signedDualWeight {n : ℕ} (b : ℝ) (p : Path (Fin n → ℝ)) (t : Time) : ℂ :=
  Complex.exp (timeIntegral (fun r => signedDualPotential b (p r)) t)

lemma norm_signedDualWeight_le_one {n : ℕ} (b : ℝ) (p : Path (Fin n → ℝ)) (t : Time) :
    ‖signedDualWeight b p t‖ ≤ 1 := by
  have hc : Continuous (fun r : ℝ => signedDualPotential b (p r.toNNReal)) :=
    (continuous_signedDualPotential b).comp (p.continuous.comp continuous_real_toNNReal)
  have hr : (timeIntegral (fun r => signedDualPotential b (p r)) t).re =
      ∫ r in (0 : ℝ)..(t : ℝ), (signedDualPotential b (p r.toNNReal)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)).symm
  rw [signedDualWeight, Complex.norm_exp, Real.exp_le_one_iff, hr,
    intervalIntegral.integral_of_le t.coe_nonneg]
  exact integral_nonpos_of_ae (Filter.Eventually.of_forall fun r =>
    signedDualPotential_re_nonpos b (p r.toNNReal))

/-- `A⁽ᵃ⁾ₙ` evaluated on first and diagonal second derivatives of a complex test function.
The off-diagonal second derivatives have coefficient zero. -/
def signedDualGenerator {n : ℕ} (a : ℝ) (u : Fin n → ℝ)
    (first diagonalSecond : Fin n → ℂ) : ℂ :=
  ∑ i, (((u i) ^ 2 : ℝ) * diagonalSecond i + (signedDualDrift a u i : ℂ) * first i)

/-- The diffusion and drift give exactly the generator coefficients in (36). -/
lemma signedDualGenerator_eq_diffusion {n : ℕ} (a : ℝ) (u : Fin n → ℝ)
    (first diagonalSecond : Fin n → ℂ) :
    signedDualGenerator a u first diagonalSecond =
      ∑ i, ((((signedDualDiffusion u i) ^ 2 / 2 : ℝ) : ℂ) * diagonalSecond i +
        (signedDualDrift a u i : ℂ) * first i) := by
  simp only [signedDualGenerator, signedDualDiffusion_sq_half]

/-- A conservative weak path law with the exact coefficients of Lemma 3.2.
The all-time support event is simultaneous, rather than separately at each time. -/
structure SignedDualLawSpec {n : ℕ} (a : ℝ) (ℓ : Fin (n + 1)) (u : Fin n → ℝ)
    (μ : PathLaw (Fin n → ℝ)) : Prop where
  start : startsAt μ u
  equation : solvesSDE μ (fun y i => y i) signedDualDiffusion (signedDualDrift a)
  chamber : ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))),
    ∀ t : Time, p t ∈ signedDualChamber ℓ



def signedDualExternalInput : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ℓ : Fin (n + 1)) (a : ℝ) (u : Fin n → ℝ),
    u ∈ signedDualChamber ℓ → ∃ μ : PathLaw (Fin n → ℝ), SignedDualLawSpec a ℓ u μ

/-- The specified law has compact containment in the strict sign chamber on each
finite horizon, the nonexit property required when removing the cutoffs in (42). -/
lemma SignedDualLawSpec.compact_nonexit {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {u : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ u μ) :
    ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))),
      ∀ T : Time, ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ signedDualChamber ℓ ∧
        ∀ t ≤ T, p t ∈ K := by
  filter_upwards [hμ.chamber] with p hp T
  refine ⟨p '' Icc (0 : Time) T, isCompact_Icc.image p.continuous, ?_, ?_⟩
  · rintro x ⟨t, _, rfl⟩
    exact hp t
  · intro t ht
    exact mem_image_of_mem p ⟨bot_le, ht⟩

end LaguerrePolyaEvolutions
