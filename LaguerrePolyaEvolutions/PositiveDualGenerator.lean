module

public import LaguerrePolyaEvolutions.PositiveDual

/-! The positive dual generator (32), its potential, and the conservative
Markov kernels of Lemma 3.1 in arXiv:2611.08073v1. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft
open scoped BigOperators NNReal ENNReal

namespace LaguerrePolyaEvolutions

/-- `G⁽θ⁾ₙ` on supplied first derivatives and diagonal second derivatives.
Independent Brownian coordinates give no mixed second-derivative terms. -/
def positiveDualGenerator {n : ℕ} (θ : ℝ) (s : Fin n → ℝ)
    (first diagonalSecond : Fin n → ℂ) : ℂ :=
  ∑ i, ((((s i) ^ 2 / 2 : ℝ) : ℂ) * diagonalSecond i +
    (glFiniteDrift θ s i : ℂ) * first i)

lemma positiveDualGenerator_eq {n : ℕ} (θ : ℝ) (s : Fin n → ℝ)
    (first diagonalSecond : Fin n → ℂ) :
    positiveDualGenerator θ s first diagonalSecond =
      ∑ i, ((((s i) ^ 2 / 2 : ℝ) : ℂ) * diagonalSecond i +
        ((θ / 2 * s i + ∑ j ∈ Finset.univ.erase i,
          s i * s j / (s i - s j) : ℝ) : ℂ) * first i) := by
  simp only [positiveDualGenerator, positiveDual_drift_eq]

/-- The real Feynman–Kac potential `C₊ = −κ Σ sᵢ/2`.
The paper uses `κ = 0` or `κ = 1`; its bound holds for every nonnegative `κ`. -/
def positiveDualPotential {n : ℕ} (κ : ℝ) (s : Fin n → ℝ) : ℝ :=
  -κ / 2 * ∑ i, s i

lemma positiveDualPotential_eq_sum {n : ℕ} (κ : ℝ) (s : Fin n → ℝ) :
    positiveDualPotential κ s = ∑ i, -κ / 2 * s i := by
  simp only [positiveDualPotential, Finset.mul_sum]

@[fun_prop] lemma continuous_positiveDualPotential {n : ℕ} (κ : ℝ) :
    Continuous (positiveDualPotential (n := n) κ) := by
  unfold positiveDualPotential
  fun_prop

lemma positiveDualPotential_nonpos {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) : positiveDualPotential κ s ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (by norm_num))
    (Finset.sum_nonneg fun i _ => hs i)

/-- The generator plus multiplication by the potential, on complex test jets. -/
def positiveDualFeynmanKacOperator {n : ℕ} (θ κ : ℝ) (s : Fin n → ℝ)
    (value : ℂ) (first diagonalSecond : Fin n → ℂ) : ℂ :=
  positiveDualGenerator θ s first diagonalSecond + (positiveDualPotential κ s : ℂ) * value

/-- The multiplier in the independent-dual expectation (41). -/
def positiveDualWeight {n : ℕ} (κ : ℝ) (p : Path (Fin n → ℝ)) (t : Time) : ℝ :=
  Real.exp (timeIntegral (fun r => positiveDualPotential κ (p r)) t)

lemma positiveDualWeight_pos {n : ℕ} (κ : ℝ) (p : Path (Fin n → ℝ)) (t : Time) :
    0 < positiveDualWeight κ p t := Real.exp_pos _

@[simp] lemma positiveDualWeight_zero {n : ℕ} (κ : ℝ) (p : Path (Fin n → ℝ)) :
    positiveDualWeight κ p 0 = 1 := by simp [positiveDualWeight, timeIntegral]

@[simp] lemma positiveDualWeight_kappa_zero {n : ℕ} (p : Path (Fin n → ℝ)) (t : Time) :
    positiveDualWeight 0 p t = 1 := by simp [positiveDualWeight, positiveDualPotential, timeIntegral]

/-- Continuity holds jointly in the path (compact-open topology) and time. -/
@[fun_prop] lemma continuous_positiveDualWeight {n : ℕ} (κ : ℝ) :
    Continuous (fun q : Path (Fin n → ℝ) × Time => positiveDualWeight κ q.1 q.2) :=
  Real.continuous_exp.comp (continuous_path_timeIntegral (continuous_positiveDualPotential κ))

lemma positiveDualWeight_adapted {n : ℕ} (κ : ℝ) (t : Time) :
    Measurable[pathFiltration t] (fun p : Path (Fin n → ℝ) => positiveDualWeight κ p t) :=
  Real.continuous_exp.measurable.comp
    (pathFiltration_measurable_timeIntegral (continuous_positiveDualPotential κ) t)

lemma positiveDualWeight_le_one {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (p : Path (Fin n → ℝ)) (hp : ∀ t i, 0 ≤ p t i) (t : Time) :
    positiveDualWeight κ p t ≤ 1 := by
  rw [positiveDualWeight, Real.exp_le_one_iff, timeIntegral,
    intervalIntegral.integral_of_le t.coe_nonneg]
  exact integral_nonpos_of_ae (Filter.Eventually.of_forall fun r =>
    positiveDualPotential_nonpos hκ (p r.toNNReal) (hp r.toNNReal))

lemma positiveDualLaw_weight_le_one {n : ℕ} (θ : ℝ) (s : StrictPositiveIncreasing n)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᵐ p ∂(positiveDualLaw θ s : Measure (Path (Fin n → ℝ))),
      ∀ t : Time, positiveDualWeight κ p t ≤ 1 := by
  filter_upwards [positiveDualLaw_strict θ s] with p hp t
  exact positiveDualWeight_le_one hκ p (fun r i => (hp r).2 i |>.le) t

/-- Reversing particle labels identifies the pinned decreasing strict chamber
with the paper's increasing positive chamber. -/
def positiveDualChamberHomeomorph (n : ℕ) : StrictWPlus n ≃ₜ StrictPositiveIncreasing n where
  toFun x := ⟨fun i => x.val.val i.rev,
    (fun _ _ hij => x.property.1 (Fin.rev_strictAnti hij)), fun i => x.property.2 i.rev⟩
  invFun := positiveDualStart
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp only [positiveDualStart, Fin.rev_rev]
  right_inv s := by
    apply Subtype.ext
    funext i
    simp only [positiveDualStart, Fin.rev_rev]
  continuous_toFun :=
    (continuous_pi fun i => (continuous_apply i.rev).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The genuine conservative transition kernel on the increasing strict chamber. -/
def positiveDualKernel (θ : ℝ) (n : ℕ) (t : Time) :
    Kernel (StrictPositiveIncreasing n) (StrictPositiveIncreasing n) :=
  transportKernel (positiveDualChamberHomeomorph n) (glStrictDoobKernel θ n t)

instance positiveDualKernel_isMarkov (θ : ℝ) (n : ℕ) (t : Time) :
    IsMarkovKernel (positiveDualKernel θ n t) :=
  isMarkovKernel_transportKernel _ _

/-- The transition kernels satisfy the exact Chapman–Kolmogorov identity. -/
lemma positiveDualKernel_comp (θ : ℝ) (n : ℕ) (s t : Time) :
    positiveDualKernel θ n t ∘ₖ positiveDualKernel θ n s = positiveDualKernel θ n (s + t) := by
  let e := (positiveDualChamberHomeomorph n).toMeasurableEquiv
  change mapKernelEquiv e e (glStrictDoobKernel θ n t) ∘ₖ
    mapKernelEquiv e e (glStrictDoobKernel θ n s) =
      mapKernelEquiv e e (glStrictDoobKernel θ n (s + t))
  rw [mapKernelEquiv_comp, glStrictDoobKernel_comp]

/-- The same positive dual law carried on paths in its strict chamber. -/
def positiveDualStrictLaw (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    PathLaw (StrictPositiveIncreasing n) :=
  (strictPhysicalPathLaw θ (positiveDualStart s)).map
    (fun p => (⟨positiveDualChamberHomeomorph n,
      (positiveDualChamberHomeomorph n).continuous⟩ :
        C(StrictWPlus n, StrictPositiveIncreasing n)).comp p)

/-- Markov transitions hold relative to the genuine canonical past filtration. -/
lemma positiveDualStrictLaw_isMarkov (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    isMarkovLaw (positiveDualKernel θ n) (positiveDualStrictLaw θ s) :=
  isMarkovLaw_map_homeomorph (positiveDualChamberHomeomorph n)
    (strictPhysicalPathLaw_isMarkov θ (positiveDualStart s))

/-- Forgetting the strict-chamber subtype gives exactly the previously constructed
weak SDE path law, so this Markov lift does not change the process distribution. -/
lemma positiveDualStrictLaw_forget (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    (positiveDualStrictLaw θ s).map
      (fun p => (⟨Subtype.val, continuous_subtype_val⟩ :
        C(StrictPositiveIncreasing n, Fin n → ℝ)).comp p) = positiveDualLaw θ s := by
  rw [positiveDualLaw_eq_strictPhysical]
  apply ProbabilityMeasure.toMeasure_injective
  change (((strictPhysicalPathLaw θ (positiveDualStart s) : Measure (Path (StrictWPlus n))).map
    (fun p => (⟨positiveDualChamberHomeomorph n,
      (positiveDualChamberHomeomorph n).continuous⟩ :
        C(StrictWPlus n, StrictPositiveIncreasing n)).comp p)).map
      (fun p => (⟨Subtype.val, continuous_subtype_val⟩ :
        C(StrictPositiveIncreasing n, Fin n → ℝ)).comp p)) = _
  rw [Measure.map_map (ContinuousMap.continuous_postcomp _).measurable
    (ContinuousMap.continuous_postcomp _).measurable]
  rfl

lemma positiveDualStrictLaw_start (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    startsAt (positiveDualStrictLaw θ s) s := by
  change ∀ᵐ p ∂(strictPhysicalPathLaw θ (positiveDualStart s) :
    Measure (Path (StrictWPlus n))).map
      (fun p => (⟨positiveDualChamberHomeomorph n,
        (positiveDualChamberHomeomorph n).continuous⟩ :
          C(StrictWPlus n, StrictPositiveIncreasing n)).comp p), p 0 = s
  rw [ae_map_iff (ContinuousMap.continuous_postcomp _).measurable.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
  filter_upwards [strictPhysicalPathLaw_start θ (positiveDualStart s)] with p hp
  change positiveDualChamberHomeomorph n (p 0) = s
  rw [hp]
  exact (positiveDualChamberHomeomorph n).apply_symm_apply s

lemma positiveDualStrictLaw_terminal (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) (T : Time) :
    (positiveDualStrictLaw θ s : Measure (Path (StrictPositiveIncreasing n))).map (fun p => p T) =
      positiveDualKernel θ n T s := by
  change (((strictPhysicalPathLaw θ (positiveDualStart s) : Measure (Path (StrictWPlus n))).map
    (fun p => (⟨positiveDualChamberHomeomorph n,
      (positiveDualChamberHomeomorph n).continuous⟩ :
        C(StrictWPlus n, StrictPositiveIncreasing n)).comp p)).map (fun p => p T)) = _
  rw [Measure.map_map (ContinuousMap.measurable_eval T)
    (ContinuousMap.continuous_postcomp _).measurable]
  change (strictPhysicalPathLaw θ (positiveDualStart s) : Measure (Path (StrictWPlus n))).map
    ((positiveDualChamberHomeomorph n) ∘ (fun p => p T)) = _
  rw [← Measure.map_map (positiveDualChamberHomeomorph n).continuous.measurable
    (ContinuousMap.measurable_eval T), strictPhysicalPathLaw_terminal]
  rw [positiveDualKernel, transportKernel,
    Kernel.map_apply _ (positiveDualChamberHomeomorph n).continuous.measurable, Kernel.comap_apply]
  rfl

/-- The first exit used in Lemma 3.1: leave the strict positive chamber or
reach the upper threshold with the largest particle. For an empty exit set the infimum is `∞`. -/
def positiveDualExit {k : ℕ} (p : Path (Fin (k + 1) → ℝ)) (m : ℕ) : WithTop Time :=
  sInf {a | ∃ t : Time, a = (t : WithTop Time) ∧
    (¬ (StrictMono (p t) ∧ ∀ i, 0 < p t i) ∨ (m : ℝ) ≤ p t (Fin.last k))}

lemma positiveDualExit_mono {k : ℕ} (p : Path (Fin (k + 1) → ℝ)) :
    Monotone (positiveDualExit p) := by
  intro m n hmn
  apply sInf_le_sInf
  rintro _ ⟨t, rfl, hb⟩
  exact ⟨t, rfl, hb.imp id (le_trans (Nat.cast_le.mpr hmn))⟩

/-- The finite-threshold exit sequence exhausts all finite time almost surely.
This states the pathwise exhaustion; it does not assert a new stopped Itô rule. -/
lemma positiveDualExit_exhaustion (θ : ℝ) (k : ℕ) (s : StrictPositiveIncreasing (k + 1)) :
    ∀ᵐ p ∂(positiveDualLaw θ s : Measure (Path (Fin (k + 1) → ℝ))),
      Monotone (positiveDualExit p) ∧ iSup (positiveDualExit p) = ⊤ := by
  have hthreshold : ∀ᵐ p ∂(positiveDualLaw θ s : Measure (Path (Fin (k + 1) → ℝ))),
      ∀ T : Time, ∃ m : ℕ, ∀ t ≤ T,
        (StrictMono (p t) ∧ ∀ i, 0 < p t i) ∧ p t (Fin.last k) < (m : ℝ) := by
    filter_upwards [positiveDualLaw_compact_nonexit θ s] with p hp T
    obtain ⟨K, hK, hc, ht⟩ := hp T
    obtain ⟨C, hC⟩ := hK.bddAbove_image (continuous_apply (Fin.last k)).continuousOn
    obtain ⟨m, hm⟩ := exists_nat_gt C
    exact ⟨m, fun t h => ⟨hc (ht t h), (hC (mem_image_of_mem _ (ht t h))).trans_lt hm⟩⟩
  filter_upwards [hthreshold] with p hp
  refine ⟨positiveDualExit_mono p, ?_⟩
  by_contra h
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp h
  obtain ⟨m, hm⟩ := hp (T + 1)
  have hlow : ((T + 1 : Time) : WithTop Time) ≤ positiveDualExit p m := by
    apply le_sInf
    rintro _ ⟨t, rfl, hb⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! hn
    exact hb.elim (fun hbad => hbad (hm t hn.le).1)
      (fun hbad => hbad.not_gt (hm t hn.le).2)
  have hsup := le_iSup (positiveDualExit p) m
  rw [← hT] at hsup
  exact (not_le_of_gt (lt_add_of_pos_right T zero_lt_one))
    (WithTop.coe_le_coe.mp (hlow.trans hsup))

end LaguerrePolyaEvolutions
