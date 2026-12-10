module

public import GLNSpde.Finite.StrictGLSDE

/-! The positive finite dual of Assiotis–Li, arXiv:2611.08073v1,
Lemma 3.1, equation (33). We reverse the pinned strict GL construction's
particle labels to obtain the paper's increasing positive chamber. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open GLNSpde GLNSpde.Draft
open scoped BigOperators NNReal ENNReal

namespace LaguerrePolyaEvolutions

abbrev StrictPositiveIncreasing (n : ℕ) :=
  {s : Fin n → ℝ // StrictMono s ∧ ∀ i, 0 < s i}

def positiveDualStart {n : ℕ} (s : StrictPositiveIncreasing n) : StrictWPlus n := by
  let r : Fin n → ℝ := fun i => s.val i.rev
  have hr : StrictAnti r := fun _ _ hij => s.property.1 (Fin.rev_strictAnti hij)
  exact ⟨⟨r, hr.antitone, fun i => (s.property.2 i.rev).le⟩,
    hr, fun i => s.property.2 i.rev⟩

def positiveDualCoordinates {n : ℕ} : C(WPlus n, Fin n → ℝ) :=
  ⟨fun s i => s.val i.rev,
    continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val⟩

def positiveDualPath {n : ℕ} (p : Path (WPlus n)) : Path (Fin n → ℝ) :=
  positiveDualCoordinates.comp p

lemma continuous_positiveDualPath {n : ℕ} : Continuous (positiveDualPath (n := n)) :=
  ContinuousMap.continuous_postcomp _

/-- The positive dual law is the existing strict GL law with reversed particle labels. -/
def positiveDualLaw (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    PathLaw (Fin n → ℝ) :=
  (strictGLFiniteLaw θ (positiveDualStart s)).map positiveDualPath

@[simp] lemma positiveDualCoordinates_apply {n : ℕ} (s : WPlus n) (i : Fin n) :
    positiveDualCoordinates s i = s.val i.rev := rfl

@[simp] lemma positiveDualPath_apply {n : ℕ} (p : Path (WPlus n)) (t : Time) (i : Fin n) :
    positiveDualPath p t i = (p t).val i.rev := rfl

lemma positiveDual_drift (θ : ℝ) {n : ℕ} (s : WPlus n) (i : Fin n) :
    glFiniteDrift θ (positiveDualCoordinates s) i = glFiniteDrift θ s.val i.rev :=
  glFiniteDrift_comp_equiv θ s.val Fin.revPerm i

/-- The drift is precisely the right side of equation (33). -/
lemma positiveDual_drift_eq (θ : ℝ) {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    glFiniteDrift θ s i = θ / 2 * s i +
      ∑ j ∈ Finset.univ.erase i, s i * s j / (s i - s j) := by
  simp only [glFiniteDrift, finiteInteraction, add_zero]

lemma positiveDualLaw_start (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    startsAt (positiveDualLaw θ s) s.val := by
  change ∀ᵐ p ∂((strictGLFiniteLaw θ (positiveDualStart s) : Measure (Path (WPlus n))).map
    positiveDualPath), p 0 = s.val
  rw [ae_map_iff continuous_positiveDualPath.measurable.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
  filter_upwards [strictGLFiniteLaw_start θ (positiveDualStart s)] with p hp
  ext i
  simp only [positiveDualPath_apply, hp, positiveDualStart, Fin.rev_rev]

/-- The positive dual satisfies the weak SDE with independent standard Brownian motions,
coordinate diffusion `sᵢ`, and the drift in equation (33). -/
lemma positiveDualLaw_solvesSDE (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    solvesSDE (positiveDualLaw θ s) (fun y i => y i) (fun y i => y i)
      (fun y i => glFiniteDrift θ y i) := by
  obtain ⟨Ω, mΩ, P, F, X, B, hX, hLaw, hXa, hXia, hB, hInt, hIto⟩ :=
    strictGLFiniteLaw_solvesSDE θ (positiveDualStart s)
  let Y := fun ω => positiveDualPath (X ω)
  have hY : Measurable Y := continuous_positiveDualPath.measurable.comp hX
  refine ⟨Ω, mΩ, P, F, Y, (fun i => B i.rev), hY, ?_, ?_, ?_,
    isBrownianFamily_reverse hB, ?_, ?_⟩
  · change (P : Measure Ω).map (positiveDualPath ∘ X) =
      (strictGLFiniteLaw θ (positiveDualStart s) : Measure (Path (WPlus n))).map positiveDualPath
    rw [← Measure.map_map continuous_positiveDualPath.measurable hX, hLaw]
  · intro t
    rw [← BorelSpace.measurable_eq (α := Fin n → ℝ)]
    have hXa' : Measurable[F t] (fun ω => X ω t) := by
      rw [BorelSpace.measurable_eq (α := WPlus n)]
      exact hXa t
    exact positiveDualCoordinates.continuous.measurable.comp hXa'
  · intro i t
    exact hXia i.rev t
  · filter_upwards [hInt] with ω hω i t
    simpa only [Y, positiveDualPath, ContinuousMap.comp_apply, positiveDual_drift] using hω i.rev t
  · intro i t
    simpa only [Y, positiveDualPath, ContinuousMap.comp_apply,
      positiveDual_drift, positiveDualCoordinates_apply] using hIto i.rev t

/-- Reverse a path in the strict physical chamber. -/
def strictPositiveDualCoordinates {n : ℕ} : C(StrictWPlus n, Fin n → ℝ) :=
  ⟨fun x i => x.val.val i.rev,
    continuous_pi fun i => (continuous_apply i.rev).comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩

def strictPositiveDualPath {n : ℕ} (p : Path (StrictWPlus n)) : Path (Fin n → ℝ) :=
  strictPositiveDualCoordinates.comp p

lemma continuous_strictPositiveDualPath {n : ℕ} :
    Continuous (strictPositiveDualPath (n := n)) := ContinuousMap.continuous_postcomp _

/-- The law is the inclusion of an actual law on paths in the strict chamber. -/
lemma positiveDualLaw_eq_strictPhysical (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    positiveDualLaw θ s =
      (strictPhysicalPathLaw θ (positiveDualStart s)).map strictPositiveDualPath := by
  unfold positiveDualLaw strictGLFiniteLaw
  rw [strictCanonicalPhysicalLaw_eq_strictPhysical, Homeomorph.apply_symm_apply]
  apply ProbabilityMeasure.toMeasure_injective
  change (((strictPhysicalPathLaw θ (positiveDualStart s) : Measure (Path (StrictWPlus n))).map
    (fun p => (⟨Subtype.val, continuous_subtype_val⟩ : C(StrictWPlus n, WPlus n)).comp p)).map
      positiveDualPath) = _
  rw [Measure.map_map continuous_positiveDualPath.measurable
    (ContinuousMap.continuous_postcomp _).measurable]
  rfl

private lemma isOpen_positiveDualChamber (n : ℕ) :
    IsOpen {s : Fin n → ℝ | StrictMono s ∧ ∀ i, 0 < s i} := by
  have hmono : IsOpen {s : Fin n → ℝ | StrictMono s} := by
    change IsOpen {s : Fin n → ℝ | ∀ i j, i < j → s i < s j}
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite (fun i : Fin n =>
        isOpen_iInter_of_finite (fun j : Fin n =>
          isOpen_iInter_of_finite (fun _ : i < j =>
            isOpen_lt (continuous_apply i) (continuous_apply j))))
  have hpos : IsOpen {s : Fin n → ℝ | ∀ i, 0 < s i} := by
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite (fun i : Fin n => isOpen_lt continuous_const (continuous_apply i))
  exact hmono.inter hpos

private lemma measurableSet_positiveDualPaths (n : ℕ) :
    MeasurableSet {p : Path (Fin n → ℝ) |
      ∀ t : Time, StrictMono (p t) ∧ ∀ i, 0 < p t i} := by
  let U : Set (Fin n → ℝ) := {s | StrictMono s ∧ ∀ i, 0 < s i}
  have hm : MeasurableSet {p : Path (Fin n → ℝ) |
      ∀ k : ℕ, MapsTo p (Icc (0 : Time) (k : Time)) U} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter (fun k : ℕ =>
      (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc (a := (0 : Time)) (b := (k : Time)))
        (isOpen_positiveDualChamber n)).measurableSet)
  have he : {p : Path (Fin n → ℝ) | ∀ t : Time, p t ∈ U} =
      {p : Path (Fin n → ℝ) | ∀ k : ℕ, MapsTo p (Icc (0 : Time) (k : Time)) U} := by
    ext p
    constructor
    · exact fun hp k t _ => hp t
    · intro hp t
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact hp k ⟨bot_le, hk⟩
  change MeasurableSet {p : Path (Fin n → ℝ) | ∀ t : Time, p t ∈ U}
  rw [he]
  exact hm

/-- Simultaneously at all times, the particles are positive and strictly increasing. -/
lemma positiveDualLaw_strict (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    ∀ᵐ p ∂(positiveDualLaw θ s : Measure (Path (Fin n → ℝ))),
      ∀ t : Time, StrictMono (p t) ∧ ∀ i, 0 < p t i := by
  rw [positiveDualLaw_eq_strictPhysical]
  change ∀ᵐ p ∂(strictPhysicalPathLaw θ (positiveDualStart s) :
    Measure (Path (StrictWPlus n))).map strictPositiveDualPath,
      ∀ t : Time, StrictMono (p t) ∧ ∀ i, 0 < p t i
  rw [ae_map_iff continuous_strictPositiveDualPath.measurable.aemeasurable
    (measurableSet_positiveDualPaths n)]
  exact Filter.Eventually.of_forall fun p t =>
    ⟨fun _ _ hij => (p t).property.1 (Fin.rev_strictAnti hij), fun i => (p t).property.2 i.rev⟩

/-- On every compact time interval, the whole path lies in a compact subset of the
strict positive chamber. This includes noncollision, nonattainment of zero, and
absence of finite-time explosion. -/
lemma positiveDualLaw_compact_nonexit (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    ∀ᵐ p ∂(positiveDualLaw θ s : Measure (Path (Fin n → ℝ))),
      ∀ T : Time, ∃ K : Set (Fin n → ℝ), IsCompact K ∧
        K ⊆ {x | StrictMono x ∧ ∀ i, 0 < x i} ∧ ∀ t ≤ T, p t ∈ K := by
  filter_upwards [positiveDualLaw_strict θ s] with p hp T
  refine ⟨p '' Icc (0 : Time) T, isCompact_Icc.image p.continuous, ?_, ?_⟩
  · rintro x ⟨t, _, rfl⟩
    exact hp t
  · intro t ht
    exact mem_image_of_mem p ⟨bot_le, ht⟩

/-- The positive assertion of Lemma 3.1, equation (33), from each fixed
strictly increasing positive start and every real drift parameter. -/
lemma lemma3_1_positive (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    ∃ μ : PathLaw (Fin n → ℝ), startsAt μ s.val ∧
      solvesSDE μ (fun y i => y i) (fun y i => y i)
        (fun y i => θ / 2 * y i +
          ∑ j ∈ Finset.univ.erase i, y i * y j / (y i - y j)) ∧
      (∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))),
        ∀ t : Time, StrictMono (p t) ∧ ∀ i, 0 < p t i) := by
  refine ⟨positiveDualLaw θ s, positiveDualLaw_start θ s, ?_, positiveDualLaw_strict θ s⟩
  simpa only [positiveDual_drift_eq] using positiveDualLaw_solvesSDE θ s

/-- The terminal law is exactly the reversed pinned strict GL transition kernel. -/
lemma positiveDualLaw_terminal (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) (T : Time) :
    (positiveDualLaw θ s : Measure (Path (Fin n → ℝ))).map (fun p => p T) =
      (glStrictDoobKernel θ n T (positiveDualStart s)).map
        (fun x : StrictWPlus n => fun i => x.val.val i.rev) := by
  change ((strictGLFiniteLaw θ (positiveDualStart s) : Measure (Path (WPlus n))).map
    positiveDualPath).map (fun p => p T) = _
  rw [Measure.map_map (ContinuousMap.measurable_eval T) continuous_positiveDualPath.measurable]
  change (strictGLFiniteLaw θ (positiveDualStart s) : Measure (Path (WPlus n))).map
    ((positiveDualCoordinates : WPlus n → Fin n → ℝ) ∘ (fun p => p T)) = _
  rw [← Measure.map_map positiveDualCoordinates.continuous.measurable
    (ContinuousMap.measurable_eval T), strictGLFiniteLaw_terminal]
  rw [Measure.map_map positiveDualCoordinates.continuous.measurable measurable_subtype_coe]
  rfl

end LaguerrePolyaEvolutions
