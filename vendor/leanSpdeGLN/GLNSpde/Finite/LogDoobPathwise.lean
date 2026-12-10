module

public import GLNSpde.Finite.LogDoobCanonicalDriver
public import GLNSpde.Finite.LogParticleContraction
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Deterministic pathwise contraction and causal readout for the actual
strict logarithmic Doob process. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic LaguerreGeneral.Internal
open scoped BigOperators NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- The same canonical additive equation written on the real half-line,
so that the checked deterministic contraction theorem applies directly. -/
theorem strictCanonicalLogDriver_realEquation (θ : ℝ) (p : StrictLogPathSpace n)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    p.val t.toNNReal i = p.val 0 i + strictCanonicalLogDriver θ t.toNNReal p i +
      ∫ r in (0 : ℝ)..t, glLogParticleDrift θ (p.val r.toNNReal) i := by
  have h := strictCanonicalLogDriver_equation θ p i t.toNNReal
  rw [strictCanonicalLogDriver_zero] at h
  change p.val t.toNNReal i - p.val 0 i -
    (∫ r in (0 : ℝ)..(t.toNNReal : ℝ), glLogParticleDrift θ (p.val r.toNNReal) i) =
      strictCanonicalLogDriver θ t.toNNReal p i - 0 at h
  rw [Real.coe_toNNReal _ ht] at h
  linarith

/-- The logarithmic flow is contractive on each common-noise prefix,
including different strictly ordered starting rows. -/
theorem strictCanonicalLogDriver_contraction (θ : ℝ) (p q : StrictLogPathSpace n) (T : Time)
    (hnoise : ∀ t : Time, t ≤ T → strictCanonicalLogDriver θ t p = strictCanonicalLogDriver θ t q) :
    ∑ i, (p.val T i - q.val T i)^2 ≤ ∑ i, (p.val 0 i - q.val 0 i)^2 := by
  have hp (i : Fin n) : Continuous (fun r : ℝ => glLogParticleDrift θ (p.val r.toNNReal) i) :=
    ((continuous_glLogParticleDrift_strict θ i).comp (strictLogPath p).continuous).comp continuous_real_toNNReal
  have hq (i : Fin n) : Continuous (fun r : ℝ => glLogParticleDrift θ (q.val r.toNNReal) i) :=
    ((continuous_glLogParticleDrift_strict θ i).comp (strictLogPath q).continuous).comp continuous_real_toNNReal
  have h := glLogParticle_contraction θ
    (fun r => p.val r.toNNReal) (fun r => q.val r.toNNReal)
    (fun r => strictCanonicalLogDriver θ r.toNNReal p) T.coe_nonneg
    (fun i => (hp i).intervalIntegrable 0 T) (fun i => (hq i).intervalIntegrable 0 T)
    (fun t ht i => by simpa using strictCanonicalLogDriver_realEquation θ p i ht.1)
    (fun t ht i => by
      have he := strictCanonicalLogDriver_realEquation θ q i ht.1
      have hle : t.toNNReal ≤ T := by exact_mod_cast (show t.toNNReal.val ≤ T.val by simpa [Real.coe_toNNReal _ ht.1] using ht.2)
      rw [← hnoise t.toNNReal hle] at he
      simpa using he)
    (ae_of_all _ fun t => ⟨p.property t.toNNReal, q.property t.toNNReal⟩)
  simpa only [Real.toNNReal_coe, Real.toNNReal_zero] using h

/-- The estimate holds uniformly over the common-noise time prefix. -/
theorem strictCanonicalLogDriver_contraction_prefix (θ : ℝ) (p q : StrictLogPathSpace n) (T : Time)
    (hnoise : ∀ t : Time, t ≤ T → strictCanonicalLogDriver θ t p = strictCanonicalLogDriver θ t q) :
    ∀ t : Time, t ≤ T → ∑ i, (p.val t i - q.val t i)^2 ≤ ∑ i, (p.val 0 i - q.val 0 i)^2 := by
  intro t ht
  exact strictCanonicalLogDriver_contraction θ p q t (fun u hu => hnoise u (hu.trans ht))

/-- A coordinate bound uniform on the time prefix, convenient for
compact-open path convergence as the starting rows converge. -/
theorem strictCanonicalLogDriver_coordinate_bound (θ : ℝ) (p q : StrictLogPathSpace n) (T : Time)
    (hnoise : ∀ t : Time, t ≤ T → strictCanonicalLogDriver θ t p = strictCanonicalLogDriver θ t q) :
    ∀ t : Time, t ≤ T → ∀ i, |p.val t i - q.val t i| ≤ Real.sqrt (∑ j, (p.val 0 j - q.val 0 j)^2) := by
  intro t ht i
  have h := strictCanonicalLogDriver_contraction_prefix θ p q T hnoise t ht
  have hi := (Finset.single_le_sum (fun j _ => sq_nonneg (p.val t j - q.val t j))
    (Finset.mem_univ i)).trans h
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (p.val 0 j - q.val 0 j))]
  exact hi

/-- Equality of the initial row and the driving prefix forces equality
at its terminal time. -/
theorem strictCanonicalLogDriver_eq_at (θ : ℝ) (p q : StrictLogPathSpace n) (T : Time)
    (hzero : p.val 0 = q.val 0)
    (hnoise : ∀ t : Time, t ≤ T → strictCanonicalLogDriver θ t p = strictCanonicalLogDriver θ t q) :
    p.val T = q.val T := by
  have h := strictCanonicalLogDriver_contraction θ p q T hnoise
  simp only [hzero, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at h
  funext i
  have hi : (p.val T i - q.val T i)^2 ≤ 0 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (p.val T j - q.val T j)) (Finset.mem_univ i)).trans h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

/-- Full deterministic pathwise uniqueness for the canonical additive
noise, without any probabilistic hypothesis. -/
theorem strictCanonicalLogDriver_pathwise_unique (θ : ℝ) (p q : StrictLogPathSpace n)
    (hzero : p.val 0 = q.val 0)
    (hnoise : ∀ t : Time, strictCanonicalLogDriver θ t p = strictCanonicalLogDriver θ t q) : p = q := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact strictCanonicalLogDriver_eq_at θ p q t hzero (fun u _ => hnoise u)

/-- The continuous canonical noise path of an everywhere-strict path. -/
def canonicalLogNoisePath (θ : ℝ) (p : StrictLogPathSpace n) : LogRowPath n :=
  ⟨fun t => strictCanonicalLogDriver θ t p, strictCanonicalLogDriver_continuous θ p⟩

theorem canonicalLogNoisePath_measurable (θ : ℝ) : Measurable (canonicalLogNoisePath (n := n) θ) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((strictCanonicalLogDriver_adapted θ t).mono ((strictLogPathFiltration n).le t)).measurable

/-- Strict paths with one specified strictly ordered initial row. -/
abbrev StrictLogPathsFrom (x : StrictY n) := {p : StrictLogPathSpace n // p.val 0 = x.val}

theorem measurableSet_strictLogPathsFrom (x : StrictY n) :
    MeasurableSet {p : StrictLogPathSpace n | p.val 0 = x.val} :=
  measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_subtype_coe) measurable_const

instance strictLogPathSpace_standardBorel (n : ℕ) : StandardBorelSpace (StrictLogPathSpace n) :=
  (strictLogPathSet_measurable n).standardBorel

instance strictLogPathsFrom_standardBorel (x : StrictY n) : StandardBorelSpace (StrictLogPathsFrom x) :=
  (measurableSet_strictLogPathsFrom x).standardBorel

def canonicalLogNoiseFrom (θ : ℝ) (x : StrictY n) (p : StrictLogPathsFrom x) : LogRowPath n :=
  canonicalLogNoisePath θ p.val

theorem canonicalLogNoiseFrom_measurable (θ : ℝ) (x : StrictY n) :
    Measurable (canonicalLogNoiseFrom θ x) :=
  (canonicalLogNoisePath_measurable θ).comp measurable_subtype_coe

theorem canonicalLogNoiseFrom_injective (θ : ℝ) (x : StrictY n) :
    Function.Injective (canonicalLogNoiseFrom θ x) := by
  intro p q he
  apply Subtype.ext
  apply strictCanonicalLogDriver_pathwise_unique θ p.val q.val (p.property.trans q.property.symm)
  intro t
  exact congrArg (fun b : LogRowPath n => b t) he

/-- Lusin–Souslin gives a genuine measurable inverse on the set of
realizable canonical noise paths, with no SDE-existence premise. -/
theorem canonicalLogNoiseFrom_measurableEmbedding (θ : ℝ) (x : StrictY n) :
    MeasurableEmbedding (canonicalLogNoiseFrom θ x) :=
  (canonicalLogNoiseFrom_measurable θ x).measurableEmbedding (canonicalLogNoiseFrom_injective θ x)

def canonicalLogReadout (θ : ℝ) (x : StrictY n) :
    Set.range (canonicalLogNoiseFrom θ x) → StrictLogPathsFrom x :=
  (canonicalLogNoiseFrom_measurableEmbedding θ x).equivRange.symm

theorem canonicalLogReadout_measurable (θ : ℝ) (x : StrictY n) : Measurable (canonicalLogReadout θ x) :=
  (canonicalLogNoiseFrom_measurableEmbedding θ x).equivRange.symm.measurable

@[simp] theorem canonicalLogReadout_noise (θ : ℝ) (x : StrictY n) (p : StrictLogPathsFrom x) :
    canonicalLogReadout θ x ⟨canonicalLogNoiseFrom θ x p, ⟨p, rfl⟩⟩ = p :=
  (canonicalLogNoiseFrom_measurableEmbedding θ x).equivRange_symm_apply_mk p

/-- Stop an everywhere-strict path, retaining its strictness at all times. -/
def clipStrictLogPath (T : Time) (p : StrictLogPathSpace n) : StrictLogPathSpace n :=
  ⟨clipContinuousPath T p.val, fun t => p.property (min t T)⟩

theorem clipStrictLogPath_measurable (T : Time) : Measurable (clipStrictLogPath (n := n) T) :=
  ((clipContinuousPath_continuous T).measurable.comp measurable_subtype_coe).subtype_mk

@[simp] theorem clipStrictLogPath_initial (T : Time) (p : StrictLogPathSpace n) :
    (clipStrictLogPath T p).val 0 = p.val 0 := by
  simp [clipStrictLogPath]

@[simp] theorem clipStrictLogPath_stopped (T : Time) (p : StrictLogPathSpace n) :
    clipContinuousPath T (clipStrictLogPath T p).val = (clipStrictLogPath T p).val := by
  simp [clipStrictLogPath]

/-- The canonical noise read from a stopped strict path agrees with the
original noise up to the stopping horizon. -/
theorem strictCanonicalLogDriver_clip (θ : ℝ) (p : StrictLogPathSpace n) {t T : Time} (htT : t ≤ T) :
    strictCanonicalLogDriver θ t (clipStrictLogPath T p) = strictCanonicalLogDriver θ t p := by
  funext i
  have h₁ := strictCanonicalLogDriver_realEquation θ p i t.coe_nonneg
  have h₂ := strictCanonicalLogDriver_realEquation θ (clipStrictLogPath T p) i t.coe_nonneg
  have hi : (∫ r in (0 : ℝ)..(t : ℝ), glLogParticleDrift θ ((clipStrictLogPath T p).val r.toNNReal) i) =
      ∫ r in (0 : ℝ)..(t : ℝ), glLogParticleDrift θ (p.val r.toNNReal) i := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) t := by simpa only [uIcc_of_le t.coe_nonneg] using hr
    have hrT : r.toNNReal ≤ T := by
      exact_mod_cast (show (r.toNNReal : ℝ) ≤ (T : ℝ) by
        rw [Real.coe_toNNReal _ hr'.1]
        exact hr'.2.trans (by exact_mod_cast htT))
    simp only [clipStrictLogPath, clipContinuousPath_apply, min_eq_left hrT]
  simp only [Real.toNNReal_coe, clipStrictLogPath_initial] at h₁ h₂
  rw [hi] at h₂
  have he : (clipStrictLogPath T p).val t = p.val t := by
    simp only [clipStrictLogPath, clipContinuousPath_apply, min_eq_left htT]
  rw [he] at h₂
  linarith

@[simp] theorem canonicalLogNoisePath_clip (θ : ℝ) (T : Time) (p : StrictLogPathSpace n) :
    clipContinuousPath T (canonicalLogNoisePath θ (clipStrictLogPath T p)) =
      clipContinuousPath T (canonicalLogNoisePath θ p) := by
  apply ContinuousMap.ext
  intro t
  exact strictCanonicalLogDriver_clip θ p (min_le_right t T)

/-- Equality of the initial row and the noise through T determines the
whole path stopped at T. -/
theorem strictCanonicalLogDriver_prefix_unique (θ : ℝ) (p q : StrictLogPathSpace n) (T : Time)
    (hzero : p.val 0 = q.val 0)
    (hnoise : ∀ t : Time, t ≤ T → strictCanonicalLogDriver θ t p = strictCanonicalLogDriver θ t q) :
    clipContinuousPath T p.val = clipContinuousPath T q.val := by
  apply ContinuousMap.ext
  intro t
  exact strictCanonicalLogDriver_eq_at θ p q (min t T) hzero
    (fun u hu => hnoise u (hu.trans (min_le_right t T)))

/-- A strict path prefix with fixed initial row, represented by its
constant continuation after the endpoint. -/
abbrev StrictLogPrefixFrom (x : StrictY n) (T : Time) :=
  {p : StrictLogPathSpace n // p.val 0 = x.val ∧ clipContinuousPath T p.val = p.val}

theorem measurableSet_strictLogPrefixFrom (x : StrictY n) (T : Time) :
    MeasurableSet {p : StrictLogPathSpace n | p.val 0 = x.val ∧ clipContinuousPath T p.val = p.val} :=
  (measurableSet_strictLogPathsFrom x).inter
    (measurableSet_eq_fun ((clipContinuousPath_continuous T).measurable.comp measurable_subtype_coe)
      measurable_subtype_coe)

instance strictLogPrefixFrom_standardBorel (x : StrictY n) (T : Time) :
    StandardBorelSpace (StrictLogPrefixFrom x T) :=
  (measurableSet_strictLogPrefixFrom x T).standardBorel

def canonicalLogNoisePrefix (θ : ℝ) (x : StrictY n) (T : Time) (p : StrictLogPrefixFrom x T) : LogRowPath n :=
  clipContinuousPath T (canonicalLogNoisePath θ p.val)

theorem canonicalLogNoisePrefix_measurable (θ : ℝ) (x : StrictY n) (T : Time) :
    Measurable (canonicalLogNoisePrefix θ x T) :=
  (clipContinuousPath_continuous T).measurable.comp
    ((canonicalLogNoisePath_measurable θ).comp measurable_subtype_coe)

theorem canonicalLogNoisePrefix_injective (θ : ℝ) (x : StrictY n) (T : Time) :
    Function.Injective (canonicalLogNoisePrefix θ x T) := by
  intro p q he
  apply Subtype.ext
  apply Subtype.ext
  have hnoise (t : Time) (ht : t ≤ T) : strictCanonicalLogDriver θ t p.val = strictCanonicalLogDriver θ t q.val := by
    have h := congrArg (fun b : LogRowPath n => b t) he
    change strictCanonicalLogDriver θ (min t T) p.val = strictCanonicalLogDriver θ (min t T) q.val at h
    simpa only [min_eq_left ht] using h
  exact p.property.2.symm.trans
    ((strictCanonicalLogDriver_prefix_unique θ p.val q.val T
      (p.property.1.trans q.property.1.symm) hnoise).trans q.property.2)

theorem canonicalLogNoisePrefix_measurableEmbedding (θ : ℝ) (x : StrictY n) (T : Time) :
    MeasurableEmbedding (canonicalLogNoisePrefix θ x T) :=
  (canonicalLogNoisePrefix_measurable θ x T).measurableEmbedding
    (canonicalLogNoisePrefix_injective θ x T)

theorem canonicalLogNoisePrefix_measurable_range (θ : ℝ) (x : StrictY n) (T : Time) :
    MeasurableSet (Set.range (canonicalLogNoisePrefix θ x T)) :=
  (canonicalLogNoisePrefix_measurableEmbedding θ x T).measurableSet_range

/-- A measurable causal readout: its input is only the canonical noise
stopped at T, and its output is the path prefix with fixed initial row. -/
def canonicalLogPrefixReadout (θ : ℝ) (x : StrictY n) (T : Time) :
    Set.range (canonicalLogNoisePrefix θ x T) → StrictLogPrefixFrom x T :=
  (canonicalLogNoisePrefix_measurableEmbedding θ x T).equivRange.symm

theorem canonicalLogPrefixReadout_measurable (θ : ℝ) (x : StrictY n) (T : Time) :
    Measurable (canonicalLogPrefixReadout θ x T) :=
  (canonicalLogNoisePrefix_measurableEmbedding θ x T).equivRange.symm.measurable

@[simp] theorem canonicalLogPrefixReadout_noise (θ : ℝ) (x : StrictY n) (T : Time)
    (p : StrictLogPrefixFrom x T) :
    canonicalLogPrefixReadout θ x T ⟨canonicalLogNoisePrefix θ x T p, ⟨p, rfl⟩⟩ = p :=
  (canonicalLogNoisePrefix_measurableEmbedding θ x T).equivRange_symm_apply_mk p

/-- The prefix extracted from a strict path with the specified initial row. -/
def strictLogPrefixOfPath (x : StrictY n) (T : Time) (p : StrictLogPathsFrom x) : StrictLogPrefixFrom x T :=
  ⟨clipStrictLogPath T p.val, by simpa only [clipStrictLogPath_initial] using p.property,
    clipStrictLogPath_stopped T p.val⟩

@[simp] theorem canonicalLogNoisePrefix_ofPath (θ : ℝ) (x : StrictY n) (T : Time)
    (p : StrictLogPathsFrom x) :
    canonicalLogNoisePrefix θ x T (strictLogPrefixOfPath x T p) =
      clipContinuousPath T (canonicalLogNoiseFrom θ x p) :=
  canonicalLogNoisePath_clip θ T p.val

instance strictLogPathsFrom_nonempty (x : StrictY n) : Nonempty (StrictLogPathsFrom x) :=
  ⟨⟨⟨ContinuousMap.const _ x.val, fun _ => x.property⟩, rfl⟩⟩

instance strictLogPrefixFrom_nonempty (x : StrictY n) (T : Time) : Nonempty (StrictLogPrefixFrom x T) := by
  refine ⟨⟨⟨ContinuousMap.const _ x.val, fun _ => x.property⟩, rfl, ?_⟩⟩
  ext t i
  rfl

/-- A total measurable version of the readout. Away from realizable noises
it returns an arbitrary fixed-start strict path; correctness is asserted
on realizable noises. -/
def totalCanonicalLogReadout (θ : ℝ) (x : StrictY n) : LogRowPath n → StrictLogPathsFrom x :=
  (canonicalLogNoiseFrom_measurableEmbedding θ x).invFun

theorem totalCanonicalLogReadout_measurable (θ : ℝ) (x : StrictY n) :
    Measurable (totalCanonicalLogReadout θ x) :=
  (canonicalLogNoiseFrom_measurableEmbedding θ x).measurable_invFun

@[simp] theorem totalCanonicalLogReadout_noise (θ : ℝ) (x : StrictY n) (p : StrictLogPathsFrom x) :
    totalCanonicalLogReadout θ x (canonicalLogNoiseFrom θ x p) = p :=
  (canonicalLogNoiseFrom_measurableEmbedding θ x).leftInverse_invFun p

/-- A total measurable causal prefix readout, using only the noise stopped
at T. Correctness on realizable noises follows below. -/
def totalCanonicalLogPrefixReadout (θ : ℝ) (x : StrictY n) (T : Time) (b : LogRowPath n) :
    StrictLogPrefixFrom x T :=
  (canonicalLogNoisePrefix_measurableEmbedding θ x T).invFun (clipContinuousPath T b)

theorem totalCanonicalLogPrefixReadout_measurable (θ : ℝ) (x : StrictY n) (T : Time) :
    Measurable (totalCanonicalLogPrefixReadout θ x T) :=
  (canonicalLogNoisePrefix_measurableEmbedding θ x T).measurable_invFun.comp
    (clipContinuousPath_continuous T).measurable

@[simp] theorem totalCanonicalLogPrefixReadout_noise (θ : ℝ) (x : StrictY n) (T : Time)
    (p : StrictLogPathsFrom x) :
    totalCanonicalLogPrefixReadout θ x T (canonicalLogNoiseFrom θ x p) = strictLogPrefixOfPath x T p := by
  unfold totalCanonicalLogPrefixReadout
  rw [← canonicalLogNoisePrefix_ofPath θ x T p]
  exact (canonicalLogNoisePrefix_measurableEmbedding θ x T).leftInverse_invFun _

theorem totalCanonicalLogPrefixReadout_causal (θ : ℝ) (x : StrictY n) (T : Time)
    {b c : LogRowPath n} (h : clipContinuousPath T b = clipContinuousPath T c) :
    totalCanonicalLogPrefixReadout θ x T b = totalCanonicalLogPrefixReadout θ x T c :=
  congrArg (canonicalLogNoisePrefix_measurableEmbedding θ x T).invFun h

theorem canonicalLogNoiseFrom_readout_of_mem (θ : ℝ) (x : StrictY n) {b : LogRowPath n}
    (hb : b ∈ Set.range (canonicalLogNoiseFrom θ x)) :
    canonicalLogNoiseFrom θ x (totalCanonicalLogReadout θ x b) = b := by
  rcases hb with ⟨p, rfl⟩
  rw [totalCanonicalLogReadout_noise]

/-- On a noise realizable from two strictly ordered starting rows, the
total measurable readouts satisfy the uniform deterministic contraction
bound. Membership in both realizable-noise sets is explicit. -/
theorem totalCanonicalLogReadout_coordinate_bound (θ : ℝ) (x y : StrictY n) {b : LogRowPath n}
    (hx : b ∈ Set.range (canonicalLogNoiseFrom θ x))
    (hy : b ∈ Set.range (canonicalLogNoiseFrom θ y)) :
    ∀ t : Time, ∀ i,
      |(totalCanonicalLogReadout θ x b).val.val t i - (totalCanonicalLogReadout θ y b).val.val t i| ≤
        Real.sqrt (∑ j, (x.val j - y.val j)^2) := by
  let p := (totalCanonicalLogReadout θ x b).val
  let q := (totalCanonicalLogReadout θ y b).val
  have he : canonicalLogNoisePath θ p = canonicalLogNoisePath θ q :=
    (canonicalLogNoiseFrom_readout_of_mem θ x hx).trans (canonicalLogNoiseFrom_readout_of_mem θ y hy).symm
  have hnoise (t : Time) : strictCanonicalLogDriver θ t p = strictCanonicalLogDriver θ t q :=
    congrArg (fun c : LogRowPath n => c t) he
  intro t i
  have h := strictCanonicalLogDriver_coordinate_bound θ p q t (fun u _ => hnoise u) t le_rfl i
  simpa only [p, q, (totalCanonicalLogReadout θ x b).property, (totalCanonicalLogReadout θ y b).property] using h

theorem totalCanonicalLogReadout_correct_of_initial (θ : ℝ) (x : StrictY n)
    (p : StrictLogPathSpace n) (hp : p.val 0 = x.val) :
    (totalCanonicalLogReadout θ x (canonicalLogNoisePath θ p)).val = p :=
  congrArg Subtype.val (totalCanonicalLogReadout_noise θ x ⟨p, hp⟩)

/-- The law of the actual canonical additive-noise path. Its Brownian
identification is a separate checked stochastic theorem. -/
def canonicalLogNoiseLaw (θ : ℝ) (x : StrictY n) : Measure (LogRowPath n) :=
  (strictLogPathMeasure θ x).map (canonicalLogNoisePath θ)

instance canonicalLogNoiseLaw_probability (θ : ℝ) (x : StrictY n) :
    IsProbabilityMeasure (canonicalLogNoiseLaw θ x) := by
  unfold canonicalLogNoiseLaw
  infer_instance

/-- The total measurable readout exactly realizes the original strict path
law on its own canonical-noise probability space. -/
theorem canonicalLogNoiseLaw_readout (θ : ℝ) (x : StrictY n) :
    (canonicalLogNoiseLaw θ x).map (fun b => (totalCanonicalLogReadout θ x b).val) =
      strictLogPathMeasure θ x := by
  have hm : Measurable (fun b : LogRowPath n => (totalCanonicalLogReadout θ x b).val) :=
    measurable_subtype_coe.comp (totalCanonicalLogReadout_measurable θ x)
  rw [canonicalLogNoiseLaw, Measure.map_map hm (canonicalLogNoisePath_measurable θ)]
  change (strictLogPathMeasure θ x).map
    (fun p => (totalCanonicalLogReadout θ x (canonicalLogNoisePath θ p)).val) = _
  have he : (fun p : StrictLogPathSpace n => (totalCanonicalLogReadout θ x (canonicalLogNoisePath θ p)).val) =ᵐ[
      strictLogPathMeasure θ x] id := by
    filter_upwards [strictLogPath_initial θ x] with p hp
    exact totalCanonicalLogReadout_correct_of_initial θ x p (congrArg Subtype.val hp)
  rw [Measure.map_congr he, Measure.map_id]

theorem canonicalLogNoiseLaw_ae_realizable (θ : ℝ) (x : StrictY n) :
    ∀ᵐ b ∂canonicalLogNoiseLaw θ x, b ∈ Set.range (canonicalLogNoiseFrom θ x) := by
  apply (ae_map_iff (canonicalLogNoisePath_measurable θ).aemeasurable
    (canonicalLogNoiseFrom_measurableEmbedding θ x).measurableSet_range).mpr
  filter_upwards [strictLogPath_initial θ x] with p hp
  exact ⟨⟨p, congrArg Subtype.val hp⟩, rfl⟩

end GLNSpde
