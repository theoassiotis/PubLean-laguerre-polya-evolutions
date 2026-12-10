module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! Countable probability extension and continuous-path globalization for
consistent finite-horizon Doob path laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Finset Function Preorder
open scoped NNReal ENNReal Topology
namespace GLNSpde

abbrev NatPrefix (E : Type*) (n : ℕ) := Finset.Iic n → E

/-- Join a prefix and its next coordinate. -/
def prefixJoin {E : Type*} (n : ℕ) (p : NatPrefix E n × E) : NatPrefix E (n+1) :=
  fun i => if h : i.val ≤ n then p.1 ⟨i.val, Finset.mem_Iic.mpr h⟩ else p.2

theorem prefixJoin_measurable {E : Type*} [MeasurableSpace E] (n : ℕ) :
    Measurable (prefixJoin (E := E) n) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i.val ≤ n
  · simpa only [prefixJoin, dite_eq_left h, Function.comp_def] using
      (measurable_pi_apply (⟨i.val, Finset.mem_Iic.mpr h⟩ : Finset.Iic n)).comp measurable_fst
  · simpa only [prefixJoin, dite_eq_right h] using measurable_snd

@[simp] theorem prefixJoin_split {E : Type*} (n : ℕ) (p : NatPrefix E (n+1)) :
    prefixJoin n (frestrictLe₂ (π := fun _ => E) (Nat.le_succ n) p, p ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩) = p := by
  funext i
  simp only [prefixJoin]
  split_ifs with hi
  · rfl
  · have he : i = ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩ := by
      apply Subtype.ext
      change i.val = n+1
      have := Finset.mem_Iic.mp i.property
      omega
    rw [he]

@[simp] theorem prefixJoin_split_infinite {E : Type*} (n : ℕ) (p : ℕ → E) :
    prefixJoin n (frestrictLe (π := fun _ => E) n p, p (n+1)) = frestrictLe (π := fun _ => E) (n+1) p := by
  funext i
  simp only [prefixJoin, frestrictLe_apply]
  split_ifs with hi
  · rfl
  · congr 1
    have := Finset.mem_Iic.mp i.property
    omega

section PrefixExtension
variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (μ : (n : ℕ) → Measure (NatPrefix E n)) [∀ n, IsProbabilityMeasure (μ n)]

/-- The canonical next-coordinate conditional law of a finite prefix system. -/
def prefixExtensionKernel (n : ℕ) : Kernel (NatPrefix E n) E :=
  condDistrib (fun p : NatPrefix E (n+1) => p ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩)
    (frestrictLe₂ (π := fun _ => E) (Nat.le_succ n)) (μ (n+1))

instance prefixExtensionKernel_markov (n : ℕ) : IsMarkovKernel (prefixExtensionKernel μ n) := by
  unfold prefixExtensionKernel
  infer_instance

/-- The actual Ionescu–Tulcea trajectory probability. -/
def prefixExtensionMeasure : Measure (ℕ → E) :=
  Kernel.traj (X := fun _ => E) (prefixExtensionKernel μ) 0 ∘ₘ μ 0

instance prefixExtensionMeasure_probability : IsProbabilityMeasure (prefixExtensionMeasure μ) := by
  unfold prefixExtensionMeasure
  infer_instance

private theorem prefixExtensionMeasure_pair (a : ℕ) :
    (prefixExtensionMeasure μ).map (frestrictLe (π := fun _ => E) a) ⊗ₘ prefixExtensionKernel μ a =
      (prefixExtensionMeasure μ).map (fun x => (frestrictLe (π := fun _ => E) a x, x (a+1))) := by
  rw [Measure.compProd_eq_comp_prod, prefixExtensionMeasure, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Measure.comp_assoc, Measure.map_comp _ _ (by fun_prop)]
  congr with x₀ : 1
  rw [Kernel.comp_apply, ← Measure.compProd_eq_comp_prod, Kernel.map_apply _ (by fun_prop),
    Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le a)]

/-- Every consistent countable system of finite prefixes has an actual
probability extension. Only adjacent-prefix consistency is required. -/
theorem prefixExtensionMeasure_marginal
    (hμ : ∀ n, (μ (n+1)).map (frestrictLe₂ (π := fun _ => E) (Nat.le_succ n)) = μ n) (n : ℕ) :
    (prefixExtensionMeasure μ).map (frestrictLe (π := fun _ => E) n) = μ n := by
  induction n with
  | zero =>
      rw [prefixExtensionMeasure, Measure.map_comp _ _ (by fun_prop),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  | succ n ih =>
      have hpair := prefixExtensionMeasure_pair μ n
      rw [ih, ← hμ n, prefixExtensionKernel] at hpair
      have hd := compProd_map_condDistrib (μ := μ (n+1))
        (X := frestrictLe₂ (π := fun _ => E) (Nat.le_succ n))
        (Y := fun p : NatPrefix E (n+1) => p ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_frestrictLe₂ (X := fun _ => E) (Nat.le_succ n)).aemeasurable (measurable_pi_apply _).aemeasurable
      rw [hd] at hpair
      have hm := congrArg (fun ν => ν.map (prefixJoin n)) hpair
      rw [Measure.map_map (prefixJoin_measurable n)
          ((measurable_frestrictLe₂ (X := fun _ => E) (Nat.le_succ n)).prodMk (measurable_pi_apply _)),
        Measure.map_map (prefixJoin_measurable n) (by fun_prop)] at hm
      simp only [Function.comp_def, prefixJoin_split, prefixJoin_split_infinite] at hm
      change (μ (n+1)).map id = (prefixExtensionMeasure μ).map (frestrictLe (n+1)) at hm
      rw [Measure.map_id] at hm
      exact hm.symm

end PrefixExtension
section ContinuousPathGluing
variable {E : Type*} [TopologicalSpace E]

/-- Stop a continuous path at a deterministic time. -/
def clipContinuousPath (a : ℝ≥0) (p : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  p.comp ⟨fun t => min t a, continuous_id.min continuous_const⟩

@[simp] theorem clipContinuousPath_apply (a : ℝ≥0) (p : C(ℝ≥0,E)) (t : ℝ≥0) :
    clipContinuousPath a p t = p (min t a) := rfl

theorem clipContinuousPath_continuous (a : ℝ≥0) : Continuous (clipContinuousPath (E := E) a) :=
  ContinuousMap.continuous_precomp _

@[simp] theorem clipContinuousPath_comp (a b : ℝ≥0) (p : C(ℝ≥0,E)) :
    clipContinuousPath a (clipContinuousPath b p) = clipContinuousPath (min a b) p := by
  ext t
  simp only [clipContinuousPath_apply, min_assoc]

/-- Exact compatibility, including that the nth path is already stopped at n. -/
def CoherentContinuousPaths (p : ℕ → C(ℝ≥0,E)) : Prop :=
  ∀ n m : ℕ, n ≤ m → clipContinuousPath n (p m) = p n

theorem coherentContinuousPaths_eval {p : ℕ → C(ℝ≥0,E)} (hp : CoherentContinuousPaths p)
    {n m : ℕ} (t : ℝ≥0) (htn : t ≤ n) (htm : t ≤ m) : p n t = p m t := by
  rcases le_total n m with h | h
  · have he := congrArg (fun q : C(ℝ≥0,E) => q t) (hp n m h)
    simpa only [clipContinuousPath_apply, min_eq_left htn] using he.symm
  · have he := congrArg (fun q : C(ℝ≥0,E) => q t) (hp m n h)
    simpa only [clipContinuousPath_apply, min_eq_left htm] using he

theorem pathCover (t : ℝ≥0) : ∃ n : ℕ, Set.Iio (n+1 : ℝ≥0) ∈ 𝓝 t := by
  obtain ⟨n, hn⟩ := exists_nat_gt t
  refine ⟨n, Iio_mem_nhds ?_⟩
  exact hn.trans (by exact_mod_cast Nat.lt_succ_self n)

/-- The continuous path obtained by gluing compatible stopped paths on
open bounded time intervals. -/
def glueContinuousPaths (p : {p : ℕ → C(ℝ≥0,E) // CoherentContinuousPaths p}) : C(ℝ≥0,E) :=
  ContinuousMap.liftCover (fun n : ℕ => Set.Iio (n+1 : ℝ≥0))
    (fun n => (p.val (n+1)).restrict (Set.Iio (n+1 : ℝ≥0)))
    (fun n m t htn htm => coherentContinuousPaths_eval p.property t
      (by exact_mod_cast htn.le)
      (by exact_mod_cast htm.le))
    pathCover

theorem glueContinuousPaths_eval (p : {p : ℕ → C(ℝ≥0,E) // CoherentContinuousPaths p})
    (n : ℕ) (t : ℝ≥0) (ht : t < (n+1 : ℝ≥0)) :
    glueContinuousPaths p t = p.val (n+1) t :=
  ContinuousMap.liftCover_coe ⟨t, ht⟩

@[simp] theorem clipContinuousPath_glue (p : {p : ℕ → C(ℝ≥0,E) // CoherentContinuousPaths p})
    (n : ℕ) : clipContinuousPath n (glueContinuousPaths p) = p.val n := by
  ext t
  obtain ⟨m, hm⟩ := exists_nat_gt (min t (n : ℝ≥0))
  rw [clipContinuousPath_apply, glueContinuousPaths_eval p m _ (hm.trans (by exact_mod_cast Nat.lt_succ_self m))]
  have he := coherentContinuousPaths_eval p.property (min t (n : ℝ≥0))
    (min_le_right _ _) (hm.le.trans (by exact_mod_cast Nat.le_succ m))
  rw [← he]
  have hf := congrArg (fun q : C(ℝ≥0,E) => q t) (p.property n n le_rfl)
  exact hf

end ContinuousPathGluing

section GlobalPathLaw
variable {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [Nonempty E]

instance continuousPath_nonempty : Nonempty C(ℝ≥0,E) :=
  ⟨ContinuousMap.const _ (Classical.choice (inferInstance : Nonempty E))⟩

/-- The finite list of stopped prefixes read from one full continuous path. -/
def clippedPathPrefix (n : ℕ) (p : C(ℝ≥0,E)) : NatPrefix C(ℝ≥0,E) n :=
  fun i => clipContinuousPath i.val p

theorem clippedPathPrefix_measurable (n : ℕ) : Measurable (clippedPathPrefix (E := E) n) :=
  Measurable.of_eval fun i => (clipContinuousPath_continuous i.val).measurable

@[simp] theorem clippedPathPrefix_clip (n : ℕ) (p : C(ℝ≥0,E)) :
    clippedPathPrefix n (clipContinuousPath n p) = clippedPathPrefix n p := by
  funext i
  simp only [clippedPathPrefix, clipContinuousPath_comp]
  rw [min_eq_left (by exact_mod_cast Finset.mem_Iic.mp i.property)]

theorem coherentContinuousPaths_measurableSet :
    MeasurableSet {p : ℕ → C(ℝ≥0,E) | CoherentContinuousPaths p} := by
  simp only [CoherentContinuousPaths, setOf_forall]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro m
  by_cases h : n ≤ m
  · simpa [h] using
      (measurableSet_eq_fun (f := fun p : ℕ → C(ℝ≥0,E) => clipContinuousPath n (p m))
        (g := fun p : ℕ → C(ℝ≥0,E) => p n)
        ((clipContinuousPath_continuous n).measurable.comp (measurable_pi_apply m))
        (measurable_pi_apply n))
  · simp [h]

theorem glueContinuousPaths_measurable :
    Measurable (glueContinuousPaths (E := E)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have ht : t < (n+1 : ℝ≥0) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  have he : (fun p : {p : ℕ → C(ℝ≥0,E) // CoherentContinuousPaths p} => glueContinuousPaths p t) =
      fun p => p.val (n+1) t := funext fun p => glueContinuousPaths_eval p n t ht
  rw [he]
  exact (ContinuousMap.measurable_eval t).comp ((measurable_pi_apply (n+1)).comp measurable_subtype_coe)

variable (ν : ℕ → Measure C(ℝ≥0,E)) [∀ n, IsProbabilityMeasure (ν n)]

def clippedPathPrefixLaws (n : ℕ) : Measure (NatPrefix C(ℝ≥0,E) n) :=
  (ν n).map (clippedPathPrefix n)

instance clippedPathPrefixLaws_probability (n : ℕ) : IsProbabilityMeasure (clippedPathPrefixLaws ν n) := by
  unfold clippedPathPrefixLaws
  infer_instance

variable (hν : ∀ n m : ℕ, n ≤ m → (ν m).map (clipContinuousPath n) = ν n)

include hν in
theorem clippedPathPrefixLaws_consistent (n : ℕ) :
    (clippedPathPrefixLaws ν (n+1)).map (frestrictLe₂ (π := fun _ => C(ℝ≥0,E)) (Nat.le_succ n)) =
      clippedPathPrefixLaws ν n := by
  rw [clippedPathPrefixLaws, Measure.map_map (measurable_frestrictLe₂ (X := fun _ => C(ℝ≥0,E)) _) (clippedPathPrefix_measurable _)]
  change (ν (n+1)).map (clippedPathPrefix n) = _
  change (ν (n+1)).map (clippedPathPrefix n) = (ν n).map (clippedPathPrefix n)
  rw [← hν n (n+1) (Nat.le_succ n),
    Measure.map_map (clippedPathPrefix_measurable _) (clipContinuousPath_continuous n).measurable]
  congr 1
  funext p
  exact (clippedPathPrefix_clip n p).symm

/-- The countable probability of compatible stopped continuous paths. -/
def compatiblePathSequenceLaw : Measure (ℕ → C(ℝ≥0,E)) :=
  prefixExtensionMeasure (clippedPathPrefixLaws ν)

instance compatiblePathSequenceLaw_probability : IsProbabilityMeasure (compatiblePathSequenceLaw ν) := by
  unfold compatiblePathSequenceLaw
  infer_instance

include hν in
theorem compatiblePathSequenceLaw_prefix (n : ℕ) :
    (compatiblePathSequenceLaw ν).map (frestrictLe (π := fun _ => C(ℝ≥0,E)) n) =
      clippedPathPrefixLaws ν n :=
  prefixExtensionMeasure_marginal (clippedPathPrefixLaws ν) (clippedPathPrefixLaws_consistent ν hν) n

include hν in
theorem compatiblePathSequenceLaw_coordinate (n : ℕ) :
    (compatiblePathSequenceLaw ν).map (fun p => p n) = ν n := by
  have h := congrArg
    (fun μ => μ.map (fun p : NatPrefix C(ℝ≥0,E) n => p ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
    (compatiblePathSequenceLaw_prefix ν hν n)
  have hm : Measurable (fun p : NatPrefix C(ℝ≥0,E) n => p ⟨n, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  rw [Measure.map_map hm (measurable_frestrictLe (X := fun _ => C(ℝ≥0,E)) n),
    clippedPathPrefixLaws, Measure.map_map hm (clippedPathPrefix_measurable _)] at h
  change (compatiblePathSequenceLaw ν).map (fun p => p n) = (ν n).map (clipContinuousPath n) at h
  exact h.trans (hν n n le_rfl)

include hν in
theorem compatiblePathSequenceLaw_coherent :
    ∀ᵐ p ∂compatiblePathSequenceLaw ν, CoherentContinuousPaths p := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  by_cases hnm : n ≤ m
  · have hm : MeasurableSet {p : NatPrefix C(ℝ≥0,E) m |
        clipContinuousPath n (p ⟨m, Finset.mem_Iic.mpr le_rfl⟩) = p ⟨n, Finset.mem_Iic.mpr hnm⟩} :=
      measurableSet_eq_fun ((clipContinuousPath_continuous n).measurable.comp (measurable_pi_apply _))
        (measurable_pi_apply _)
    have h : ∀ᵐ p ∂clippedPathPrefixLaws ν m,
        clipContinuousPath n (p ⟨m, Finset.mem_Iic.mpr le_rfl⟩) = p ⟨n, Finset.mem_Iic.mpr hnm⟩ := by
      apply (ae_map_iff (clippedPathPrefix_measurable m).aemeasurable hm).mpr
      apply Filter.Eventually.of_forall
      intro p
      simp only [clippedPathPrefix, clipContinuousPath_comp]
      rw [min_eq_left (by exact_mod_cast hnm)]
    rw [← compatiblePathSequenceLaw_prefix ν hν m] at h
    have hh := ae_of_ae_map (measurable_frestrictLe _).aemeasurable h
    exact hh.mono fun p hp _ => hp
  · exact Filter.Eventually.of_forall fun _ h => (hnm h).elim

include hν in
/-- A consistent family of stopped path probabilities at the integer horizons
has a probability on the full compact-open continuous-path space with exactly
those stopped marginals. -/
theorem exists_globalContinuousPathLaw :
    ∃ Q : Measure C(ℝ≥0,E), IsProbabilityMeasure Q ∧
      ∀ n : ℕ, Q.map (clipContinuousPath n) = ν n := by
  let R := compatiblePathSequenceLaw ν
  let G : Set (ℕ → C(ℝ≥0,E)) := {p | CoherentContinuousPaths p}
  have hG : MeasurableSet G := coherentContinuousPaths_measurableSet
  have hfull : ∀ᵐ p ∂R, p ∈ G := compatiblePathSequenceLaw_coherent ν hν
  have hMP : MeasurePreserving (Subtype.val : G → ℕ → C(ℝ≥0,E)) (R.comap Subtype.val) R :=
    ⟨measurable_subtype_coe, (map_comap_subtype_coe hG R).trans
      (Measure.restrict_eq_self_of_ae_mem hfull)⟩
  letI : IsProbabilityMeasure (R.comap (Subtype.val : G → ℕ → C(ℝ≥0,E))) :=
    hMP.hasLaw.isProbabilityMeasure
  let Q := (R.comap (Subtype.val : G → ℕ → C(ℝ≥0,E))).map glueContinuousPaths
  refine ⟨Q, by dsimp [Q]; infer_instance, ?_⟩
  intro n
  change ((R.comap (Subtype.val : G → ℕ → C(ℝ≥0,E))).map glueContinuousPaths).map _ = _
  rw [Measure.map_map (clipContinuousPath_continuous n).measurable glueContinuousPaths_measurable]
  have he : (clipContinuousPath n) ∘ (glueContinuousPaths (E := E)) =
      (fun p : ℕ → C(ℝ≥0,E) => p n) ∘ (Subtype.val : G → ℕ → C(ℝ≥0,E)) := by
    funext p
    exact clipContinuousPath_glue p n
  rw [he, ← Measure.map_map (measurable_pi_apply n) measurable_subtype_coe, hMP.map_eq]
  exact compatiblePathSequenceLaw_coordinate ν hν n

/-- Any almost-sure property of all bounded time windows transfers from the
exact clipped marginals to the global path law. No closedness weakening of
the property is used. -/
theorem globalContinuousPathLaw_property {Q : Measure C(ℝ≥0,E)}
    (hQ : ∀ n : ℕ, Q.map (clipContinuousPath n) = ν n)
    (Φ : ℝ≥0 → E → Prop)
    (hΦ : ∀ n : ℕ, ∀ᵐ p ∂ν n, ∀ t : ℝ≥0, t ≤ n → Φ t (p t)) :
    ∀ᵐ p ∂Q, ∀ t : ℝ≥0, Φ t (p t) := by
  have hwindow (n : ℕ) : ∀ᵐ p ∂Q, ∀ t : ℝ≥0, t ≤ n → Φ t (p t) := by
    have hn := hΦ n
    rw [← hQ n] at hn
    have h := ae_of_ae_map (clipContinuousPath_continuous n).measurable.aemeasurable hn
    exact h.mono fun p hp t ht => by simpa only [clipContinuousPath_apply, min_eq_left ht] using hp t ht
  filter_upwards [ae_all_iff.mpr hwindow] with p hp
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact hp n t hn

include hν in
/-- Globalization retains exact finite-horizon laws and all almost-sure
window properties, such as strict particle ordering. -/
theorem exists_globalContinuousPathLaw_property (Φ : ℝ≥0 → E → Prop)
    (hΦ : ∀ n : ℕ, ∀ᵐ p ∂ν n, ∀ t : ℝ≥0, t ≤ n → Φ t (p t)) :
    ∃ Q : Measure C(ℝ≥0,E), IsProbabilityMeasure Q ∧
      (∀ n : ℕ, Q.map (clipContinuousPath n) = ν n) ∧
      ∀ᵐ p ∂Q, ∀ t : ℝ≥0, Φ t (p t) := by
  obtain ⟨Q, hprob, hQ⟩ := exists_globalContinuousPathLaw ν hν
  exact ⟨Q, hprob, hQ, globalContinuousPathLaw_property ν hQ Φ hΦ⟩

end GlobalPathLaw

/-- Strict order, rather than merely weak order, is preserved during
continuous-path globalization of the finite Doob laws. -/
theorem exists_globalStrictOrderedPathLaw {n : ℕ}
    (ν : ℕ → Measure C(ℝ≥0, Fin n → ℝ)) [∀ k, IsProbabilityMeasure (ν k)]
    (hν : ∀ k m : ℕ, k ≤ m → (ν m).map (clipContinuousPath k) = ν k)
    (hstrict : ∀ k : ℕ, ∀ᵐ p ∂ν k, ∀ t : ℝ≥0, t ≤ k → StrictMono (p t)) :
    ∃ Q : Measure C(ℝ≥0, Fin n → ℝ), IsProbabilityMeasure Q ∧
      (∀ k : ℕ, Q.map (clipContinuousPath k) = ν k) ∧
      ∀ᵐ p ∂Q, ∀ t : ℝ≥0, StrictMono (p t) :=
  exists_globalContinuousPathLaw_property ν hν (fun _ x => StrictMono x) hstrict

end GLNSpde
