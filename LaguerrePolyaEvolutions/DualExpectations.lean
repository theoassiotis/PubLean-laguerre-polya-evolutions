module

public import LaguerrePolyaEvolutions.PositiveDualGenerator
public import LaguerrePolyaEvolutions.SignedDual
public import LaguerrePolyaEvolutions.RepeatedArguments
public import Mathlib.Data.Fin.Tuple.Sort

/-! The exact fixed-start Feynman–Kac state actions in (41) and (42). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open GLNSpde GLNSpde.Draft
open scoped BigOperators NNReal ENNReal Topology

namespace LaguerrePolyaEvolutions

lemma positiveBranch_kappa_re_nonneg (branch : PositiveBranch) : 0 ≤ branch.kappa.re := by
  cases branch <;> simp [PositiveBranch.kappa]

/-- The independent positive-dual expectation on the right side of (41). -/
def positiveDualAction (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (s : StrictPositiveIncreasing n) (t : Time) (g : EPlus) : ℝ :=
  ∫ p, positiveProductProbe g (p t) * positiveDualWeight branch.kappa.re p t
    ∂(positiveDualLaw θ s : Measure (Path (Fin n → ℝ)))

/-- The independent signed-dual expectation on the right side of (42), for a supplied path law. -/
def signedDualAction {n : ℕ} (b : ℝ) (μ : PathLaw (Fin n → ℝ)) (t : Time) (g : E) : ℂ :=
  ∫ p, signedProductProbe g (p t) * signedDualWeight b p t
    ∂(μ : Measure (Path (Fin n → ℝ)))

lemma measurable_positiveProbe_argument (g : EPlus) : Measurable (positiveProbe g) := by
  have h : Continuous (fun r : ℝ => (g.1.1 (-r : ℂ)).re) :=
    Complex.continuous_re.comp (g.1.1.continuous.comp Complex.continuous_ofReal.neg)
  exact h.measurable.inv

lemma measurable_positiveDualAction_integrand (branch : PositiveBranch) {n : ℕ}
    (t : Time) (g : EPlus) : Measurable
      (fun p : Path (Fin n → ℝ) => positiveProductProbe g (p t) *
        positiveDualWeight branch.kappa.re p t) := by
  apply Measurable.mul
  · change Measurable (fun p : Path (Fin n → ℝ) => ∏ i, positiveProbe g (p t i))
    apply Finset.measurable_prod
    intro i _
    have heval : Continuous (fun p : Path (Fin n → ℝ) => p t i) :=
      (continuous_apply i).comp (continuous_eval_const t)
    exact (measurable_positiveProbe_argument g).comp heval.measurable
  · exact ((continuous_positiveDualWeight branch.kappa.re).comp
      (continuous_id.prodMk continuous_const)).measurable

lemma continuous_signedDualWeight {n : ℕ} (b : ℝ) (t : Time) :
    Continuous (fun p : Path (Fin n → ℝ) => signedDualWeight b p t) :=
  Complex.continuous_exp.comp ((continuous_path_timeIntegral (continuous_signedDualPotential b)).comp
    (continuous_id.prodMk continuous_const))

lemma continuous_signedDualAction_integrand {n : ℕ} (b : ℝ) (t : Time) (g : E) :
    Continuous (fun p : Path (Fin n → ℝ) => signedProductProbe g (p t) * signedDualWeight b p t) := by
  apply Continuous.mul
  · apply continuous_finsetProd
    intro i _
    exact (continuous_signedProbe_argument g).comp
      ((continuous_apply i).comp (continuous_eval_const t))
  · exact continuous_signedDualWeight b t

lemma ae_norm_positiveDualAction_integrand_le_one (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (s : StrictPositiveIncreasing n) (t : Time) (g : EPlus) :
    ∀ᵐ p ∂(positiveDualLaw θ s : Measure (Path (Fin n → ℝ))),
      ‖positiveProductProbe g (p t) * positiveDualWeight branch.kappa.re p t‖ ≤ 1 := by
  filter_upwards [positiveDualLaw_strict θ s,
    positiveDualLaw_weight_le_one θ s (positiveBranch_kappa_re_nonneg branch)] with p hp hw
  have hpos : ∀ i, 0 ≤ p t i := fun i => (hp t).2 i |>.le
  rw [norm_mul, Real.norm_of_nonneg (positiveProductProbe_nonneg g (p t) hpos),
    Real.norm_of_nonneg (positiveDualWeight_pos branch.kappa.re p t).le]
  exact (mul_le_mul (positiveProductProbe_le_one g (p t) hpos) (hw t)
    (positiveDualWeight_pos branch.kappa.re p t).le zero_le_one).trans_eq (one_mul 1)

lemma norm_signedDualAction_integrand_le_one {n : ℕ} (b : ℝ) (t : Time)
    (g : E) (p : Path (Fin n → ℝ)) :
    ‖signedProductProbe g (p t) * signedDualWeight b p t‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (norm_signedProductProbe_le_one g (p t)) (norm_signedDualWeight_le_one b p t)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma norm_positiveDualAction_le_one (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (s : StrictPositiveIncreasing n) (t : Time) (g : EPlus) :
    ‖positiveDualAction θ branch s t g‖ ≤ 1 := by
  simpa only [positiveDualAction, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (ae_norm_positiveDualAction_integrand_le_one θ branch s t g))

lemma norm_signedDualAction_le_one {n : ℕ} (b : ℝ) (μ : PathLaw (Fin n → ℝ))
    (t : Time) (g : E) : ‖signedDualAction b μ t g‖ ≤ 1 := by
  simpa only [signedDualAction, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (μ : Measure (Path (Fin n → ℝ))))
      (Eventually.of_forall (norm_signedDualAction_integrand_le_one b t g)))

/-- Bounded convergence gives continuity in the entire-function state in (41). -/
theorem continuous_positiveDualAction (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (s : StrictPositiveIncreasing n) (t : Time) : Continuous (positiveDualAction θ branch s t) := by
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro g
    exact (measurable_positiveDualAction_integrand branch t g).aestronglyMeasurable
  · intro g
    exact ae_norm_positiveDualAction_integrand_le_one θ branch s t g
  · exact integrable_const 1
  · filter_upwards [positiveDualLaw_strict θ s] with p hp
    exact (continuous_positiveProductProbe (p t) (fun i => (hp t).2 i |>.le)).mul_const _

/-- The signed action is continuous for any supplied probability path law. -/
theorem continuous_signedDualAction {n : ℕ} (b : ℝ) (μ : PathLaw (Fin n → ℝ)) (t : Time) :
    Continuous (signedDualAction b μ t) := by
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro g
    exact (continuous_signedDualAction_integrand b t g).measurable.aestronglyMeasurable
  · intro g
    exact Eventually.of_forall (norm_signedDualAction_integrand_le_one b t g)
  · exact integrable_const 1
  · exact Eventually.of_forall fun p => (continuous_signedProductProbe (p t)).mul_const _

lemma measurable_positiveDualAction (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (s : StrictPositiveIncreasing n) (t : Time) : Measurable (positiveDualAction θ branch s t) :=
  (continuous_positiveDualAction θ branch s t).measurable

lemma measurable_signedDualAction {n : ℕ} (b : ℝ) (μ : PathLaw (Fin n → ℝ)) (t : Time) :
    Measurable (signedDualAction b μ t) := (continuous_signedDualAction b μ t).measurable

lemma integrable_positiveDualAction_integrand (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (s : StrictPositiveIncreasing n) (t : Time) (g : EPlus) :
    Integrable (fun p : Path (Fin n → ℝ) => positiveProductProbe g (p t) *
      positiveDualWeight branch.kappa.re p t) (positiveDualLaw θ s : Measure _) :=
  Integrable.of_bound (measurable_positiveDualAction_integrand branch t g).aestronglyMeasurable 1
    (ae_norm_positiveDualAction_integrand_le_one θ branch s t g)

lemma integrable_signedDualAction_integrand {n : ℕ} (b : ℝ) (μ : PathLaw (Fin n → ℝ))
    (t : Time) (g : E) :
    Integrable (fun p : Path (Fin n → ℝ) => signedProductProbe g (p t) * signedDualWeight b p t)
      (μ : Measure _) :=
  Integrable.of_bound (continuous_signedDualAction_integrand b t g).measurable.aestronglyMeasurable 1
    (Eventually.of_forall (norm_signedDualAction_integrand_le_one b t g))

lemma positiveDualAction_zero (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (s : StrictPositiveIncreasing n) (g : EPlus) :
    positiveDualAction θ branch s 0 g = positiveProductProbe g s.1 := by
  unfold positiveDualAction
  have heq : (fun p : Path (Fin n → ℝ) => positiveProductProbe g (p 0) *
      positiveDualWeight branch.kappa.re p 0) =ᵐ[(positiveDualLaw θ s : Measure (Path (Fin n → ℝ)))]
      (fun _ => positiveProductProbe g s.1) := by
    filter_upwards [positiveDualLaw_start θ s] with p hp
    simp [hp]
  rw [integral_congr_ae heq, integral_const, probReal_univ, one_smul]

lemma signedDualAction_zero {n : ℕ} (b : ℝ) (μ : PathLaw (Fin n → ℝ))
    (u : Fin n → ℝ) (hstart : startsAt μ u) (g : E) :
    signedDualAction b μ 0 g = signedProductProbe g u := by
  unfold signedDualAction
  have heq : (fun p : Path (Fin n → ℝ) => signedProductProbe g (p 0) *
      signedDualWeight b p 0) =ᵐ[(μ : Measure (Path (Fin n → ℝ)))] (fun _ => signedProductProbe g u) := by
    filter_upwards [hstart] with p hp
    simp [hp, signedDualWeight, timeIntegral]
  rw [integral_congr_ae heq, integral_const, probReal_univ, one_smul]

lemma positiveProductProbe_perm {n : ℕ} (g : EPlus) (s : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : positiveProductProbe g (s ∘ σ) = positiveProductProbe g s :=
  Equiv.prod_comp σ (fun i => positiveProbe g (s i))

lemma signedProductProbe_perm {n : ℕ} (g : E) (u : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : signedProductProbe g (u ∘ σ) = signedProductProbe g u :=
  Equiv.prod_comp σ (fun i => signedProbe g (u i))

/-- Sorting a distinct positive rational tuple gives a legal positive-dual start. -/
def sortedPositiveStart {n : ℕ} (q : Fin n → PositiveRational) (hq : Function.Injective q) :
    StrictPositiveIncreasing n := by
  let r : Fin n → ℝ := fun i => ((q i).1 : ℝ)
  have hr : Function.Injective r := by
    intro i j hij
    exact hq (Subtype.ext (Rat.cast_injective hij))
  exact ⟨r ∘ Tuple.sort r,
    (Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective),
    fun i => Rat.cast_pos.mpr (q (Tuple.sort r i)).2⟩

lemma positiveProductProbe_sortedPositiveStart {n : ℕ} (g : EPlus)
    (q : Fin n → PositiveRational) (hq : Function.Injective q) :
    positiveProductProbe g (sortedPositiveStart q hq).1 =
      positiveProductProbe g (fun i => ((q i).1 : ℝ)) :=
  positiveProductProbe_perm g (fun i => ((q i).1 : ℝ))
    (Tuple.sort (fun i => ((q i).1 : ℝ)))

/-- Every strictly ordered tuple avoiding zero belongs to one of the exact signed chambers. -/
lemma exists_signedDualChamber {n : ℕ} (u : Fin n → ℝ) (hu : StrictMono u)
    (hzero : ∀ i, u i ≠ 0) : ∃ ℓ : Fin (n + 1), u ∈ signedDualChamber ℓ := by
  induction n with
  | zero =>
    refine ⟨0, hu, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ n ih =>
    by_cases hn : u 0 < 0
    · have htail : StrictMono (fun i : Fin n => u i.succ) := hu.comp (by
        intro i j hij
        exact Fin.succ_lt_succ_iff.mpr hij)
      obtain ⟨ℓ, hℓ⟩ := ih (fun i => u i.succ) htail (fun i => hzero i.succ)
      refine ⟨ℓ.succ, hu, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · intro _
          exact hn
        · intro hj
          exact hℓ.2.1 j (Nat.lt_of_succ_lt_succ hj)
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · intro hi
          exact False.elim (Nat.not_succ_le_zero _ hi)
        · intro hj
          exact hℓ.2.2 j (Nat.le_of_succ_le_succ hj)
    · refine ⟨0, (signedDualChamber_zero_iff u).2 ⟨hu, ?_⟩⟩
      have hfirst : 0 < u 0 := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (hzero 0))
      intro i
      exact hfirst.trans_le (hu.monotone (Fin.zero_le i))

/-- The sorted real coordinates of a nonzero rational tuple. -/
def sortedSignedStart {n : ℕ} (q : Fin n → NonzeroRational) : Fin n → ℝ :=
  let r : Fin n → ℝ := fun i => ((q i).1 : ℝ)
  r ∘ Tuple.sort r

lemma sortedSignedStart_chamber {n : ℕ} (q : Fin n → NonzeroRational)
    (hq : Function.Injective q) : ∃ ℓ : Fin (n + 1), sortedSignedStart q ∈ signedDualChamber ℓ := by
  apply exists_signedDualChamber
  · let r : Fin n → ℝ := fun i => ((q i).1 : ℝ)
    have hr : Function.Injective r := by
      intro i j hij
      exact hq (Subtype.ext (Rat.cast_injective hij))
    exact (Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective)
  · intro i
    exact Rat.cast_ne_zero.mpr (q (Tuple.sort (fun j => ((q j).1 : ℝ)) i)).2

/-- The sign-chamber index of the sorted signed start. -/
def sortedSignedChamber {n : ℕ} (q : Fin n → NonzeroRational) (hq : Function.Injective q) :
    Fin (n + 1) := Classical.choose (sortedSignedStart_chamber q hq)

lemma sortedSignedStart_mem {n : ℕ} (q : Fin n → NonzeroRational) (hq : Function.Injective q) :
    sortedSignedStart q ∈ signedDualChamber (sortedSignedChamber q hq) :=
  Classical.choose_spec (sortedSignedStart_chamber q hq)

lemma signedProductProbe_sortedSignedStart {n : ℕ} (g : E) (q : Fin n → NonzeroRational) :
    signedProductProbe g (sortedSignedStart q) =
      signedProductProbe g (fun i => ((q i).1 : ℝ)) :=
  signedProductProbe_perm g (fun i => ((q i).1 : ℝ))
    (Tuple.sort (fun i => ((q i).1 : ℝ)))

/-- An explicit family of the signed path laws used in (42). -/
structure SignedDualLawFamily (a : ℝ) where
  law : ∀ {n : ℕ}, 0 < n → (ℓ : Fin (n + 1)) → (u : Fin n → ℝ) →
    u ∈ signedDualChamber ℓ → PathLaw (Fin n → ℝ)
  spec : ∀ {n : ℕ} (hn : 0 < n) (ℓ : Fin (n + 1)) (u : Fin n → ℝ)
    (hu : u ∈ signedDualChamber ℓ), SignedDualLawSpec a ℓ u (law hn ℓ u hu)

/-- Choosing a law family uses precisely the named external signed-dual existence input. -/
def signedDualLawFamilyOfInput (h : signedDualExternalInput) (a : ℝ) : SignedDualLawFamily a where
  law := fun {n} hn ℓ u hu => Classical.choose (h n hn ℓ a u hu)
  spec := fun {n} hn ℓ u hu => Classical.choose_spec (h n hn ℓ a u hu)

/-- Unordered distinct positive rational inputs for (41), with empty rank equal to one. -/
def positiveRationalDualAction (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (q : Fin n → PositiveRational) (hq : Function.Injective q) (t : Time) : EPlus → ℝ :=
  if 0 < n then positiveDualAction θ branch (sortedPositiveStart q hq) t else fun _ => 1

/-- Unordered distinct signed rational inputs for (42), for the specified signed law family. -/
def signedRationalDualAction (a b : ℝ) (L : SignedDualLawFamily a) {n : ℕ}
    (q : Fin n → NonzeroRational) (hq : Function.Injective q) (t : Time) : E → ℂ :=
  if hn : 0 < n then signedDualAction b
    (L.law hn (sortedSignedChamber q hq) (sortedSignedStart q) (sortedSignedStart_mem q hq)) t
  else fun _ => 1

lemma continuous_positiveRationalDualAction (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (q : Fin n → PositiveRational) (hq : Function.Injective q) (t : Time) :
    Continuous (positiveRationalDualAction θ branch q hq t) := by
  unfold positiveRationalDualAction
  split_ifs
  · exact continuous_positiveDualAction θ branch _ t
  · exact continuous_const

lemma continuous_signedRationalDualAction (a b : ℝ) (L : SignedDualLawFamily a) {n : ℕ}
    (q : Fin n → NonzeroRational) (hq : Function.Injective q) (t : Time) :
    Continuous (signedRationalDualAction a b L q hq t) := by
  unfold signedRationalDualAction
  split_ifs
  · exact continuous_signedDualAction b _ t
  · exact continuous_const

lemma norm_positiveRationalDualAction_le_one (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (q : Fin n → PositiveRational) (hq : Function.Injective q) (t : Time) (g : EPlus) :
    ‖positiveRationalDualAction θ branch q hq t g‖ ≤ 1 := by
  unfold positiveRationalDualAction
  split_ifs
  · exact norm_positiveDualAction_le_one θ branch _ t g
  · simp

lemma norm_signedRationalDualAction_le_one (a b : ℝ) (L : SignedDualLawFamily a) {n : ℕ}
    (q : Fin n → NonzeroRational) (hq : Function.Injective q) (t : Time) (g : E) :
    ‖signedRationalDualAction a b L q hq t g‖ ≤ 1 := by
  unfold signedRationalDualAction
  split_ifs
  · exact norm_signedDualAction_le_one b _ t g
  · simp

lemma measurable_positiveRationalDualAction (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (q : Fin n → PositiveRational) (hq : Function.Injective q) (t : Time) :
    Measurable (positiveRationalDualAction θ branch q hq t) :=
  (continuous_positiveRationalDualAction θ branch q hq t).measurable

lemma measurable_signedRationalDualAction (a b : ℝ) (L : SignedDualLawFamily a) {n : ℕ}
    (q : Fin n → NonzeroRational) (hq : Function.Injective q) (t : Time) :
    Measurable (signedRationalDualAction a b L q hq t) :=
  (continuous_signedRationalDualAction a b L q hq t).measurable

@[simp] lemma positiveRationalDualAction_empty (θ : ℝ) (branch : PositiveBranch)
    (q : Fin 0 → PositiveRational) (hq : Function.Injective q) (t : Time) :
    positiveRationalDualAction θ branch q hq t = fun _ => 1 := by
  simp [positiveRationalDualAction]

@[simp] lemma signedRationalDualAction_empty (a b : ℝ) (L : SignedDualLawFamily a)
    (q : Fin 0 → NonzeroRational) (hq : Function.Injective q) (t : Time) :
    signedRationalDualAction a b L q hq t = fun _ => 1 := by
  simp [signedRationalDualAction]

lemma positiveRationalDualAction_zero (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (q : Fin n → PositiveRational) (hq : Function.Injective q) (g : EPlus) :
    positiveRationalDualAction θ branch q hq 0 g =
      positiveProductProbe g (fun i => ((q i).1 : ℝ)) := by
  unfold positiveRationalDualAction
  split_ifs with hn
  · exact (positiveDualAction_zero θ branch (sortedPositiveStart q hq) g).trans
      (positiveProductProbe_sortedPositiveStart g q hq)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp [positiveProductProbe]

lemma signedRationalDualAction_zero (a b : ℝ) (L : SignedDualLawFamily a) {n : ℕ}
    (q : Fin n → NonzeroRational) (hq : Function.Injective q) (g : E) :
    signedRationalDualAction a b L q hq 0 g =
      signedProductProbe g (fun i => ((q i).1 : ℝ)) := by
  unfold signedRationalDualAction
  split_ifs with hn
  · exact (signedDualAction_zero b _ _
      (L.spec hn (sortedSignedChamber q hq) (sortedSignedStart q) (sortedSignedStart_mem q hq)).start g).trans
      (signedProductProbe_sortedSignedStart g q)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp [signedProductProbe]

lemma sortedPositiveStart_perm {n : ℕ} (q : Fin n → PositiveRational)
    (hq : Function.Injective q) (σ : Equiv.Perm (Fin n)) :
    sortedPositiveStart (q ∘ σ) (hq.comp σ.injective) = sortedPositiveStart q hq := by
  apply Subtype.ext
  exact Tuple.comp_perm_comp_sort_eq_comp_sort
    (f := fun i => ((q i).1 : ℝ)) (σ := σ)

lemma sortedSignedStart_perm {n : ℕ} (q : Fin n → NonzeroRational)
    (σ : Equiv.Perm (Fin n)) : sortedSignedStart (q ∘ σ) = sortedSignedStart q :=
  Tuple.comp_perm_comp_sort_eq_comp_sort (f := fun i => ((q i).1 : ℝ)) (σ := σ)

lemma signedDualChamber_index_unique {n : ℕ} {u : Fin n → ℝ} {ℓ k : Fin (n + 1)}
    (hℓ : u ∈ signedDualChamber ℓ) (hk : u ∈ signedDualChamber k) : ℓ = k := by
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let i : Fin n := ⟨ℓ.val, hlt.trans_le (Nat.le_of_lt_succ k.isLt)⟩
    have hp := hℓ.2.2 i (le_refl _)
    have hn := hk.2.1 i hlt
    linarith
  · let i : Fin n := ⟨k.val, hgt.trans_le (Nat.le_of_lt_succ ℓ.isLt)⟩
    have hp := hk.2.2 i (le_refl _)
    have hn := hℓ.2.1 i hgt
    linarith

lemma sortedSignedChamber_perm {n : ℕ} (q : Fin n → NonzeroRational)
    (hq : Function.Injective q) (σ : Equiv.Perm (Fin n)) :
    sortedSignedChamber (q ∘ σ) (hq.comp σ.injective) = sortedSignedChamber q hq := by
  apply signedDualChamber_index_unique (u := sortedSignedStart q)
  · simpa only [sortedSignedStart_perm] using sortedSignedStart_mem (q ∘ σ) (hq.comp σ.injective)
  · exact sortedSignedStart_mem q hq

lemma positiveRationalDualAction_perm (θ : ℝ) (branch : PositiveBranch) {n : ℕ}
    (q : Fin n → PositiveRational) (hq : Function.Injective q) (σ : Equiv.Perm (Fin n)) (t : Time) :
    positiveRationalDualAction θ branch (q ∘ σ) (hq.comp σ.injective) t =
      positiveRationalDualAction θ branch q hq t := by
  unfold positiveRationalDualAction
  rw [sortedPositiveStart_perm q hq σ]

lemma signedRationalDualAction_perm (a b : ℝ) (L : SignedDualLawFamily a) {n : ℕ}
    (q : Fin n → NonzeroRational) (hq : Function.Injective q) (σ : Equiv.Perm (Fin n)) (t : Time) :
    signedRationalDualAction a b L (q ∘ σ) (hq.comp σ.injective) t =
      signedRationalDualAction a b L q hq t := by
  unfold signedRationalDualAction
  split_ifs
  · simp only [sortedSignedStart_perm q σ, sortedSignedChamber_perm q hq σ]
  · rfl

end LaguerrePolyaEvolutions
