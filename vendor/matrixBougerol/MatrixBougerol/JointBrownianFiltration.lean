module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
Joint natural filtration for independent real Brownian drivers. The assumptions
concern the Brownian finite-dimensional laws, measurable evaluations, and
independence of the whole processes. No increment-past independence is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MatrixBougerol.JointBrownianFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Independent real Gaussian processes form a jointly Gaussian sum-index process. -/
lemma isGaussianProcess_sumElim {S T : Type*} {B : S → Ω → ℝ} {C : T → Ω → ℝ}
    (hB : IsGaussianProcess B P) (hC : IsGaussianProcess C P)
    (hBC : IndepFun (fun ω s => B s ω) (fun ω t => C t ω) P) :
    IsGaussianProcess (Sum.elim B C) P where
  hasGaussianLaw I := by
    classical
    let L : ((I.toLeft → ℝ) × (I.toRight → ℝ)) →L[ℝ] (I → ℝ) :=
      { toFun x i := match i with
          | ⟨Sum.inl s, hs⟩ => x.1 ⟨s, Finset.mem_toLeft.mpr hs⟩
          | ⟨Sum.inr t, ht⟩ => x.2 ⟨t, Finset.mem_toRight.mpr ht⟩
        map_add' x y := by ext ⟨i, hi⟩; cases i <;> rfl
        map_smul' c x := by ext ⟨i, hi⟩; cases i <;> rfl
        cont := by
          apply continuous_pi
          rintro ⟨i, hi⟩
          cases i <;> fun_prop }
    have hind : IndepFun (fun ω => I.toLeft.restrict (B · ω))
        (fun ω => I.toRight.restrict (C · ω)) P :=
      by simpa only [Function.comp_def] using
        hBC.comp (φ := I.toLeft.restrict) (ψ := I.toRight.restrict)
          (by fun_prop) (by fun_prop)
    have hG := IndepFun.hasGaussianLaw (hB.hasGaussianLaw I.toLeft)
      (hC.hasGaussianLaw I.toRight) hind
    convert hG.map L using 1
    ext ω ⟨i, hi⟩
    cases i <;> rfl

variable [IsProbabilityMeasure P] {B C : ℝ≥0 → Ω → ℝ}

/-- The two real driver coordinates, indexed without identifying the two copies. -/
noncomputable def driver (B C : ℝ≥0 → Ω → ℝ)
    (p : Bool × ℝ≥0) (ω : Ω) : ℝ :=
  if p.1 then B p.2 ω else C p.2 ω

omit [IsProbabilityMeasure P] in
lemma driver_isGaussianProcess
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P) :
    IsGaussianProcess (driver B C) P := by
  have h := isGaussianProcess_sumElim hB.isGaussianProcess hC.isGaussianProcess hBC
  convert h.comp_right (fun p : Bool × ℝ≥0 =>
    if p.1 then Sum.inl p.2 else Sum.inr p.2) using 1
  ext ⟨b, t⟩ ω
  cases b <;> rfl

lemma covariance_increment_past (hB : IsPreBrownianReal B P)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    cov[fun ω => B t ω - B s ω, B r; P] = 0 := by
  rw [covariance_fun_sub_left,
    hB.covariance_eval, hB.covariance_eval,
    min_eq_right (hrs.trans hst), min_eq_right hrs, sub_self]
  all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

omit [IsProbabilityMeasure P] in
/-- Increments of both coordinates and all past coordinates are jointly Gaussian. -/
lemma incrementPast_isGaussianProcess
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    (s t : ℝ≥0) :
    IsGaussianProcess
      (Sum.elim
        (fun b ω => driver B C (b, t) ω - driver B C (b, s) ω)
        (fun p : Bool × Set.Iic s => driver B C (p.1, p.2))) P := by
  apply (driver_isGaussianProcess hB hC hBC).of_isGaussianProcess
  rintro (b | ⟨b, r, hr⟩)
  · refine ⟨{(b, s), (b, t)},
      { toFun x := x ⟨(b, t), by simp⟩ - x ⟨(b, s), by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, ?_⟩
    intro ω
    rfl
  · refine ⟨{(b, r)},
      { toFun x := x ⟨(b, r), by simp⟩
        map_add' x y := rfl
        map_smul' c x := rfl }, ?_⟩
    intro ω
    rfl

omit [IsProbabilityMeasure P] in
/-- Covariance of the two independent Brownian driver coordinates. -/
lemma driver_covariance
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    (p q : Bool × ℝ≥0) :
    cov[driver B C p, driver B C q; P] =
      if p.1 = q.1 then (min p.2 q.2 : ℝ≥0) else 0 := by
  rcases p with ⟨b, s⟩
  rcases q with ⟨c, t⟩
  cases b <;> cases c
  · change cov[C s, C t; P] = (min s t : ℝ≥0)
    exact hC.covariance_eval s t
  · change cov[C s, B t; P] = 0
    have hi : IndepFun (C s) (B t) P := by
      exact hBC.symm.comp
        (φ := fun x : ℝ≥0 → ℝ => x s) (ψ := fun x : ℝ≥0 → ℝ => x t)
        (measurable_pi_apply s) (measurable_pi_apply t)
    simpa only [Function.comp_def] using hi.covariance_eq_zero
      (hC.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  · change cov[B s, C t; P] = 0
    have hi : IndepFun (B s) (C t) P := by
      exact hBC.comp
        (φ := fun x : ℝ≥0 → ℝ => x s) (ψ := fun x : ℝ≥0 → ℝ => x t)
        (measurable_pi_apply s) (measurable_pi_apply t)
    simpa only [Function.comp_def] using hi.covariance_eq_zero
      (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (hC.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  · change cov[B s, B t; P] = (min s t : ℝ≥0)
    exact hB.covariance_eval s t

/-- Joint independence of the two driver increments from every joint past coordinate. -/
lemma indepFun_driver_increment_past
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun
      (fun ω b => driver B C (b, t) ω - driver B C (b, s) ω)
      (fun ω (p : Bool × Set.Iic s) => driver B C (p.1, p.2) ω) P := by
  have hG := driver_isGaussianProcess hB hC hBC
  apply (incrementPast_isGaussianProcess hB hC hBC s t).indepFun_of_covariance_eq_zero
  · intro b
    exact (hG.aemeasurable (b, t)).sub (hG.aemeasurable (b, s))
  · intro p
    exact hG.aemeasurable (p.1, p.2)
  · rintro b ⟨c, r, hr⟩
    rw [covariance_fun_sub_left,
      driver_covariance hB hC hBC, driver_covariance hB hC hBC]
    · have hr' : (r : ℝ) ≤ s := hr
      have hrt' : (r : ℝ) ≤ t := hr.trans hst
      split_ifs <;> simp [min_eq_right hr', min_eq_right hrt']
    · exact (hG.hasGaussianLaw_eval _).memLp_two
    · exact (hG.hasGaussianLaw_eval _).memLp_two
    · exact (hG.hasGaussianLaw_eval _).memLp_two

/-- Joint Brownian increment independence, with the past written as a pair-valued path. -/
lemma indepFun_increment_past
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun
      (fun ω => (B t ω - B s ω, C t ω - C s ω))
      (fun ω (r : Set.Iic s) => (B r ω, C r ω)) P := by
  exact (indepFun_driver_increment_past hB hC hBC hst).comp
    (φ := fun x : Bool → ℝ => (x true, x false))
    (ψ := fun x : Bool × Set.Iic s → ℝ => fun r => (x (true, r), x (false, r)))
    (by fun_prop) (by fun_prop)

/-- The common natural filtration generated by the two real driver processes. -/
noncomputable def jointFiltration
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t)) :
    Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t ω => (B t ω, C t ω))
    (fun t => ((mB t).prodMk (mC t)).stronglyMeasurable)

/-- Whole-process independence supplies the joint increment-past condition. -/
lemma joint_increment_indep_past
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t))
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep
      (MeasurableSpace.comap (fun ω => (B t ω - B s ω, C t ω - C s ω))
        inferInstance)
      (jointFiltration mB mC s) P := by
  rw [jointFiltration, Filtration.natural_eq_comap]
  exact indepFun_increment_past hB hC hBC hst

lemma stronglyAdapted_left
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t)) :
    StronglyAdapted (jointFiltration mB mC) B := by
  intro t
  exact (Filtration.stronglyAdapted_natural
    (fun r => ((mB r).prodMk (mC r)).stronglyMeasurable) t).fst

lemma stronglyAdapted_right
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t)) :
    StronglyAdapted (jointFiltration mB mC) C := by
  intro t
  exact (Filtration.stronglyAdapted_natural
    (fun r => ((mB r).prodMk (mC r)).stronglyMeasurable) t).snd

lemma left_increment_indep_past
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t))
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (jointFiltration mB mC s) P := by
  rw [jointFiltration, Filtration.natural_eq_comap]
  exact (indepFun_increment_past hB hC hBC hst).comp
    (φ := Prod.fst) (ψ := id) measurable_fst measurable_id

lemma right_increment_indep_past
    (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t))
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance)
      (jointFiltration mB mC s) P := by
  rw [jointFiltration, Filtration.natural_eq_comap]
  exact (indepFun_increment_past hB hC hBC hst).comp
    (φ := Prod.snd) (ψ := id) measurable_snd measurable_id

omit [IsProbabilityMeasure P] in
/-- Measurable path projections preserve independence of the whole drivers. -/
lemma indepFun_increments
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    (s t : ℝ≥0) :
    IndepFun (fun ω => B t ω - B s ω) (fun ω => C t ω - C s ω) P := by
  exact hBC.comp (φ := fun x : ℝ≥0 → ℝ => x t - x s)
    (ψ := fun x : ℝ≥0 → ℝ => x t - x s) (by fun_prop) (by fun_prop)

end MatrixBougerol.JointBrownianFiltration
