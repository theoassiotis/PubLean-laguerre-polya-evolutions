import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-! The compact-slice argument in the proof of Theorem 2.39 of
arXiv:2408.00717v2. It works with smooth weighted tests after transferring
all the distributional derivatives to the test. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace ISDE.Approximation

/-- Uniform convergence over the labels at each level, tested against one
fixed smooth compactly supported function at a time. -/
def UniformSmoothTestApprox {X : ℕ → Type*} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    (p q : ∀ n, X n → ProbabilityMeasure V) : Prop :=
  ∀ (g : V → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : X n,
      ‖(∫ y, g y ∂(p n x : Measure V)) - (∫ y, g y ∂(q n x : Measure V))‖ < ε

private theorem hasCompactSupport_fst_slice {V W : Type*}
    [TopologicalSpace V] [TopologicalSpace W] [T2Space V]
    {g : V × W → ℝ} (hg : HasCompactSupport g) (w : W) :
    HasCompactSupport (fun v => g (v, w)) := by
  have hk := hg.image continuous_fst
  refine HasCompactSupport.intro' hk hk.isClosed fun v hv => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact hv ⟨(v, w), hmem, rfl⟩

private theorem norm_integral_sub_le_of_bound {V : Type*} [TopologicalSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] (μ : ProbabilityMeasure V)
    {g₁ g₂ : V → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hs₁ : HasCompactSupport g₁) (hs₂ : HasCompactSupport g₂)
    {δ : ℝ} (hδ : ∀ v, ‖g₁ v - g₂ v‖ ≤ δ) :
    ‖(∫ v, g₁ v ∂(μ : Measure V)) - ∫ v, g₂ v ∂(μ : Measure V)‖ ≤ δ := by
  rw [← integral_sub (hg₁.integrable_of_hasCompactSupport hs₁)
    (hg₂.integrable_of_hasCompactSupport hs₂)]
  simpa using norm_integral_le_of_norm_le_const (μ := (μ : Measure V))
    (Eventually.of_forall hδ)

/-- Compact support gives a single level threshold for all the slices of
one joint test. -/
theorem UniformSmoothTestApprox.fst_slices {X : ℕ → Type*} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p q : ∀ n, X n → ProbabilityMeasure V} (h : UniformSmoothTestApprox p q)
    {g : V × W → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (x : X n) (w : W),
      ‖(∫ v, g (v, w) ∂(p n x : Measure V)) -
        ∫ v, g (v, w) ∂(q n x : Measure V)‖ < ε := by
  classical
  have hε₄ : 0 < ε / 4 := by positivity
  have hu := hg.continuous.uniformContinuous_of_tendsto_cocompact hs.is_zero_at_infty
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuous_iff.mp hu (ε / 4) hε₄
  let A : Set W := Prod.snd '' tsupport g
  have hA : IsCompact A := hs.image continuous_snd
  obtain ⟨S, hcover⟩ := hA.elim_finite_subcover (fun w : A => Metric.ball (w : W) δ)
    (fun _ => Metric.isOpen_ball) (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self hδ⟩)
  have hco (w : W) : ContDiff ℝ ∞ (fun v => g (v, w)) :=
    hg.comp (contDiff_prodMk_left w)
  have hS : ∀ᶠ n in atTop, ∀ w ∈ S, ∀ x : X n,
      ‖(∫ v, g (v, w.val) ∂(p n x : Measure V)) -
        ∫ v, g (v, w.val) ∂(q n x : Measure V)‖ < ε / 4 := by
    exact (Filter.eventually_all_finset S).mpr fun w _ =>
      h _ (hco w.val) (hasCompactSupport_fst_slice hs w.val) _ hε₄
  filter_upwards [hS] with n hn
  intro x w
  by_cases hw : w ∈ A
  · obtain ⟨a, ha, hwa⟩ := by
      simpa only [mem_iUnion] using hcover hw
    have hpoint (v : V) : ‖g (v, w) - g (v, (a : W))‖ ≤ ε / 4 := by
      rw [← dist_eq_norm]
      apply (hUC ?_).le
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hδ, hwa⟩
    let pW := ∫ v, g (v, w) ∂(p n x : Measure V)
    let pA := ∫ v, g (v, (a : W)) ∂(p n x : Measure V)
    let qW := ∫ v, g (v, w) ∂(q n x : Measure V)
    let qA := ∫ v, g (v, (a : W)) ∂(q n x : Measure V)
    have hP : ‖pW - pA‖ ≤ ε / 4 :=
      norm_integral_sub_le_of_bound _ (hco w).continuous (hco a).continuous
        (hasCompactSupport_fst_slice hs w) (hasCompactSupport_fst_slice hs a) hpoint
    have hQ : ‖qW - qA‖ ≤ ε / 4 :=
      norm_integral_sub_le_of_bound _ (hco w).continuous (hco a).continuous
        (hasCompactSupport_fst_slice hs w) (hasCompactSupport_fst_slice hs a) hpoint
    have hC : ‖pA - qA‖ < ε / 4 := hn a ha x
    change ‖pW - qW‖ < ε
    rw [show pW - qW = ((pW - pA) + (pA - qA)) - (qW - qA) by abel]
    exact (norm_sub_le _ _).trans_lt (by
      have ht := norm_add_le (pW - pA) (pA - qA)
      linarith)
  · have hzero (v : V) : g (v, w) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun hs => hw ⟨(v, w), hs, rfl⟩
    simpa only [hzero, integral_zero, sub_zero, norm_zero]

/-- Passing to two independent coordinates preserves uniform tested
convergence. The uniform thresholds are supplied by the compact-slice lemma. -/
theorem UniformSmoothTestApprox.prod {X : ℕ → Type*} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [OpensMeasurableSpace (V × W)]
    {p₁ q₁ : ∀ n, X n → ProbabilityMeasure V} {p₂ q₂ : ∀ n, X n → ProbabilityMeasure W}
    (h₁ : UniformSmoothTestApprox p₁ q₁) (h₂ : UniformSmoothTestApprox p₂ q₂) :
    UniformSmoothTestApprox (fun n x => ((p₁ n x : Measure V).prod (p₂ n x : Measure W)).toProbabilityMeasure)
      (fun n x => ((q₁ n x : Measure V).prod (q₂ n x : Measure W)).toProbabilityMeasure) := by
  intro g hg hs ε hε
  let s : (W × V) ≃L[ℝ] (V × W) := ContinuousLinearEquiv.prodComm ℝ W V
  have hgs : ContDiff ℝ ∞ (g ∘ s) := hg.comp s.contDiff
  have hss : HasCompactSupport (g ∘ s) := by
    exact hs.comp_homeomorph s.toHomeomorph
  filter_upwards [h₁.fst_slices hg hs (ε := ε / 3) (by positivity),
    h₂.fst_slices hgs hss (ε := ε / 3) (by positivity)] with n hn₁ hn₂
  intro x
  let A := (p₁ n x : Measure V)
  let B := (q₁ n x : Measure V)
  let C := (p₂ n x : Measure W)
  let D := (q₂ n x : Measure W)
  letI : IsProbabilityMeasure A := inferInstanceAs (IsProbabilityMeasure (p₁ n x : Measure V))
  letI : IsProbabilityMeasure B := inferInstanceAs (IsProbabilityMeasure (q₁ n x : Measure V))
  letI : IsProbabilityMeasure C := inferInstanceAs (IsProbabilityMeasure (p₂ n x : Measure W))
  letI : IsProbabilityMeasure D := inferInstanceAs (IsProbabilityMeasure (q₂ n x : Measure W))
  have hAC : Integrable g (A.prod C) := hg.continuous.integrable_of_hasCompactSupport hs
  have hBC : Integrable g (B.prod C) := hg.continuous.integrable_of_hasCompactSupport hs
  have hBD : Integrable g (B.prod D) := hg.continuous.integrable_of_hasCompactSupport hs
  have hb₁ : ‖(∫ y, g y ∂A.prod C) - ∫ y, g y ∂B.prod C‖ ≤ ε / 3 := by
    rw [integral_prod_symm g hAC, integral_prod_symm g hBC,
      ← integral_sub hAC.integral_prod_right hBC.integral_prod_right]
    simpa using norm_integral_le_of_norm_le_const (μ := C)
      (Eventually.of_forall fun w => (hn₁ x w).le)
  have hb₂ : ‖(∫ y, g y ∂B.prod C) - ∫ y, g y ∂B.prod D‖ ≤ ε / 3 := by
    rw [integral_prod g hBC, integral_prod g hBD,
      ← integral_sub hBC.integral_prod_left hBD.integral_prod_left]
    have hslice (v : V) : ‖(∫ w, g (v, w) ∂C) - ∫ w, g (v, w) ∂D‖ ≤ ε / 3 :=
      (hn₂ x v).le
    simpa using norm_integral_le_of_norm_le_const (μ := B) (Eventually.of_forall hslice)
  change ‖(∫ y, g y ∂A.prod C) - ∫ y, g y ∂B.prod D‖ < ε
  rw [show (∫ y, g y ∂A.prod C) - (∫ y, g y ∂B.prod D) =
    ((∫ y, g y ∂A.prod C) - ∫ y, g y ∂B.prod C) +
      ((∫ y, g y ∂B.prod C) - ∫ y, g y ∂B.prod D) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

private noncomputable def consContinuousLinearEquiv (K : ℕ) :
    (ℝ × (Fin K → ℝ)) ≃L[ℝ] (Fin (K + 1) → ℝ) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by simp
  right_inv x := Fin.cons_self_tail x
  map_add' p q := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' r p := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  continuous_toFun := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (continuous_fst : Continuous (Prod.fst : ℝ × (Fin K → ℝ) → ℝ))
    · simp only [Fin.cons_succ]
      exact (continuous_apply j).comp
        (continuous_snd : Continuous (Prod.snd : ℝ × (Fin K → ℝ) → (Fin K → ℝ)))
  continuous_invFun := (continuous_apply 0).prodMk
    (continuous_pi fun i => continuous_apply i.succ)

private theorem integral_pi_cons {K : ℕ} (μ : Fin (K + 1) → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (g : (Fin (K + 1) → ℝ) → ℝ) :
    (∫ y, g y ∂Measure.pi μ) =
      ∫ p : ℝ × (Fin K → ℝ), g (consContinuousLinearEquiv K p)
        ∂(μ 0).prod (Measure.pi fun i => μ i.succ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0
  have h := (measurePreserving_piFinSuccAbove μ 0).symm.integral_comp' g
  have he (p : ℝ × (Fin K → ℝ)) : e.symm p = consContinuousLinearEquiv K p := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      consContinuousLinearEquiv]
  change (∫ p, g (e.symm p) ∂(μ 0).prod (Measure.pi fun i => μ (Fin.succAbove 0 i))) = _ at h
  simpa only [Fin.succAbove_zero, he] using h.symm

/-- The compact-slice induction for products of scalar probability laws. -/
theorem UniformSmoothTestApprox.pi {X : ℕ → Type*} {K : ℕ}
    {p q : ∀ n, X n → Fin K → ProbabilityMeasure ℝ}
    (h : ∀ i, UniformSmoothTestApprox (fun n x => p n x i) (fun n x => q n x i)) :
    UniformSmoothTestApprox
      (fun n x => (Measure.pi fun i => (p n x i : Measure ℝ)).toProbabilityMeasure)
      (fun n x => (Measure.pi fun i => (q n x i : Measure ℝ)).toProbabilityMeasure) := by
  induction K with
  | zero =>
    intro g _ _ ε hε
    apply Eventually.of_forall
    intro n x
    have he : (fun i : Fin 0 => (p n x i : Measure ℝ)) =
        (fun i : Fin 0 => (q n x i : Measure ℝ)) := funext fun i => Fin.elim0 i
    simpa only [he, sub_self, norm_zero]
  | succ K ih =>
    have htail := ih (p := fun n x i => p n x i.succ)
      (q := fun n x i => q n x i.succ) fun i => h i.succ
    have hp := (h 0).prod htail
    intro g hg hs ε hε
    let e := consContinuousLinearEquiv K
    have hgs : ContDiff ℝ ∞ (g ∘ e) := hg.comp e.contDiff
    have hss : HasCompactSupport (g ∘ e) := hs.comp_homeomorph e.toHomeomorph
    filter_upwards [hp (g ∘ e) hgs hss ε hε] with n hn
    intro x
    have hx := hn x
    change ‖(∫ y, g y ∂Measure.pi (fun i => (p n x i : Measure ℝ))) -
      ∫ y, g y ∂Measure.pi (fun i => (q n x i : Measure ℝ))‖ < ε
    rw [integral_pi_cons _ g, integral_pi_cons _ g]
    exact hx

end ISDE.Approximation
