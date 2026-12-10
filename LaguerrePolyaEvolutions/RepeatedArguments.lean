module

public import LaguerrePolyaEvolutions.ProductProbes
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Order.Interval.Set.Infinite

/-! Extension from distinct to repeated rational probe arguments in the proof of Theorem 1.2,
§3.4 of arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ProbabilityTheory Topology

namespace LaguerrePolyaEvolutions

private theorem exists_injective_mem_of_infinite {A : Type*} {n : ℕ}
    (U : Fin n → Set A) (hU : ∀ i, (U i).Infinite) :
    ∃ q : Fin n → A, Function.Injective q ∧ ∀ i, q i ∈ U i := by
  classical
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q, hq, hqU⟩ := ih (fun i => U i.succ) (fun i => hU i.succ)
    obtain ⟨x, hxU, hx⟩ := (hU 0).exists_notMem_finset (Finset.univ.image q)
    refine ⟨Fin.cons x q, Fin.cons_injective_of_injective ?_ hq, ?_⟩
    · rintro ⟨i, rfl⟩
      exact hx (Finset.mem_image_of_mem q (Finset.mem_univ i))
    · intro i
      exact Fin.cases (by simpa only [Fin.cons_zero] using hxU)
        (fun j => by simpa only [Fin.cons_succ] using hqU j) i

private theorem exists_injective_rational_approximation {D : Set ℚ} {n : ℕ}
    (q : Fin n → D) (hD : ∀ i, ∃ ε > (0 : ℚ), Ioo (q i).1 ((q i).1 + ε) ⊆ D) :
    ∃ a : ℕ → Fin n → D, (∀ k, Function.Injective (a k)) ∧
      ∀ i, Tendsto (fun k => ((a k i).1 : ℝ)) atTop (𝓝 ((q i).1 : ℝ)) := by
  classical
  choose ε hε hmem using hD
  let δ (k : ℕ) : ℚ := 1 / ((k : ℚ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by unfold δ; positivity
  have haux (k : ℕ) : ∃ a : Fin n → ℚ, Function.Injective a ∧
      ∀ i, a i ∈ Ioo (q i).1 ((q i).1 + min (δ k) (ε i)) :=
    exists_injective_mem_of_infinite _ fun i =>
      Ioo_infinite (lt_add_of_pos_right _ (lt_min (hδ k) (hε i)))
  choose a ha hai using haux
  have haD (k : ℕ) (i : Fin n) : a k i ∈ D :=
    hmem i ⟨(hai k i).1, (hai k i).2.trans_le (add_le_add_right (min_le_right _ _) _)⟩
  refine ⟨fun k i => ⟨a k i, haD k i⟩, fun k i j hij => ha k (congrArg Subtype.val hij), ?_⟩
  intro i
  have hδ₀ : Tendsto (fun k => (δ k : ℝ)) atTop (𝓝 0) := by
    simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hδ₀.const_add ((q i).1 : ℝ)) ?_ ?_
  · intro k
    exact Rat.cast_le.mpr (hai k i).1.le
  · intro k
    have hle : a k i ≤ (q i).1 + δ k :=
      (hai k i).2.le.trans (add_le_add_right (min_le_left _ _) _)
    simpa only [Rat.cast_add] using (Rat.cast_le (K := ℝ)).2 hle

/-- Positive rational tuples are coordinatewise limits of injective positive rational tuples. -/
theorem exists_injective_positiveRational_approximation {n : ℕ} (q : Fin n → PositiveRational) :
    ∃ a : ℕ → Fin n → PositiveRational, (∀ k, Function.Injective (a k)) ∧
      ∀ i, Tendsto (fun k => ((a k i).1 : ℝ)) atTop (𝓝 ((q i).1 : ℝ)) := by
  refine exists_injective_rational_approximation (D := {x | 0 < x}) q (fun i => ?_)
  exact ⟨1, zero_lt_one, fun _ hx => (q i).2.trans hx.1⟩

/-- Nonzero rational tuples are coordinatewise limits of injective nonzero rational tuples. -/
theorem exists_injective_nonzeroRational_approximation {n : ℕ} (q : Fin n → NonzeroRational) :
    ∃ a : ℕ → Fin n → NonzeroRational, (∀ k, Function.Injective (a k)) ∧
      ∀ i, Tendsto (fun k => ((a k i).1 : ℝ)) atTop (𝓝 ((q i).1 : ℝ)) := by
  refine exists_injective_rational_approximation (D := {x | x ≠ 0}) q (fun i => ?_)
  rcases lt_or_gt_of_ne (q i).2 with hneg | hpos
  · refine ⟨-((q i).1), neg_pos.mpr hneg, fun x hx => ?_⟩
    exact ne_of_lt (by simpa only [add_neg_cancel] using hx.2)
  · exact ⟨1, zero_lt_one, fun _ hx => ne_of_gt (hpos.trans hx.1)⟩

open GLNSpde.Draft

theorem continuousAt_positiveProbe_argument (g : EPlus) (s : ℝ) (hs : 0 ≤ s) :
    ContinuousAt (positiveProbe g) s := by
  have h : Continuous (fun t : ℝ => (g.1.1 (-t : ℂ)).re) :=
    Complex.continuous_re.comp (g.1.1.continuous.comp Complex.continuous_ofReal.neg)
  exact h.continuousAt.inv₀ (ne_of_gt (zero_lt_one.trans_le (positive_eval_neg_re_ge_one g s hs)))

theorem continuous_signedProbe_argument (g : E) : Continuous (signedProbe g) := by
  have h : Continuous (fun t : ℝ => g.1.1 (Complex.I * (t : ℂ))) :=
    g.1.1.continuous.comp (Continuous.const_mul Complex.continuous_ofReal Complex.I)
  exact h.inv₀ (signed_eval_imaginary_ne_zero g)

theorem tendsto_positiveProductProbe_arguments {n : ℕ} {a : ℕ → Fin n → ℝ} {s : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) (ha : ∀ i, Tendsto (fun k => a k i) atTop (𝓝 (s i))) (g : EPlus) :
    Tendsto (fun k => positiveProductProbe g (a k)) atTop (𝓝 (positiveProductProbe g s)) :=
  tendsto_finsetProd Finset.univ fun i _ =>
    (continuousAt_positiveProbe_argument g (s i) (hs i)).tendsto.comp (ha i)

theorem tendsto_signedProductProbe_arguments {n : ℕ} {a : ℕ → Fin n → ℝ} {u : Fin n → ℝ}
    (ha : ∀ i, Tendsto (fun k => a k i) atTop (𝓝 (u i))) (g : E) :
    Tendsto (fun k => signedProductProbe g (a k)) atTop (𝓝 (signedProductProbe g u)) :=
  tendsto_finsetProd Finset.univ fun i _ =>
    ((continuous_signedProbe_argument g).tendsto (u i)).comp (ha i)

/-- The positive product probes are pointwise approximated by probes at distinct positive
rational arguments. -/
theorem exists_positiveProductProbe_approximation {n : ℕ} (q : Fin n → PositiveRational) :
    ∃ a : ℕ → Fin n → PositiveRational, (∀ k, Function.Injective (a k)) ∧
      ∀ g : EPlus, Tendsto (fun k => positiveProductProbe g (fun i => ((a k i).1 : ℝ)))
        atTop (𝓝 (positiveProductProbe g (fun i => ((q i).1 : ℝ)))) := by
  obtain ⟨a, ha, hlim⟩ := exists_injective_positiveRational_approximation q
  exact ⟨a, ha, fun g => tendsto_positiveProductProbe_arguments
    (fun i => Rat.cast_nonneg.mpr (q i).2.le) hlim g⟩

/-- The signed product probes are pointwise approximated by probes at distinct nonzero
rational arguments. -/
theorem exists_signedProductProbe_approximation {n : ℕ} (q : Fin n → NonzeroRational) :
    ∃ a : ℕ → Fin n → NonzeroRational, (∀ k, Function.Injective (a k)) ∧
      ∀ g : E, Tendsto (fun k => signedProductProbe g (fun i => ((a k i).1 : ℝ)))
        atTop (𝓝 (signedProductProbe g (fun i => ((q i).1 : ℝ)))) := by
  obtain ⟨a, ha, hlim⟩ := exists_injective_nonzeroRational_approximation q
  exact ⟨a, ha, fun g => tendsto_signedProductProbe_arguments hlim g⟩

section SetIntegrals

variable {Ω S V : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

/-- Bounded convergence on the measure restricted to a test event. -/
theorem tendsto_setIntegral_of_norm_le_one {μ : Measure Ω} [IsFiniteMeasure μ] (A : Set Ω)
    {F : ℕ → Ω → V} {f : Ω → V} (hF : ∀ k, Measurable (F k))
    (hbound : ∀ k ω, ‖F k ω‖ ≤ 1) (hlim : ∀ ω, Tendsto (fun k => F k ω) atTop (𝓝 (f ω))) :
    Tendsto (fun k => ∫ ω in A, F k ω ∂μ) atTop (𝓝 (∫ ω in A, f ω ∂μ)) :=
  tendsto_integral_of_dominated_convergence (μ := μ.restrict A) (fun _ => 1)
    (fun k => (hF k).aestronglyMeasurable) (integrable_const 1)
    (fun k => Eventually.of_forall (hbound k)) (Eventually.of_forall hlim)

theorem tendsto_setIntegral_positiveProductProbe {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Set Ω) {X : Ω → EPlus} (hX : Measurable X) {n : ℕ}
    {a : ℕ → Fin n → ℝ} {s : Fin n → ℝ} (ha₀ : ∀ k i, 0 ≤ a k i) (hs : ∀ i, 0 ≤ s i)
    (ha : ∀ i, Tendsto (fun k => a k i) atTop (𝓝 (s i))) :
    Tendsto (fun k => ∫ ω in A, positiveProductProbe (X ω) (a k) ∂μ) atTop
      (𝓝 (∫ ω in A, positiveProductProbe (X ω) s ∂μ)) :=
  tendsto_setIntegral_of_norm_le_one A
    (fun k => (continuous_positiveProductProbe (a k) (ha₀ k)).measurable.comp hX)
    (fun k ω => by
      rw [Real.norm_of_nonneg (positiveProductProbe_nonneg (X ω) (a k) (ha₀ k))]
      exact positiveProductProbe_le_one (X ω) (a k) (ha₀ k))
    (fun ω => tendsto_positiveProductProbe_arguments hs ha (X ω))

theorem tendsto_setIntegral_signedProductProbe {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Set Ω) {X : Ω → E} (hX : Measurable X) {n : ℕ}
    {a : ℕ → Fin n → ℝ} {u : Fin n → ℝ}
    (ha : ∀ i, Tendsto (fun k => a k i) atTop (𝓝 (u i))) :
    Tendsto (fun k => ∫ ω in A, signedProductProbe (X ω) (a k) ∂μ) atTop
      (𝓝 (∫ ω in A, signedProductProbe (X ω) u ∂μ)) :=
  tendsto_setIntegral_of_norm_le_one A
    (fun k => (continuous_signedProductProbe (a k)).measurable.comp hX)
    (fun k ω => norm_signedProductProbe_le_one (X ω) (a k))
    (fun ω => tendsto_signedProductProbe_arguments ha (X ω))

/-- Transfer an identity at each approximating probe to the two pointwise limits. The event
may in particular be any event of the original filtration at the earlier observation. -/
theorem setIntegral_eq_of_probe_action_tendsto {μ : Measure Ω} [IsFiniteMeasure μ] (A : Set Ω)
    {X Y : Ω → S} (hX : Measurable X) (hY : Measurable Y)
    {F D : ℕ → S → V} {f d : S → V}
    (hF : ∀ k, Measurable (F k)) (hD : ∀ k, Measurable (D k))
    (hFn : ∀ k x, ‖F k x‖ ≤ 1) (hDn : ∀ k x, ‖D k x‖ ≤ 1)
    (hFlim : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (f x)))
    (hDlim : ∀ x, Tendsto (fun k => D k x) atTop (𝓝 (d x)))
    (h : ∀ k, (∫ ω in A, F k (Y ω) ∂μ) = ∫ ω in A, D k (X ω) ∂μ) :
    (∫ ω in A, f (Y ω) ∂μ) = ∫ ω in A, d (X ω) ∂μ := by
  have h₁ := tendsto_setIntegral_of_norm_le_one (μ := μ) A
    (fun k => (hF k).comp hY) (fun k ω => hFn k (Y ω)) (fun ω => hFlim (Y ω))
  have h₂ := tendsto_setIntegral_of_norm_le_one (μ := μ) A
    (fun k => (hD k).comp hX) (fun k ω => hDn k (X ω)) (fun ω => hDlim (X ω))
  exact tendsto_nhds_unique (h₁.congr h) h₂

/-- The repeated-probe identity as a conditional expectation on the original
earlier sigma-field, obtained from its tests on all events of that sigma-field. -/
theorem condExp_ae_eq_of_probe_action_tendsto [CompleteSpace V] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X Y : Ω → S} (hX : Measurable[m] X) (hY : Measurable[m₀] Y)
    {F D : ℕ → S → V} {f d : S → V}
    (hF : ∀ k, Measurable (F k)) (hD : ∀ k, Measurable (D k))
    (hFn : ∀ k x, ‖F k x‖ ≤ 1) (hDn : ∀ k x, ‖D k x‖ ≤ 1)
    (hFlim : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (f x)))
    (hDlim : ∀ x, Tendsto (fun k => D k x) atTop (𝓝 (d x)))
    (h : ∀ A : Set Ω, MeasurableSet[m] A →
      ∀ k, (∫ ω in A, F k (Y ω) ∂μ) = ∫ ω in A, D k (X ω) ∂μ) :
    μ[(fun ω => f (Y ω)) | m] =ᵐ[μ] fun ω => d (X ω) := by
  have hXm : Measurable[m₀] X := hX.mono hm le_rfl
  have hfm : Measurable f := measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr hFlim)
  have hdm : Measurable d := measurable_of_tendsto_metrizable hD (tendsto_pi_nhds.mpr hDlim)
  have hfi : Integrable (fun ω => f (Y ω)) μ :=
    (integrable_const (1 : ℝ)).mono' (hfm.comp hY).aestronglyMeasurable
      (Eventually.of_forall fun ω => le_of_tendsto' (hFlim (Y ω)).norm (fun k => hFn k (Y ω)))
  have hdi : Integrable (fun ω => d (X ω)) μ :=
    (integrable_const (1 : ℝ)).mono' (hdm.comp hXm).aestronglyMeasurable
      (Eventually.of_forall fun ω => le_of_tendsto' (hDlim (X ω)).norm (fun k => hDn k (X ω)))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfi (fun A _ _ => hdi.integrableOn)
    (fun A hA _ => ?_) (hdm.comp hX).aestronglyMeasurable).symm
  exact (setIntegral_eq_of_probe_action_tendsto (m₀ := m₀) (μ := μ)
    A hXm hY hF hD hFn hDn hFlim hDlim
    (h A hA)).symm

end SetIntegrals

section FixedTimeAction

variable {I J S V : Type*} [MeasurableSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- The time-zero identity for a solution with deterministic initial state supplies
an identifying law through its distribution at the terminal observation. -/
theorem exists_identifying_law_of_deterministic_start [CompleteSpace V]
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → S} (hY : Measurable Y)
    {x : S} (hx : X =ᵐ[μ] fun _ => x) (H D : I → S → V) (hH : ∀ i, Measurable (H i))
    (h : ∀ i, (∫ ω, H i (Y ω) ∂μ) = ∫ ω, D i (X ω) ∂μ) :
    ∃ ν : ProbabilityMeasure S, ∀ i, D i x = ∫ y, H i y ∂(ν : Measure S) := by
  refine ⟨⟨μ.map Y, inferInstance⟩, fun i => ?_⟩
  change D i x = ∫ y, H i y ∂(μ.map Y)
  rw [integral_map hY.aemeasurable (hH i).aestronglyMeasurable, h i]
  calc
    D i x = ∫ _ : Ω, D i x ∂μ := by rw [integral_const, probReal_univ, one_smul]
    _ = ∫ ω, D i (X ω) ∂μ := integral_congr_ae (hx.mono fun ω hω => by
      change D i x = D i (X ω)
      rw [hω])

/-- Extend the fixed-time action on distinct tuples by pointwise limits. A probability law
from each deterministic state is enough to identify the limits. The resulting action agrees
with every such identifying law, and any pointwise approximation gives the same limit. -/
theorem exists_probe_action_of_approximations
    (H : I → S → V) (toIndex : J → I) (D : J → S → V)
    (hH : ∀ i, Measurable (H i)) (hbound : ∀ i x, ‖H i x‖ ≤ 1)
    (hD : ∀ j, Measurable (D j))
    (happrox : ∀ i, ∃ a : ℕ → J, ∀ x,
      Tendsto (fun k => H (toIndex (a k)) x) atTop (𝓝 (H i x)))
    (hstart : ∀ x, ∃ ν : ProbabilityMeasure S,
      ∀ j, D j x = ∫ y, H (toIndex j) y ∂(ν : Measure S)) :
    ∃ P : I → S → V,
      (∀ i, Measurable (P i)) ∧
      (∀ i x, ‖P i x‖ ≤ 1) ∧
      (∀ j, P (toIndex j) = D j) ∧
      (∀ i i', H i = H i' → P i = P i') ∧
      (∀ x (ν : ProbabilityMeasure S),
        (∀ j, D j x = ∫ y, H (toIndex j) y ∂(ν : Measure S)) →
        ∀ i, P i x = ∫ y, H i y ∂(ν : Measure S)) ∧
      ∀ i (a : ℕ → J), (∀ x, Tendsto (fun k => H (toIndex (a k)) x) atTop (𝓝 (H i x))) →
        ∀ x, Tendsto (fun k => D (a k) x) atTop (𝓝 (P i x)) := by
  classical
  choose a ha using happrox
  let P (i : I) (x : S) := Filter.limUnder atTop (fun k => D (a i k) x)
  have hlim (i : I) (b : ℕ → J)
      (hb : ∀ x, Tendsto (fun k => H (toIndex (b k)) x) atTop (𝓝 (H i x)))
      (x : S) (ν : ProbabilityMeasure S)
      (hν : ∀ j, D j x = ∫ y, H (toIndex j) y ∂(ν : Measure S)) :
      Tendsto (fun k => D (b k) x) atTop (𝓝 (∫ y, H i y ∂(ν : Measure S))) := by
    have h := tendsto_setIntegral_of_norm_le_one (μ := (ν : Measure S)) univ
      (fun k => hH (toIndex (b k))) (fun k y => hbound (toIndex (b k)) y) hb
    simp only [Measure.restrict_univ] at h
    exact h.congr (fun k => (hν (b k)).symm)
  have hidentify (x : S) (ν : ProbabilityMeasure S)
      (hν : ∀ j, D j x = ∫ y, H (toIndex j) y ∂(ν : Measure S)) (i : I) :
      P i x = ∫ y, H i y ∂(ν : Measure S) :=
    (hlim i (a i) (ha i) x ν hν).limUnder_eq
  have hlimit (i : I) (b : ℕ → J)
      (hb : ∀ x, Tendsto (fun k => H (toIndex (b k)) x) atTop (𝓝 (H i x))) (x : S) :
      Tendsto (fun k => D (b k) x) atTop (𝓝 (P i x)) := by
    obtain ⟨ν, hν⟩ := hstart x
    rw [hidentify x ν hν i]
    exact hlim i b hb x ν hν
  refine ⟨P, ?_, ?_, ?_, ?_, hidentify, hlimit⟩
  · intro i
    exact measurable_of_tendsto_metrizable (fun k => hD (a i k))
      (tendsto_pi_nhds.mpr (hlimit i (a i) (ha i)))
  · intro i x
    obtain ⟨ν, hν⟩ := hstart x
    rw [hidentify x ν hν i]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (ν : Measure S))
        (Eventually.of_forall (hbound i)))
  · intro j
    funext x
    obtain ⟨ν, hν⟩ := hstart x
    exact (hidentify x ν hν (toIndex j)).trans (hν j).symm
  · intro i i' he
    funext x
    obtain ⟨ν, hν⟩ := hstart x
    rw [hidentify x ν hν i, hidentify x ν hν i', he]

/-- Fixed-time extension for a family of finite tuples. The same action transfers tested
identities from injective tuples to all tuples on every event of any realisation. -/
theorem exists_tuple_probe_action_of_approximations {Q : Type*}
    (H : (n : ℕ) → (Fin n → Q) → S → V)
    (D : (n : ℕ) → {q : Fin n → Q // Function.Injective q} → S → V)
    (hH : ∀ n q, Measurable (H n q)) (hbound : ∀ n q x, ‖H n q x‖ ≤ 1)
    (hD : ∀ n q, Measurable (D n q))
    (happrox : ∀ n q, ∃ a : ℕ → Fin n → Q, (∀ k, Function.Injective (a k)) ∧
      ∀ x, Tendsto (fun k => H n (a k) x) atTop (𝓝 (H n q x)))
    (hstart : ∀ x, ∃ ν : ProbabilityMeasure S,
      ∀ n (q : {q : Fin n → Q // Function.Injective q}),
        D n q x = ∫ y, H n q.1 y ∂(ν : Measure S)) :
    ∃ P : (n : ℕ) → (Fin n → Q) → S → V,
      (∀ n q, Measurable (P n q)) ∧
      (∀ n q x, ‖P n q x‖ ≤ 1) ∧
      (∀ n (q : {q : Fin n → Q // Function.Injective q}), P n q.1 = D n q) ∧
      (∀ n n' q q', H n q = H n' q' → P n q = P n' q') ∧
      (∀ x (ν : ProbabilityMeasure S),
        (∀ n (q : {q : Fin n → Q // Function.Injective q}),
          D n q x = ∫ y, H n q.1 y ∂(ν : Measure S)) →
        ∀ n q, P n q x = ∫ y, H n q y ∂(ν : Measure S)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (A : Set Ω) {X Y : Ω → S}, Measurable X → Measurable Y →
        (∀ n (q : {q : Fin n → Q // Function.Injective q}),
          (∫ ω in A, H n q.1 (Y ω) ∂μ) = ∫ ω in A, D n q (X ω) ∂μ) →
        ∀ n q, (∫ ω in A, H n q (Y ω) ∂μ) = ∫ ω in A, P n q (X ω) ∂μ := by
  let I := Σ n, Fin n → Q
  let J := {i : I // Function.Injective i.2}
  let H' (i : I) := H i.1 i.2
  let D' (j : J) := D j.1.1 ⟨j.1.2, j.2⟩
  have happ (i : I) : ∃ a : ℕ → J, ∀ x,
      Tendsto (fun k => H' (a k).1 x) atTop (𝓝 (H' i x)) := by
    obtain ⟨a, ha, hlim⟩ := happrox i.1 i.2
    exact ⟨fun k => ⟨⟨i.1, a k⟩, ha k⟩, hlim⟩
  have hs (x : S) : ∃ ν : ProbabilityMeasure S,
      ∀ j : J, D' j x = ∫ y, H' j.1 y ∂(ν : Measure S) := by
    obtain ⟨ν, hν⟩ := hstart x
    exact ⟨ν, fun j => hν j.1.1 ⟨j.1.2, j.2⟩⟩
  obtain ⟨P, hP, hB, hExt, hEq, hId, hLim⟩ :=
    exists_probe_action_of_approximations H' Subtype.val D'
      (fun i => hH i.1 i.2) (fun i => hbound i.1 i.2) (fun j => hD j.1.1 ⟨j.1.2, j.2⟩)
      happ hs
  refine ⟨fun n q => P ⟨n, q⟩, fun n q => hP ⟨n, q⟩, fun n q => hB ⟨n, q⟩,
    fun n q => hExt ⟨⟨n, q.1⟩, q.2⟩, fun n n' q q' => hEq ⟨n, q⟩ ⟨n', q'⟩,
    fun x ν hν n q => hId x ν (fun j => hν j.1.1 ⟨j.1.2, j.2⟩) ⟨n, q⟩, ?_⟩
  intro Ω _ μ _ A X Y hX hY h n q
  obtain ⟨a, ha, hlim⟩ := happrox n q
  let b (k : ℕ) : J := ⟨⟨n, a k⟩, ha k⟩
  have hDb (k : ℕ) (x : S) : ‖D' (b k) x‖ ≤ 1 := by
    rw [← hExt (b k)]
    exact hB (b k).1 x
  exact setIntegral_eq_of_probe_action_tendsto (μ := μ) A hX hY
    (fun k => hH n (a k)) (fun k => hD n ⟨a k, ha k⟩) (fun k => hbound n (a k))
    hDb hlim (hLim ⟨n, q⟩ b hlim) (fun k => h n ⟨a k, ha k⟩)

end FixedTimeAction

end LaguerrePolyaEvolutions
