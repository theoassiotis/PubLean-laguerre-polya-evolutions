import ISDE.Dynamics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.Order.Field

/-! The strong Markov upgrade for a continuous canonical path law. The
proof uses countable upper grids and weak continuity of the transition laws. -/

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ProbabilityTheory Topology

namespace ISDE

section TimeGrid

private noncomputable def upperGridTime (n k : ℕ) : Time :=
  (k : Time) / ((n : Time) + 1)

private noncomputable def upperGridIndex (n : ℕ) (u : Time) : ℕ :=
  Nat.ceil (((n : Time) + 1) * u)

private theorem upperGridIndex_le_iff (n k : ℕ) (u : Time) :
    upperGridIndex n u ≤ k ↔ u ≤ upperGridTime n k := by
  have hn : 0 < (n : Time) + 1 := by positivity
  rw [upperGridIndex, Nat.ceil_le, upperGridTime, le_div_iff₀ hn, mul_comm u]

private theorem upperGridTime_mono (n : ℕ) : Monotone (upperGridTime n) := by
  intro k j h
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

private theorem tendsto_upperGridTime (u : Time) :
    Tendsto (fun n => upperGridTime n (upperGridIndex n u)) atTop (𝓝 u) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : Time) + 1)) atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hu := (tendsto_const_nhds (x := u)).add hε
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · exact fun n => (upperGridIndex_le_iff n _ u).mp le_rfl
  · intro n
    have hn : 0 < (n : Time) + 1 := by positivity
    apply (div_le_iff₀ hn).mpr
    have h := (Nat.ceil_lt_add_one (show 0 ≤ ((n : Time) + 1) * u from zero_le)).le
    calc
      (upperGridIndex n u : Time) ≤ ((n : Time) + 1) * u + 1 := h
      _ = u * ((n : Time) + 1) + 1 := by rw [mul_comm ((n : Time) + 1) u]
      _ = (u + 1 / ((n : Time) + 1)) * ((n : Time) + 1) := by
        rw [add_mul, div_mul_cancel₀ _ hn.ne']

end TimeGrid

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]

/-- Deterministic-time Markov identity on the events of the past, expressed
by the finite measure of the future observation on each event. -/
def MarkovOnPathPast (P : MarkovSemigroup E) (μ : Measure (Path E)) : Prop :=
  ∀ (s t : Time) (A : Set (Path E)), MeasurableSet[pathFiltration s] A →
    (μ.restrict A).map (fun p => p (s+t)) = P.kernel t ∘ₘ (μ.restrict A).map (fun p => p s)

theorem markovOnPathPast_iff_events (P : MarkovSemigroup E) (μ : Measure (Path E)) :
    MarkovOnPathPast P μ ↔
      ∀ (s t : Time) (A : Set (Path E)), MeasurableSet[pathFiltration s] A →
        ∀ B : Set E, MeasurableSet B → μ (A ∩ {p | p (s+t) ∈ B}) =
          ∫⁻ p in A, P.kernel t (p s) B ∂μ := by
  have heval (s t : Time) (A : Set (Path E)) (B : Set E) (hB : MeasurableSet B) :
      ((μ.restrict A).map (fun p => p (s+t))) B = μ (A ∩ {p | p (s+t) ∈ B}) := by
    rw [Measure.map_apply (ContinuousMap.measurable_eval (s+t)) hB,
      Measure.restrict_apply ((ContinuousMap.measurable_eval (s+t)) hB), Set.inter_comm]
    rfl
  have hcomp (s t : Time) (A : Set (Path E)) (B : Set E) (hB : MeasurableSet B) :
      (P.kernel t ∘ₘ (μ.restrict A).map (fun p => p s)) B =
        ∫⁻ p in A, P.kernel t (p s) B ∂μ := by
    rw [Measure.bind_apply hB (P.kernel t).aemeasurable,
      lintegral_map (Kernel.measurable_coe _ hB) (ContinuousMap.measurable_eval s)]
  constructor
  · intro h s t A hA B hB
    rw [← heval s t A B hB, ← hcomp s t A B hB, h s t A hA]
  · intro h s t A hA
    apply Measure.ext
    intro B hB
    rw [heval s t A B hB, hcomp s t A B hB, h s t A hA B hB]

private theorem restrict_kernel_mix {I : Type*} [MeasurableSpace I]
    (Q : Kernel I (Path E)) (ν : Measure I) {A : Set (Path E)} (hA : MeasurableSet A) :
    (Q ∘ₘ ν).restrict A = (Q.restrict hA) ∘ₘ ν := by
  apply Measure.ext
  intro B hB
  rw [Measure.restrict_apply hB, Measure.bind_apply (hB.inter hA) Q.aemeasurable,
    Measure.bind_apply hB (Q.restrict hA).aemeasurable]
  apply lintegral_congr
  intro x
  rw [Kernel.restrict_apply, Measure.restrict_apply hB]

/-- The deterministic-time Markov property is preserved by mixing the initial laws. -/
theorem MarkovOnPathPast.mix {I : Type*} [MeasurableSpace I] {P : MarkovSemigroup E}
    (Q : Kernel I (Path E)) (ν : Measure I) (hQ : ∀ x, MarkovOnPathPast P (Q x)) :
    MarkovOnPathPast P (Q ∘ₘ ν) := by
  intro s t A hA
  have hAb : MeasurableSet A := pathFiltration.le s _ hA
  let ev (u : Time) := fun p : Path E => p u
  have hm (u : Time) : Measurable (ev u) := ContinuousMap.measurable_eval u
  have hκ : (Q.restrict hAb).map (ev (s+t)) = P.kernel t ∘ₖ (Q.restrict hAb).map (ev s) := by
    ext x B hB
    have hx := hQ x s t A hA
    rw [Kernel.comp_apply, Kernel.map_apply _ (hm (s+t)), Kernel.map_apply _ (hm s),
      Kernel.restrict_apply, hx]
  rw [restrict_kernel_mix Q ν hAb, Measure.map_comp _ _ (hm (s+t)),
    Measure.map_comp _ _ (hm s), Measure.comp_assoc, hκ]

private theorem measurable_path_at (r : Path E → Time) (hr : Measurable r) :
    Measurable (fun p : Path E => p (r p)) :=
  (continuous_eval : Continuous (fun q : Path E × Time => q.1 q.2)).measurable.comp
    (measurable_id.prodMk hr)

private theorem gridEvent_measurable (τ : Path E → WithTop Time)
    (hτ : IsStoppingTime pathFiltration τ) (A : Set (Path E))
    (hA : MeasurableSet[hτ.measurableSpace] A) (n k : ℕ) :
    MeasurableSet[pathFiltration (upperGridTime n k)]
      (A ∩ {p | τ p ≠ ⊤ ∧ upperGridIndex n (τ p).untopA = k}) := by
  have hSub (j : ℕ) :
      {p : Path E | τ p ≠ ⊤ ∧ upperGridIndex n (τ p).untopA ≤ j} =
        {p | τ p ≤ (upperGridTime n j : WithTop Time)} := by
    ext p
    change (τ p ≠ ⊤ ∧ upperGridIndex n (τ p).untopA ≤ j) ↔ τ p ≤ (upperGridTime n j : WithTop Time)
    rw [upperGridIndex_le_iff]
    constructor
    · rintro ⟨ht,hj⟩
      exact (WithTop.untopA_le_iff ht).mp hj
    · intro hj
      have ht : τ p ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hj
      exact ⟨ht,(WithTop.untopA_le_iff ht).mpr hj⟩
  cases k with
  | zero =>
    simpa only [← Nat.le_zero, hSub] using (hτ.measurableSet A).mp hA |>.2 (upperGridTime n 0)
  | succ k =>
    have hE : A ∩ {p | τ p ≠ ⊤ ∧ upperGridIndex n (τ p).untopA = k+1} =
        (A ∩ {p | τ p ≤ (upperGridTime n (k+1) : WithTop Time)})
          \ {p | τ p ≤ (upperGridTime n k : WithTop Time)} := by
      rw [← hSub (k+1), ← hSub k]
      ext p
      let j := upperGridIndex n (τ p).untopA
      change (p ∈ A ∧ τ p ≠ ⊤ ∧ j = k+1) ↔
        (p ∈ A ∧ τ p ≠ ⊤ ∧ j ≤ k+1) ∧ ¬(τ p ≠ ⊤ ∧ j ≤ k)
      have hj : j = k+1 ↔ j ≤ k+1 ∧ ¬j ≤ k := by omega
      rw [hj]
      tauto
    rw [hE]
    exact ((hτ.measurableSet A).mp hA |>.2 (upperGridTime n (k+1))).diff
      (pathFiltration.mono (upperGridTime_mono n (Nat.le_succ k)) _
        (hτ.measurableSet_le (upperGridTime n k)))

private theorem integral_kernel_measure (K : Kernel E E) (μ : Measure E) (f : E → ℝ)
    (hf : Integrable f (K ∘ₘ μ)) :
    ∫ y, f y ∂(K ∘ₘ μ) = ∫ x, (∫ y, f y ∂K x) ∂μ := by
  have h := @Kernel.integral_comp PUnit E E ℝ _ _ _ _ () (Kernel.const PUnit μ) K _ f
  rw [Kernel.comp_apply, Kernel.const_apply] at h
  exact h hf

/-- The deterministic-time Markov identity for bounded continuous tests on each past event. -/
theorem markovOnPathPast_integral {P : MarkovSemigroup E} {μ : Measure (Path E)}
    [IsFiniteMeasure μ] (hP : MarkovOnPathPast P μ) (s t : Time)
    (A : Set (Path E)) (hA : MeasurableSet[pathFiltration s] A) (f : E →ᵇ ℝ) :
    ∫ p in A, f (p (s+t)) ∂μ = ∫ p in A, (∫ y, f y ∂P.kernel t (p s)) ∂μ := by
  have hs := ContinuousMap.measurable_eval (Y := E) s
  have ht := ContinuousMap.measurable_eval (Y := E) (s+t)
  let ν := (μ.restrict A).map (fun p : Path E => p s)
  let K := P.kernel t
  letI := P.markov t
  have h₀ := integral_map ht.aemeasurable f.continuous.measurable.aestronglyMeasurable
    (μ := μ.restrict A)
  change (∫ y, f y ∂((μ.restrict A).map (fun p => p (s+t)))) = _ at h₀
  rw [hP s t A hA] at h₀
  rw [← h₀, integral_kernel_measure K ν f (f.integrable _)]
  exact integral_map hs.aemeasurable f.continuous.measurable.stronglyMeasurable.integral_kernel.aestronglyMeasurable

private theorem markovAtUpperGrid {P : MarkovSemigroup E} {μ : Measure (Path E)}
    [IsFiniteMeasure μ] (hP : MarkovOnPathPast P μ) (τ : Path E → WithTop Time)
    (hτ : IsStoppingTime pathFiltration τ) (hfin : ∀ᵐ p ∂μ, τ p ≠ ⊤)
    (A : Set (Path E)) (hA : MeasurableSet[hτ.measurableSpace] A)
    (n : ℕ) (t : Time) (f : E →ᵇ ℝ) :
    let r := fun p => upperGridTime n (upperGridIndex n (τ p).untopA)
    (∫ p in A, f (p (r p+t)) ∂μ) = ∫ p in A, (∫ y, f y ∂P.kernel t (p (r p))) ∂μ := by
  dsimp only
  let r := fun p : Path E => upperGridTime n (upperGridIndex n (τ p).untopA)
  let g := fun x => ∫ y, f y ∂P.kernel t x
  let C (k : ℕ) := A ∩ {p | τ p ≠ ⊤ ∧ upperGridIndex n (τ p).untopA = k}
  have hC (k : ℕ) : MeasurableSet[pathFiltration (upperGridTime n k)] (C k) :=
    gridEvent_measurable τ hτ A hA n k
  have hCb (k : ℕ) : MeasurableSet (C k) := pathFiltration.le _ _ (hC k)
  have hDis : Pairwise (Disjoint on C) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.2.symm.trans hj.2.2)
  have hCover : (⋃ k, C k) =ᵐ[μ] A := by
    filter_upwards [hfin] with p hp
    simp [C,hp,Set.mem_iUnion]
  have hr : Measurable r :=
    (measurable_of_countable (upperGridTime n)).comp
      (Nat.measurable_ceil.comp (measurable_const.mul (WithTop.measurable_untopA.comp hτ.measurable')))
  have hg : StronglyMeasurable g := f.continuous.measurable.stronglyMeasurable.integral_kernel
  letI := P.markov t
  have hgB (x : E) : ‖g x‖ ≤ ‖f‖ := by
    simpa [g] using (norm_integral_le_of_norm_le_const (μ := P.kernel t x)
      (Eventually.of_forall f.norm_coe_le_norm))
  have hleft : Integrable (fun p : Path E => f (p (r p+t))) μ :=
    Integrable.of_bound (f.continuous.measurable.comp
      (measurable_path_at _ (hr.add_const t))).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun p => f.norm_coe_le_norm (p (r p+t)))
  have hright : Integrable (fun p : Path E => g (p (r p))) μ :=
    Integrable.of_bound (hg.measurable.comp (measurable_path_at _ hr)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun p => hgB (p (r p)))
  change (∫ p in A, f (p (r p+t)) ∂μ) = ∫ p in A, g (p (r p)) ∂μ
  rw [← Measure.restrict_congr_set hCover,
    integral_iUnion hCb hDis hleft.integrableOn, integral_iUnion hCb hDis hright.integrableOn]
  apply tsum_congr
  intro k
  have hc : ∀ p ∈ C k, r p = upperGridTime n k := fun p hp => congrArg (upperGridTime n) hp.2.2
  calc
    (∫ p in C k, f (p (r p+t)) ∂μ) = ∫ p in C k, f (p (upperGridTime n k+t)) ∂μ :=
      setIntegral_congr_fun (hCb k) fun p hp => by rw [hc p hp]
    _ = ∫ p in C k, g (p (upperGridTime n k)) ∂μ :=
      markovOnPathPast_integral hP (upperGridTime n k) t (C k) (hC k) f
    _ = ∫ p in C k, g (p (r p)) ∂μ :=
      setIntegral_congr_fun (hCb k) fun p hp => by rw [hc p hp]

/-- Continuous canonical paths with weakly continuous transition kernels
have the strong Markov law for almost surely finite stopping times. -/
theorem MarkovOnPathPast.strongMarkov {P : MarkovSemigroup E} {μ : ProbabilityMeasure (Path E)}
    (hP : MarkovOnPathPast P (μ : Measure _))
    (hCont : ∀ (t : Time) (f : E →ᵇ ℝ), Continuous (fun x => ∫ y, f y ∂P.kernel t x)) :
    StrongMarkovLaw P μ := by
  intro τ hτ hfin t A hA f hf hfB
  let r := fun p => (τ p).untopA
  let ν := (μ : Measure _).restrict A
  let rₙ (n : ℕ) p := upperGridTime n (upperGridIndex n (r p))
  let K := P.kernel t
  letI := P.markov t
  have hr : Measurable r := WithTop.measurable_untopA.comp hτ.measurable'
  have hrₙ (n : ℕ) : Measurable (rₙ n) :=
    (measurable_of_countable (upperGridTime n)).comp
      (Nat.measurable_ceil.comp (measurable_const.mul hr))
  have hMeas : (ν.map (fun p => p (r p+t))) = K ∘ₘ (ν.map (fun p => p (r p))) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    let G := fun x => ∫ y, g y ∂K x
    have hG : Continuous G := hCont t g
    have hG' (x : E) : ‖G x‖ ≤ ‖g‖ := by
      simpa [G] using (norm_integral_le_of_norm_le_const (μ := K x)
        (Eventually.of_forall g.norm_coe_le_norm))
    rw [integral_map (measurable_path_at _ (hr.add_const t)).aemeasurable
      g.continuous.measurable.aestronglyMeasurable,
      integral_kernel_measure K _ g (g.integrable _),
      integral_map (measurable_path_at _ hr).aemeasurable hG.measurable.aestronglyMeasurable]
    have hL : Tendsto (fun n => ∫ p, g (p (rₙ n p+t)) ∂ν) atTop
        (𝓝 (∫ p, g (p (r p+t)) ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
      · exact Eventually.of_forall fun n => (g.continuous.measurable.comp
          (measurable_path_at _ ((hrₙ n).add_const t))).aestronglyMeasurable
      · exact Eventually.of_forall fun n => Eventually.of_forall fun p => g.norm_coe_le_norm _
      · exact integrable_const _
      · exact Eventually.of_forall fun p => (g.continuous.comp p.continuous).continuousAt.tendsto.comp
          ((tendsto_upperGridTime (r p)).add tendsto_const_nhds)
    have hR : Tendsto (fun n => ∫ p, G (p (rₙ n p)) ∂ν) atTop
        (𝓝 (∫ p, G (p (r p)) ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
      · exact Eventually.of_forall fun n => (hG.measurable.comp
          (measurable_path_at _ (hrₙ n))).aestronglyMeasurable
      · exact Eventually.of_forall fun n => Eventually.of_forall fun p => hG' _
      · exact integrable_const _
      · exact Eventually.of_forall fun p => (hG.comp p.continuous).continuousAt.tendsto.comp
          (tendsto_upperGridTime (r p))
    exact tendsto_nhds_unique hL (hR.congr fun n => (markovAtUpperGrid hP τ hτ hfin A hA n t g).symm)
  have hfi : Integrable f (K ∘ₘ (ν.map (fun p => p (r p)))) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hfB)
  have hleft := integral_map (μ := ν) (measurable_path_at _ (hr.add_const t)).aemeasurable
    hf.aestronglyMeasurable
  rw [hMeas, integral_kernel_measure K _ f hfi,
    integral_map (measurable_path_at _ hr).aemeasurable
      hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable] at hleft
  exact hleft.symm

end ISDE
