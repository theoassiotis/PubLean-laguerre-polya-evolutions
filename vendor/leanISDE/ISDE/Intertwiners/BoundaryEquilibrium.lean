import ISDE.Intertwiners.LinkDensity

/-! The convergence and uniqueness argument of Theorem 2.10 of
arXiv:2408.00717v2. The finite-level convergence hypothesis is quantified
over coherent families of initial laws, as in (31). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

namespace MarkovSemigroup

variable {E : Type*} [MeasurableSpace E]

/-- The law at a given time with the indicated initial law. -/
noncomputable def lawAfter (P : MarkovSemigroup E) (μ : ProbabilityMeasure E) (t : Time) :
    ProbabilityMeasure E :=
  letI := P.markov t
  (P.kernel t ∘ₘ (μ : Measure E)).toProbabilityMeasure

@[simp]
theorem coe_lawAfter (P : MarkovSemigroup E) (μ : ProbabilityMeasure E) (t : Time) :
    (P.lawAfter μ t : Measure E) = P.kernel t ∘ₘ (μ : Measure E) := rfl

/-- Invariance is equality of the probability law at every time. -/
def IsInvariant (P : MarkovSemigroup E) (μ : ProbabilityMeasure E) : Prop :=
  ∀ t : Time, P.lawAfter μ t = μ

end MarkovSemigroup

/-- Pointwise equilibrium convergence extends to every initial probability by bounded convergence. -/
theorem lawAfter_tendsto_of_point_tendsto {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [PolishSpace E] [LocallyCompactSpace E]
    {Q : MarkovSemigroup E} (hF : IsFeller Q) (m : ProbabilityMeasure E)
    (hPoint : ∀ x, Tendsto (fun t : Time =>
      let _ := Q.markov t
      (Q.kernel t x).toProbabilityMeasure) atTop (𝓝 m)) (ν : ProbabilityMeasure E) :
    Tendsto (Q.lawAfter ν) atTop (𝓝 m) := by
  apply probability_tendsto_of_integral_c0
  intro f
  have he (t : Time) : (∫ y, f y ∂(Q.lawAfter ν t : Measure E)) =
      ∫ x, hF.operator t f x ∂(ν : Measure E) := by
    let _ := Q.markov t
    exact (integral_c0Kernel_measure_comp (Q.kernel t) (hF.1 t) ν f).symm
  simp_rw [he]
  have hConst : (∫ _ : E, (∫ y, f y ∂(m : Measure E)) ∂(ν : Measure E)) =
      ∫ y, f y ∂(m : Measure E) := by simp
  rw [← hConst]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun t => (hF.operator t f).continuous.measurable.aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x =>
      ((hF.operator t f).toBCF.norm_coe_le_norm x).trans (hF.norm_operator_apply_le t f))
    (integrable_const _) (Eventually.of_forall fun x => ?_)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hPoint x) f.toBCF
  change Tendsto (fun t : Time => ∫ y, f y ∂Q.kernel t x) atTop (𝓝 (∫ y, f y ∂(m : Measure E))) at h
  simpa only [hF.operator_apply] using h

namespace ProbabilityBoundary

variable {E : ℕ → Type*} [∀ n, TopologicalSpace (E n)] [∀ n, MeasurableSpace (E n)]
  [∀ n, BorelSpace (E n)] [∀ n, PolishSpace (E n)] [∀ n, LocallyCompactSpace (E n)]
  {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [PolishSpace S]
  [LocallyCompactSpace S] [SigmaCompactSpace S]
  {L : ∀ n, Kernel (E (n+1)) (E n)} (B : ProbabilityBoundary L S)
  (P : ∀ n, MarkovSemigroup (E n))
  (hP : ∀ n t, L n ∘ₖ (P (n+1)).kernel t = (P n).kernel t ∘ₖ L n)
  (hL : ∀ n, PreservesC0 (B.link n))

private theorem lawAfter_link (ν : ProbabilityMeasure S) (t : Time) (n : ℕ) :
    B.link n ∘ₘ ((B.boundaryMarkovSemigroup P hP).lawAfter ν t : Measure S) =
      ((P n).lawAfter ((B.identify ν).val n) t : Measure (E n)) := by
  rw [MarkovSemigroup.coe_lawAfter, Measure.comp_assoc, B.boundaryMarkovSemigroup_intertwines,
    ← Measure.comp_assoc, ← B.identify_apply, MarkovSemigroup.coe_lawAfter]

include hL in
theorem tendsto_boundary_lawAfter (m : CoherentFamily L)
    (hf : ∀ ν : CoherentFamily L, ∀ n,
      Tendsto ((P n).lawAfter (ν.val n)) atTop (𝓝 (m.val n))) (ν : ProbabilityMeasure S) :
    Tendsto ((B.boundaryMarkovSemigroup P hP).lawAfter ν) atTop (𝓝 (B.identify.symm m)) := by
  let Q := B.boundaryMarkovSemigroup P hP
  let μ := B.identify.symm m
  let D := Submodule.span ℝ (B.linkTests hL)
  apply probability_tendsto_of_integral_c0
  intro f
  apply probability_integral_tendsto_of_dense D (B.dense_linkTests hL) _ f
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, a, rfl⟩ := hg
    letI := B.link_markov n
    have hlimit : B.link n ∘ₘ (μ : Measure S) = (m.val n : Measure (E n)) := by
      rw [← B.identify_apply, MeasurableEquiv.apply_symm_apply]
    have ht (t : Time) :
        (∫ x, B.linkOperator hL n a x ∂(Q.lawAfter ν t : Measure S)) =
          ∫ y, a y ∂((P n).lawAfter ((B.identify ν).val n) t : Measure (E n)) := by
      change (∫ x, c0Kernel (B.link n) (hL n) a x ∂(Q.lawAfter ν t : Measure S)) = _
      rw [integral_c0Kernel_measure_comp, B.lawAfter_link P hP ν t n]
    have he : (∫ x, B.linkOperator hL n a x ∂(μ : Measure S)) =
        ∫ y, a y ∂(m.val n : Measure (E n)) := by
      change (∫ x, c0Kernel (B.link n) (hL n) a x ∂(μ : Measure S)) = _
      rw [integral_c0Kernel_measure_comp, hlimit]
    change Tendsto (fun t => ∫ x, B.linkOperator hL n a x ∂(Q.lawAfter ν t : Measure S))
      atTop (𝓝 (∫ x, B.linkOperator hL n a x ∂(μ : Measure S)))
    rw [he]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hf (B.identify ν) n) a.toBCF).congr fun t => (ht t).symm
  | zero =>
    simp only [ZeroAtInftyContinuousMap.zero_apply, integral_zero]
    exact tendsto_const_nhds
  | add u v _ _ hu hv =>
    have hplus (ρ : ProbabilityMeasure S) :
        (∫ x, (u + v) x ∂(ρ : Measure S)) =
          (∫ x, u x ∂(ρ : Measure S)) + ∫ x, v x ∂(ρ : Measure S) :=
      integral_add (u.toBCF.integrable (μ := (ρ : Measure S)))
        (v.toBCF.integrable (μ := (ρ : Measure S)))
    simp only [hplus]
    exact hu.add hv
  | smul r u _ hu =>
    simp only [ZeroAtInftyContinuousMap.smul_apply]
    simpa only [← integral_smul] using hu.const_smul r

include hL in
/-- With (31), the coherent limiting family gives the unique invariant
probability on the boundary, and every initial probability converges to it. -/
theorem boundary_equilibrium (hF : ∀ n, IsFeller (P n)) (m : CoherentFamily L)
    (hf : ∀ ν : CoherentFamily L, ∀ n,
      Tendsto ((P n).lawAfter (ν.val n)) atTop (𝓝 (m.val n))) :
    (∃! μ, (B.boundaryMarkovSemigroup P hP).IsInvariant μ) ∧
      ∀ ν, Tendsto ((B.boundaryMarkovSemigroup P hP).lawAfter ν) atTop (𝓝 (B.identify.symm m)) := by
  let Q := B.boundaryMarkovSemigroup P hP
  let μ := B.identify.symm m
  have hQ : IsFeller Q := B.boundaryMarkovSemigroup_isFeller_of_dense hP hL hF (B.dense_linkTests hL)
  have hconv (ν : ProbabilityMeasure S) : Tendsto (Q.lawAfter ν) atTop (𝓝 μ) :=
    B.tendsto_boundary_lawAfter P hP hL m hf ν
  refine ⟨⟨μ, ?_, ?_⟩, hconv⟩
  · intro s
    letI := Q.markov s
    apply ProbabilityMeasure.toMeasure_injective
    apply measure_ext_of_integral_c0
    intro f
    let f' := hQ.operator s f
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hconv μ) f'.toBCF
    have htop : Tendsto (fun t : Time => t + s) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (show 0 ≤ s from bot_le)) tendsto_id
    have hs := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hconv μ) f.toBCF).comp htop
    have he (t : Time) :
        (∫ x, f' x ∂(Q.lawAfter μ t : Measure S)) = ∫ x, f x ∂(Q.lawAfter μ (t+s) : Measure S) := by
      change (∫ x, c0Kernel (Q.kernel s) (hQ.1 s) f x ∂(Q.lawAfter μ t : Measure S)) = _
      calc
        _ = ∫ x, f x ∂Q.kernel s ∘ₘ (Q.lawAfter μ t : Measure S) :=
          integral_c0Kernel_measure_comp (Q.kernel s) (hQ.1 s) (Q.lawAfter μ t : Measure S) f
        _ = _ := by rw [MarkovSemigroup.coe_lawAfter, Measure.comp_assoc,
          MarkovSemigroup.coe_lawAfter, Q.add]
    have ht' := ht.congr he
    calc
      _ = ∫ x, f' x ∂(μ : Measure S) := (integral_c0Kernel_measure_comp (Q.kernel s) (hQ.1 s) μ f).symm
      _ = _ := tendsto_nhds_unique ht' hs
  · intro ν hν
    have ht : Tendsto (Q.lawAfter ν) atTop (𝓝 ν) := by
      exact tendsto_const_nhds.congr fun t => (hν t).symm
    exact tendsto_nhds_unique ht (hconv ν)

end ProbabilityBoundary

end ISDE
