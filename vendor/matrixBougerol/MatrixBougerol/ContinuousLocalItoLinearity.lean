module

public import MatrixBougerol.FiniteLinearItoAssembly
public import MatrixBougerol.ContinuousLocalItoLocality

/-!
# Finite deterministic linearity of the actual continuous local integral

Arbitrary continuous adapted integrands are localized simultaneously by a
pathwise compact-prefix bound. Their actual bounded clipped integral
families are assembled by the proved finite-dimensional terminal isometry
linearity. No amplitude bound or expected-energy assumption is placed on
the original integrands.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteLinearItoAssembly

namespace MatrixBougerol.ContinuousLocalItoLinearity

theorem finiteLinearProcess_adapted {α Ω : Type*} [Fintype α]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (c : α → ℝ)
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ i, StronglyAdapted ℱ (K i)) :
    StronglyAdapted ℱ (finiteLinearProcess c K) := by
  intro t
  exact Finset.stronglyMeasurable_fun_sum Finset.univ
    (fun i _ => (hKa i t).const_mul (c i))

theorem finiteLinearProcess_continuous {α Ω : Type*} [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (c : α → ℝ)
    (K : α → ℝ≥0 → Ω → ℝ)
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K i t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => finiteLinearProcess c K t ω) := by
  filter_upwards [ae_all_iff.mpr hKc] with ω hω
  exact continuous_finsetSum Finset.univ (fun i _ => (hω i).const_mul (c i))

/-- Real finite deterministic linearity, on one full-measure event for all
times, for arbitrary continuous adapted integrands. -/
theorem continuousLocalIto_finite_linear {α Ω : Type*} [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (c : α → ℝ) (K : α → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ i, StronglyAdapted ℱ (K i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K i t ω)) :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBa hind (finiteLinearProcess c K)
        (finiteLinearProcess_adapted ℱ c K hKa) (finiteLinearProcess_continuous c K hKc) t ω =
          ∑ i, c i * continuousLocalIto hB ℱ hBa hind (K i) (hKa i) (hKc i) t ω := by
  classical
  choose I hIf hchar using fun i => (continuousLocalIto_spec hB ℱ hBa hind (K i) (hKa i) (hKc i)).2.2
  let Kn := fun (n : ℕ) i t ω => realAmplitudeClip n (K i t ω)
  have hna (n : ℕ) (i : α) : StronglyAdapted ℱ (Kn n i) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa i t)
  have hnc (n : ℕ) (i : α) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n i t ω) :=
    (hKc i).mono fun _ h => (realAmplitudeClip_continuous n).comp h
  let L := fun n => finiteLinearProcess c (Kn n)
  let N := fun n => finiteLinearProcess c (fun i => I i n)
  let C : ℕ → ℝ≥0 := fun n =>
    ⟨∑ i, ‖c i‖ * (n : ℝ), Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)⟩
  have hLa (n : ℕ) : StronglyAdapted ℱ (L n) :=
    finiteLinearProcess_adapted ℱ c (Kn n) (hna n)
  have hLc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => L n t ω) :=
    finiteLinearProcess_continuous c (Kn n) (hnc n)
  have hLb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖L n t ω‖ ≤ (C n : ℝ) := by
    apply Eventually.of_forall
    intro ω t
    change ‖∑ i, c i * realAmplitudeClip n (K i t ω)‖ ≤ ∑ i, ‖c i‖ * (n : ℝ)
    calc
      _ ≤ ∑ i, ‖c i * realAmplitudeClip n (K i t ω)‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (realAmplitudeClip_bound n (K i t ω)) (norm_nonneg _)
  have hNf (n : ℕ) := finite_linear_process_properties ℱ c (fun i => I i n)
    (fun i => (hIf i n).2.1) (fun i => (hIf i n).2.2.1)
    (fun i => (hIf i n).2.2.2.1)
  have hNH (n : ℕ) := finite_linear_ito_terminal hB.toIsPreBrownianReal ℱ hBa hind
    c (Kn n) (fun i => I i n) (fun i T => (hIf i n).2.2.2.2 T)
  have hloc (n : ℕ) := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind
    (finiteLinearProcess c K) (finiteLinearProcess_adapted ℱ c K hKa)
    (finiteLinearProcess_continuous c K hKc)
    (L n) (hLa n) (hLc n) (C n) (hLb n) (N n) (hNf n).2.2.1 (hNH n)
  filter_upwards [ae_all_iff.mpr hKc, ae_all_iff.mpr hchar, ae_all_iff.mpr hloc]
    with ω hKω hcharω hlocω
  intro T
  have hsumc : Continuous (fun t => ∑ i, ‖K i t ω‖) :=
    continuous_finsetSum Finset.univ (fun i _ => (hKω i).norm)
  obtain ⟨D, hD⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hsumc.continuousOn
  let n : ℕ := ⌈D⌉₊
  have hb (i : α) (s : ℝ≥0) (hs : s ≤ T) : ‖K i s ω‖ ≤ (n : ℝ) := by
    have hsingle : ‖K i s ω‖ ≤ ∑ j, ‖K j s ω‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (K j s ω)) (Finset.mem_univ i)
    have hnorm : (∑ j, ‖K j s ω‖) ≤ ‖∑ j, ‖K j s ω‖‖ := by
      simpa only [Real.norm_eq_abs] using le_abs_self (∑ j, ‖K j s ω‖)
    exact hsingle.trans (hnorm.trans ((hD s ⟨bot_le, hs⟩).trans (Nat.le_ceil D)))
  have hprefix (s : ℝ≥0) (hs : s ≤ T) : finiteLinearProcess c K s ω = L n s ω := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Kn]
    rw [realAmplitudeClip_eq_of_bound n (K i s ω) (hb i s hs)]
  apply (hlocω n T hprefix T le_rfl).trans
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x : ℝ => c i * x) (hcharω i T n (hb i) T le_rfl).symm

end MatrixBougerol.ContinuousLocalItoLinearity
