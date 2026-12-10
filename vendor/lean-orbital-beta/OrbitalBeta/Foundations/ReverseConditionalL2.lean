module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! L2 convergence for decreasing conditional expectations. The proof projects
onto increasing orthogonal complements; no full almost-sure convergence is asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations

theorem exists_tendsto_starProjection_of_antitone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : ℕ → Submodule ℝ E) [∀ n, (U n).HasOrthogonalProjection]
    (hU : Antitone U) (x : E) :
    ∃ y : E, Tendsto (fun n => (U n).starProjection x) atTop (𝓝 y) := by
  have hV : Monotone (fun n => (U n)ᗮ) := fun i j hij => Submodule.orthogonal_le (hU hij)
  have h := Submodule.starProjection_tendsto_closure_iSup (fun n => (U n)ᗮ) hV x
  refine ⟨x - (⨆ n, (U n)ᗮ).topologicalClosure.starProjection x, ?_⟩
  have hc : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  simpa only [Submodule.starProjection_orthogonal_val, sub_sub_cancel] using hc.sub h

theorem condExpL2_exists_tendsto_of_antitone {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    (X : Lp ℝ 2 μ) :
    ∃ Y : Lp ℝ 2 μ,
      Tendsto (fun n => (condExpL2 ℝ ℝ (hm n) X : Lp ℝ 2 μ)) atTop (𝓝 Y) := by
  let : ∀ n, Fact (m n ≤ (inferInstance : MeasurableSpace Ω)) := fun n => ⟨hm n⟩
  let U : ℕ → Submodule ℝ (Lp ℝ 2 μ) := fun n => lpMeas ℝ ℝ (m n) 2 μ
  have hU : Antitone U := by
    intro i j hij f hf
    rcases (mem_lpMeas_iff_aestronglyMeasurable.mp hf) with ⟨g, hg, hfg⟩
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨g, hg.mono (hanti hij), hfg⟩
  obtain ⟨Y, hY⟩ := exists_tendsto_starProjection_of_antitone U hU X
  exact ⟨Y, hY⟩

theorem condExp_exists_tendsto_Lp_of_antitone {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∃ Y : Lp ℝ 2 μ,
      Tendsto (fun n => (hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
        (μ[X | m n])) atTop (𝓝 Y) := by
  obtain ⟨Y, hY⟩ := condExpL2_exists_tendsto_of_antitone μ m hm hanti (hX.toLp X)
  have heq (n : ℕ) : (hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
      (μ[X | m n]) = (condExpL2 ℝ ℝ (hm n) (hX.toLp X) : Lp ℝ 2 μ) := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) (hm n)).symm
  exact ⟨Y, by simpa only [heq] using hY⟩

theorem condExp_exists_L2_limit_ae_subsequence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∃ Y : Lp ℝ 2 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
        (μ[X | m n])) atTop (𝓝 Y) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun j => μ[X | m (φ j)] ω) atTop (𝓝 (Y ω)) := by
  obtain ⟨Y, hY⟩ := condExp_exists_tendsto_Lp_of_antitone μ m hm hanti hX
  obtain ⟨φ, hφ, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hY).exists_seq_tendsto_ae
  refine ⟨Y, φ, hφ, hY, ?_⟩
  have heq : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      ((hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
        (μ[X | m n])) ω = μ[X | m n] ω :=
    ae_all_iff.mpr fun n => MemLp.coeFn_toLp _
  filter_upwards [hAE, heq] with ω hω heqω
  simpa only [heqω] using hω

theorem measurable_limUnder_subsequence_of_antitone {Ω : Type*} [MeasurableSpace Ω]
    (m : ℕ → MeasurableSpace Ω) (hanti : Antitone m) (f : ℕ → Ω → ℝ)
    (hf : ∀ n, @Measurable Ω ℝ (m n) inferInstance (f n))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    @Measurable Ω ℝ (⨅ n, m n) inferInstance
      (fun ω => limUnder atTop (fun j => f (φ j) ω)) := by
  apply measurable_iff_comap_le.mpr
  apply le_iInf
  intro N
  apply Measurable.comap_le
  let F : ℕ → Ω → ℝ := fun j ω => if N ≤ φ j then f (φ j) ω else 0
  have hF : ∀ j, @StronglyMeasurable Ω ℝ _ (m N) (F j) := by
    intro j
    by_cases hj : N ≤ φ j
    · have hjm : @Measurable Ω ℝ (m N) inferInstance (f (φ j)) :=
        (hf (φ j)).mono (hanti hj) le_rfl
      simpa only [F, ite_eq_left hj] using hjm.stronglyMeasurable
    · simpa only [F, ite_eq_right hj] using
        (@stronglyMeasurable_const Ω ℝ (m N) _ 0)
  have hL : @Measurable Ω ℝ (m N) inferInstance
      (fun ω => limUnder atTop (fun j => F j ω)) := by
    let : MeasurableSpace Ω := m N
    exact (StronglyMeasurable.limUnder hF).measurable
  have heq : (fun ω => limUnder atTop (fun j => f (φ j) ω)) =
      (fun ω => limUnder atTop (fun j => F j ω)) := by
    funext ω
    unfold limUnder
    apply congrArg Filter.lim
    apply Filter.map_congr
    exact (hφ.eventually (eventually_ge_atTop N)).mono fun j hj => by simp only [F, ite_eq_left hj]
  rw [heq]
  exact hL

theorem condExp_exists_tail_measurable_L2_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∃ g : Ω → ℝ, ∃ hg : MemLp g 2 μ,
      @Measurable Ω ℝ (⨅ n, m n) inferInstance g ∧
      Tendsto (fun n => (hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
        (μ[X | m n])) atTop (𝓝 (hg.toLp g)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ ω ∂μ, Tendsto (fun j => μ[X | m (φ j)] ω) atTop (𝓝 (g ω)) := by
  obtain ⟨Y, φ, hφ, hY, hAE⟩ := condExp_exists_L2_limit_ae_subsequence μ m hm hanti hX
  let g : Ω → ℝ := fun ω => limUnder atTop (fun j => μ[X | m (φ j)] ω)
  have hg : @Measurable Ω ℝ (⨅ n, m n) inferInstance g :=
    measurable_limUnder_subsequence_of_antitone m hanti (fun n => μ[X | m n])
      (fun _ => stronglyMeasurable_condExp.measurable) φ hφ.tendsto_atTop
  have hgY : g =ᵐ[μ] (Y : Ω → ℝ) := hAE.mono fun ω hω => hω.limUnder_eq
  have hglp : MemLp g 2 μ := MemLp.ae_eq hgY.symm (Lp.memLp Y)
  have hclass : hglp.toLp g = Y := by
    apply Lp.ext
    exact hglp.coeFn_toLp.trans hgY
  refine ⟨g, hglp, hg, ?_, φ, hφ, ?_⟩
  · simpa only [hclass] using hY
  · filter_upwards [hAE, hgY] with ω hω heq
    simpa only [heq] using hω

end OrbitalBeta.Foundations
