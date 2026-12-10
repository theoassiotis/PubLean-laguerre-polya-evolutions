module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PathLaw
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Passage from countably selected starts to an actual path law on each
initial event. Only finite observations require a topology. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem tendsto_bounded_lintegral_of_tendsto_ae
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Q : Measure Ω} [IsFiniteMeasure Q]
    (f : E →ᵇ ℝ≥0) {X : ℕ → Ω → E} {Y : Ω → E} (hX : ∀ n, Measurable (X n))
    (hC : ∀ᵐ ω ∂Q, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n => ∫⁻ ω, (f (X n ω) : ℝ≥0∞) ∂Q) atTop
      (𝓝 (∫⁻ ω, (f (Y ω) : ℝ≥0∞) ∂Q)) := by
  have hf : Measurable (fun z => (f z : ℝ≥0∞)) := f.measurable_coe_ennreal_comp
  refine tendsto_lintegral_of_dominated_convergence (fun _ => edist 0 f)
    (fun n => hf.comp (hX n)) ?_ ?_ ?_
  · intro n
    exact ae_of_all _ (fun ω => f.apply_le_edist_zero (X n ω))
  · simpa only [lintegral_const] using ENNReal.mul_ne_top (edist_ne_top 0 f) (measure_ne_top Q univ)
  · filter_upwards [hC] with ω hω
    exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp hω

/-- The countable initial-state mixture identity passes to arbitrary
initial states by convergence in measure on the left and continuity of
deterministic-start finite observations on the right. -/
theorem pathLaw_eq_bind_of_coordinate_limit
    {Ω Ω' A ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [TopologicalSpace A]
    {Q : Measure Ω} [IsFiniteMeasure Q] {P : Measure Ω'} [IsProbabilityMeasure P]
    (Z : A → Ω' → ι → ℝ) (hZ : ∀ a j, Measurable (fun ω => Z a ω j))
    (hLaw : Measurable (fun a => Measure.map (Z a) P))
    (hZlim : ∀ (a : ℕ → A) b, Tendsto a atTop (𝓝 b) → ∀ j,
      TendstoInMeasure P (fun n ω => Z (a n) ω j) atTop (fun ω => Z b ω j))
    (ξ : ℕ → Ω → A) (η : Ω → A) (hξ : ∀ n, Measurable (ξ n)) (hη : Measurable η)
    (hξη : ∀ᵐ ω ∂Q, Tendsto (fun n => ξ n ω) atTop (𝓝 (η ω)))
    (X : ℕ → Ω → ι → ℝ) (Y : Ω → ι → ℝ)
    (hX : ∀ n j, Measurable (fun ω => X n ω j)) (hY : ∀ j, Measurable (fun ω => Y ω j))
    (hXY : ∀ j, TendstoInMeasure Q (fun n ω => X n ω j) atTop (fun ω => Y ω j))
    (hMix : ∀ n, Measure.map (X n) Q =
      (Measure.map (ξ n) Q).bind (fun a => Measure.map (Z a) P)) :
    Measure.map Y Q = (Measure.map η Q).bind (fun a => Measure.map (Z a) P) := by
  let K (a : A) := Measure.map (Z a) P
  have hYm : Measurable Y := Measurable.of_eval hY
  have hXm (n) : Measurable (X n) := Measurable.of_eval (hX n)
  have hZm (a) : Measurable (Z a) := Measurable.of_eval (hZ a)
  have hMass (a) : K a univ = 1 := by
    simp [K, Measure.map_apply (hZm a) MeasurableSet.univ]
  apply ext_of_generate_finite _ (generateFrom_measurableCylinders (α := fun _ : ι => ℝ)).symm
    isPiSystem_measurableCylinders
  · intro D hD
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders D).mp hD
    let obs (w : ι → ℝ) (j : s) := w j.val
    have hObs : Measurable obs := Measurable.of_eval (fun j => measurable_pi_apply j.val)
    have hF : Measure.map obs (Measure.map Y Q) =
        Measure.map obs ((Measure.map η Q).bind K) := by
      apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
      intro f
      let g (w : ι → ℝ) : ℝ≥0∞ := f (obs w)
      have hg : Measurable g := f.measurable_coe_ennreal_comp.comp hObs
      let H (a : A) : ℝ≥0∞ := ∫⁻ w, g w ∂K a
      have hH : Measurable H := Measure.measurable_lintegral hg |>.comp hLaw
      have hBound (a : A) : H a ≤ edist 0 f := by
        calc
          H a ≤ ∫⁻ _w, edist 0 f ∂K a :=
            lintegral_mono (fun w => f.apply_le_edist_zero (obs w))
          _ = _ := by simp [hMass]
      have hHlim (a : ℕ → A) (b : A) (hab : Tendsto a atTop (𝓝 b)) :
          Tendsto (fun n => H (a n)) atTop (𝓝 (H b)) := by
        let L (a : A) : ProbabilityMeasure (s → ℝ) := ⟨Measure.map (obs ∘ Z a) P,
          inferInstanceAs (IsProbabilityMeasure (Measure.map (obs ∘ Z a) P))⟩
        have hCL : TendstoInMeasure P (fun n => obs ∘ Z (a n)) atTop (obs ∘ Z b) :=
          tendstoInMeasure_finite_observations (fun j : s => hZlim a b hab j.val)
        have hL : Tendsto (fun n => L (a n)) atTop (𝓝 (L b)) :=
          (hCL.tendstoInDistribution (fun n => (hObs.comp (hZm (a n))).aemeasurable)).tendsto
        have hfL := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hL f
        have hHL (a : A) : (∫⁻ z, (f z : ℝ≥0∞) ∂(L a : Measure (s → ℝ))) = H a := by
          change (∫⁻ z, (f z : ℝ≥0∞) ∂Measure.map (obs ∘ Z a) P) =
            ∫⁻ w, g w ∂Measure.map (Z a) P
          rw [lintegral_map f.measurable_coe_ennreal_comp
            (hObs.comp (hZm a)), lintegral_map hg (hZm a)]
          rfl
        simpa only [hHL] using hfL
      have hR : Tendsto (fun n => ∫⁻ ω, H (ξ n ω) ∂Q) atTop
          (𝓝 (∫⁻ ω, H (η ω) ∂Q)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun _ => edist 0 f)
          (fun n => hH.comp (hξ n)) (fun n => ae_of_all _ (fun ω => hBound (ξ n ω))) ?_ ?_
        · simpa only [lintegral_const] using
            ENNReal.mul_ne_top (edist_ne_top 0 f) (measure_ne_top Q univ)
        · exact hξη.mono (fun ω hω => hHlim _ _ hω)
      have hQlim : TendstoInMeasure Q (fun n => obs ∘ X n) atTop (obs ∘ Y) :=
        tendstoInMeasure_finite_observations (fun j : s => hXY j.val)
      obtain ⟨ns, hns, hAE⟩ := hQlim.exists_seq_tendsto_ae
      have hA := tendsto_bounded_lintegral_of_tendsto_ae f
        (fun n => hObs.comp (hXm (ns n))) hAE
      change Tendsto (fun n => ∫⁻ ω, g (X (ns n) ω) ∂Q) atTop
        (𝓝 (∫⁻ ω, g (Y ω) ∂Q)) at hA
      have hStep (n : ℕ) : (∫⁻ ω, g (X n ω) ∂Q) = ∫⁻ ω, H (ξ n ω) ∂Q := by
        rw [← lintegral_map hg (hXm n), hMix n, Measure.lintegral_bind hLaw.aemeasurable
          hg.aemeasurable, lintegral_map hH (hξ n)]
      have hEq : (∫⁻ ω, g (Y ω) ∂Q) = ∫⁻ ω, H (η ω) ∂Q := by
        refine tendsto_nhds_unique hA ?_
        simpa only [Function.comp_def, hStep] using hR.comp hns.tendsto_atTop
      rw [lintegral_map f.measurable_coe_ennreal_comp hObs,
        lintegral_map f.measurable_coe_ennreal_comp hObs]
      change (∫⁻ w, g w ∂Measure.map Y Q) = ∫⁻ w, g w ∂(Measure.map η Q).bind K
      rw [lintegral_map hg hYm, Measure.lintegral_bind hLaw.aemeasurable hg.aemeasurable,
        lintegral_map hH hη]
      exact hEq
    have hSmap := congrArg (fun μ : Measure (s → ℝ) => μ S) hF
    rw [show cylinder s S = obs ⁻¹' S by rfl]
    exact (Measure.map_apply hObs hS).symm.trans
      (hSmap.trans (Measure.map_apply hObs hS))
  · rw [Measure.map_apply hYm MeasurableSet.univ, Measure.bind_apply MeasurableSet.univ
      hLaw.aemeasurable]
    simp [Measure.map_apply hη MeasurableSet.univ]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
