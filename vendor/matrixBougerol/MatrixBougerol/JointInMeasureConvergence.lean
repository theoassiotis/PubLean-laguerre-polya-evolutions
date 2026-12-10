module

public import MatrixBougerol.IdentDistribInMeasureLimit
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! Joint convergence in measure and two-model finite-dimensional law
extensionality. These probability lemmas do not assert any SDE solution law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace MatrixBougerol.JointInMeasureConvergence

theorem continuous_comp_tendstoInMeasure
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : ℕ → Ω → E) (g : Ω → E) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hfg : TendstoInMeasure P f atTop g) (C : E → F) (hC : Continuous C) :
    TendstoInMeasure P (fun n ω => C (f n ω)) atTop (fun ω => C (g ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => hC.comp_aestronglyMeasurable (hf n))).mpr
  intro ns hns
  obtain ⟨φ, hφ, hφa⟩ := (hfg.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨φ, hφ, hφa.mono fun ω hω => hC.continuousAt.tendsto.comp hω⟩

theorem prod_tendstoInMeasure
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : ℕ → Ω → E) (g : Ω → E) (h : ℕ → Ω → F) (k : Ω → F)
    (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hh : ∀ n, AEStronglyMeasurable (h n) P)
    (hfg : TendstoInMeasure P f atTop g) (hhk : TendstoInMeasure P h atTop k) :
    TendstoInMeasure P (fun n ω => (f n ω, h n ω)) atTop (fun ω => (g ω, k ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).prodMk (hh n))).mpr
  intro ns hns
  obtain ⟨φ, hφ, hφa⟩ := (hfg.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψa⟩ := (hhk.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [hφa, hψa] with ω hω kω
  exact (hω.comp hψ.tendsto_atTop).prodMk_nhds kω

theorem finite_sum_tendstoInMeasure
    {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → ℕ → Ω → E) (g : ι → Ω → E)
    (hf : ∀ i ∈ s, ∀ n, AEStronglyMeasurable (f i n) P)
    (hfg : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (g i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun ω => ∑ i ∈ s, g i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds) :
        TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : E)) atTop (fun _ => 0))
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      Finset.aestronglyMeasurable_fun_sum _ (fun j hj => hf j hj n))).mpr
    intro ns hns
    obtain ⟨φ, hφ, hφa⟩ := ((hfg i (Finset.mem_insert_self i s)).comp
      hns.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ψ, hψ, hψa⟩ := (hs.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    filter_upwards [hφa, hψa] with ω hω kω
    simpa only [Finset.sum_insert hi, Function.comp_def] using
      (hω.comp hψ.tendsto_atTop).add kω

set_option backward.isDefEq.respectTransparency false in
theorem finite_pi_tendstoInMeasure
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [Fintype ι] (f : ι → ℕ → Ω → ℝ) (g : ι → Ω → ℝ)
    (hf : ∀ i n, AEStronglyMeasurable (f i n) P)
    (hfg : ∀ i, TendstoInMeasure P (f i) atTop (g i)) :
    TendstoInMeasure P (fun n ω i => f i n ω) atTop (fun ω i => g i ω) := by
  classical
  let F : ι → ℕ → Ω → (ι → ℝ) := fun i n ω => Pi.single i (f i n ω)
  let G : ι → Ω → (ι → ℝ) := fun i ω => Pi.single i (g i ω)
  have hsingle (i : ι) : Continuous (fun x : ℝ => (Pi.single i x : ι → ℝ)) :=
    continuous_single (A := fun _ : ι => ℝ) i
  have hFm (i n) : AEStronglyMeasurable (F i n) P :=
    (hsingle i).comp_aestronglyMeasurable (hf i n)
  have hFG (i) : TendstoInMeasure P (F i) atTop (G i) :=
    continuous_comp_tendstoInMeasure (f i) (g i) (hf i) (hfg i)
      (fun x : ℝ => (Pi.single i x : ι → ℝ)) (hsingle i)
  have h := finite_sum_tendstoInMeasure Finset.univ F G (fun i _ => hFm i)
    (fun i _ => hFG i)
  dsimp only [F, G] at h
  simpa only [Finset.univ_sum_single] using h

theorem identDistrib_of_finite_restrictions
    {Ω Ω' ι : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (X : (i : ι) → Ω → E i) (Y : (i : ι) → Ω' → E i)
    (hX : AEMeasurable (fun ω i => X i ω) P)
    (hY : AEMeasurable (fun ω i => Y i ω) Q)
    (hXY : ∀ s : Finset ι, IdentDistrib (fun ω => s.restrict (X · ω))
      (fun ω => s.restrict (Y · ω)) P Q) :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P Q := by
  refine ⟨hX, hY, ?_⟩
  have h := ProbabilityTheory.isProjectiveLimit_map hX
  have hk := ProbabilityTheory.isProjectiveLimit_map hY
  simp_rw [fun s => (hXY s).map_eq] at h
  exact h.unique hk

end MatrixBougerol.JointInMeasureConvergence
