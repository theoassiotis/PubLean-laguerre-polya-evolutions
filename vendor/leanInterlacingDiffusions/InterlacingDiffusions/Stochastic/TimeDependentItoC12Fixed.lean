module

public import InterlacingDiffusions.Analysis.C12Taylor
public import InterlacingDiffusions.Stochastic.VectorItoWeightedMesh
public import LaguerreEvolution.Internal.UniformTimeWeightSum
import Mathlib.Tactic

/-! Time-dependent Itô calculus with separate time and spatial derivatives.
The spatial stochastic and Stieltjes mesh limits are the already proved
weighted limits. The temporal term uses the ordinary time Riemann sums. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

def timeSpacePair {Ω E : Type*} (X : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : ℝ × E :=
  ((t : ℝ), X t ω)

theorem timeSpacePair_stronglyAdapted {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E)
    (hXa : StronglyAdapted ℱ X) : StronglyAdapted ℱ (timeSpacePair X) :=
  fun t => stronglyMeasurable_const.prodMk (hXa t)

theorem timeSpacePair_continuous {Ω E : Type*} [TopologicalSpace E] (X : ℝ≥0 → Ω → E)
    (ω : Ω) (hXc : Continuous (fun t => X t ω)) :
    Continuous (fun t => timeSpacePair X t ω) :=
  NNReal.continuous_coe.prodMk hXc

def c12TimeWeight {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → ℝ} (J : C12Jets F) (X : ℝ≥0 → Ω → E)
    (t : ℝ≥0) (ω : Ω) : ℝ := J.time t (X t ω)

def c12LinearWeight {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ℝ} (J : C12Jets F)
    (X : ℝ≥0 → Ω → ι → ℝ) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  J.partial i t (X t ω)

def c12QuadraticWeight {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ℝ} (J : C12Jets F)
    (X : ℝ≥0 → Ω → ι → ℝ) (i j : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  J.secondPartial i j t (X t ω)

def c12TimeIntegral {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → ℝ} (J : C12Jets F) (X : ℝ≥0 → Ω → E) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (T : ℝ), c12TimeWeight J X r.toNNReal ω

/-- The remainder after subtracting the actual first- and second-order mesh sums. -/
def c12ItoMeshRemainder {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ℝ} (J : C12Jets F)
    (X : ℝ≥0 → Ω → ι → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  J.meshRemainder (fun k => (uniformItoTime T n k : ℝ))
    (fun k => X (uniformItoTime T n k) ω) (n + 1)

set_option backward.isDefEq.respectTransparency false in
theorem timeDependent_ito_C12_bounded_finiteVariation_fixedTime {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (F : ℝ → (ι → ℝ) → ℝ) (J : C12Jets F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖c12LinearWeight J X i t ω‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖c12QuadraticWeight J X i j t ω‖ ≤ (C₂ : ℝ))
    (T : ℝ≥0) :
    ∃ H : ι → predictableL2Closure ℱ P,
      (∀ i, ((H i).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => c12LinearWeight J X i t ω * K t ω i) T) ∧
      (fun ω => F T (X T ω) - F 0 (X 0 ω)) =ᵐ[P] fun ω =>
        (∑ i, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H i) ω) +
        (∑ i, spatialVariationIntegral a (c12LinearWeight J X) kL kU T i ω) +
        c12TimeIntegral J X T ω +
        (1 / 2 : ℝ) * (∑ i, spatialQuadraticIntegral K (c12QuadraticWeight J X) T i ω) := by
  classical
  let L := c12LinearWeight J X
  let W := c12QuadraticWeight J X
  have hPa := timeSpacePair_stronglyAdapted ℱ X hXa
  have hPc := hXc.mono fun ω hc => timeSpacePair_continuous X ω hc
  have hLa (i) : StronglyAdapted ℱ (L i) := fun t =>
    (J.continuous_partial i).comp_stronglyMeasurable (hPa t)
  have hWa (i j) : StronglyAdapted ℱ (W i j) := fun t =>
    (J.continuous_secondPartial i j).comp_stronglyMeasurable (hPa t)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) :=
    hPc.mono fun _ hc => (J.continuous_partial i).comp hc
  have hWc (i j) : ∀ᵐ ω ∂P, Continuous (fun t => W i j t ω) :=
    hPc.mono fun _ hc => (J.continuous_secondPartial i j).comp hc
  obtain ⟨H, hH, hS, hQ, hV⟩ := vectorIto_weighted_mesh_limits B hB ℱ hBa hind hcross hjoint
    X a K hXa ha hKa hKc C hKb kL kU hkL hkU hXI L W hLa hWa hLc hWc C₁ C₂
    (fun i => h₁.mono fun _ hh t => hh t i) (fun i j => h₂.mono fun _ hh t => hh t i j) T
  have hST : ∀ᵐ ω ∂P, Tendsto (fun n => uniformTimeWeightSum (c12TimeWeight J X) T n ω)
      atTop (𝓝 (c12TimeIntegral J X T ω)) :=
    hPc.mono fun ω hc => uniformTimeWeightSum_tendsto (c12TimeWeight J X) T ω
      (J.continuous_time.comp hc)
  obtain ⟨φ, hφ, hSa⟩ := hS.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQa⟩ := (hQ.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  have hRT : TendstoInMeasure P (c12ItoMeshRemainder J X T) atTop (fun _ => 0) :=
    J.meshRemainder_tendstoInMeasure X (fun t => (hXa t).mono (ℱ.le t)) hXc T _
      (by simpa only [spatialMeshIncrement] using hV)
  obtain ⟨χ, hχ, hRa⟩ := (hRT.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  let ns := (φ ∘ ψ) ∘ χ
  refine ⟨H, hH, ?_⟩
  filter_upwards [hSa, hQa, hRa, hST] with ω hs hq hr ht
  have hl := (((hs.comp (hψ.comp hχ).tendsto_atTop).add
    (ht.comp ((hφ.comp hψ).comp hχ).tendsto_atTop)).add
      ((hq.comp hχ.tendsto_atTop).const_mul (1 / 2 : ℝ))).add hr
  have he (n) : F T (X T ω) - F 0 (X 0 ω) =
      ((∑ i, spatialLinearMesh X L T i n ω) +
        uniformTimeWeightSum (c12TimeWeight J X) T n ω +
        (1 / 2 : ℝ) * (∑ i, ∑ j, spatialBilinearMesh X W T i j n ω)) +
        c12ItoMeshRemainder J X T n ω := by
    have hm := J.mesh_identity (fun k => (uniformItoTime T n k : ℝ))
      (fun k => X (uniformItoTime T n k) ω) (n + 1)
    rw [uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero] at hm
    have hlin : (∑ k ∈ Finset.range (n + 1), ∑ i,
        (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
          J.partial i (uniformItoTime T n k) (X (uniformItoTime T n k) ω)) =
        ∑ i, spatialLinearMesh X L T i n ω := by
      rw [Finset.sum_comm]
      simp only [spatialLinearMesh, spatialMeshIncrement, L, c12LinearWeight, mul_comm]
    have hquad : (∑ k ∈ Finset.range (n + 1), ∑ i, ∑ j,
        (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
        (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j) *
          J.secondPartial i j (uniformItoTime T n k) (X (uniformItoTime T n k) ω)) =
        ∑ i, ∑ j, spatialBilinearMesh X W T i j n ω := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [spatialBilinearMesh, spatialMeshIncrement, W, c12QuadraticWeight, mul_comm]
    rw [hlin, hquad, add_comm (∑ k ∈ Finset.range (n + 1), _)] at hm
    exact hm
  have hc := hl.congr' (Filter.Eventually.of_forall fun n => (he (ns n)).symm)
  have h := tendsto_nhds_unique tendsto_const_nhds hc
  simpa only [add_zero, Finset.sum_add_distrib] using h

end InterlacingDiffusions.Stochastic
