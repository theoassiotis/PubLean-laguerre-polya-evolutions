module

public import LaguerreEvolution.Internal.FiniteEnergyVectorItoFormula
public import LaguerreEvolution.Internal.CompactVectorCutoff
public import LaguerreEvolution.Internal.LocalItoLocality
import Mathlib.Tactic

/-! Actual vector Itô formula for C² functions with finite gradient-noise energy. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
namespace LaguerreGeneral.Internal
set_option backward.isDefEq.respectTransparency false in
lemma vector_ito_C2_locally_finiteEnergy {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i))
    (hXI : ∀ i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) T ∧
      (fun ω => X T ω i-X 0 ω i-∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (henergy : ∀ i T, Integrable (fun z =>
      horizonIntegrand (fun t ω => vectorPartial f i (X t ω)*K t ω i) T z^2)
        (volume.prod P)) :
    ∃ I : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) ∧ (∀ t, MemLp (I i t) 2 P) ∧
        ∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => vectorPartial f i (X t ω)*K t ω i) T ∧
          I i T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ᵐ ω ∂P, ∀ T, f (X T ω)-f (X 0 ω) =
        (∑ i, I i T ω) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω)*a r.toNNReal ω i) +
        (1/2 : ℝ)*(∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial f i i (X r.toNNReal ω)*K r.toNNReal ω i^2) := by
  classical
  have hcut (n : ℕ) := exists_C2_vector_bounded_cutoff f hf (n : ℝ≥0)
  choose g hgc hgs hcaps hjet using hcut
  choose C₁ C₂ h₁ h₂ using hcaps
  have hbounded (n : ℕ) := vector_ito_C2_finiteEnergy B hB ℱ hBa hind hcross hjoint
    X a K hXa hXc ha hKa hKc hXI (g n) (hgc n) (C₁ n) (C₂ n) (h₁ n) (h₂ n)
  choose N hN hF using hbounded
  let L := fun i t ω => vectorPartial f i (X t ω)*K t ω i
  have hLa (i) : StronglyAdapted ℱ (L i) := fun t =>
    ((vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)).mul (hKa i t)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) := by
    filter_upwards [hXc,hKc i] with ω hx hk
    exact ((vectorPartial_continuous f hf i).comp hx).mul hk
  let I := fun i => continuousLocalIto (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i)
  have hIa (i) : StronglyAdapted ℱ (I i) :=
    (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i)).1
  have hIc (i) : ∀ᵐ ω ∂P, Continuous (fun t => I i t ω) :=
    (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i)).2.1
  let Ln := fun n i t ω => vectorPartial (g n) i (X t ω)*K t ω i
  have hLna (n i) : StronglyAdapted ℱ (Ln n i) := fun t =>
    ((vectorPartial_continuous (g n) (hgc n) i).comp_stronglyMeasurable (hXa t)).mul (hKa i t)
  have hLnc (n i) : ∀ᵐ ω ∂P, Continuous (fun t => Ln n i t ω) := by
    filter_upwards [hXc,hKc i] with ω hx hk
    exact ((vectorPartial_continuous (g n) (hgc n) i).comp hx).mul hk
  have hNe (n i) : ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto (hB i) ℱ (hBa i) (hind i) (Ln n i) (hLna n i) (hLnc n i) t ω = N n i t ω := by
    apply continuous_process_indistinguishable _ _
      (continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i) (Ln n i) (hLna n i) (hLnc n i)).2.1
      (hN n i).2.2.1
    intro T
    obtain ⟨H,hH,hNI⟩ := (hN n i).2.2.2.2 T
    exact (continuousLocalIto_eq_own_terminal (hB i) ℱ (hBa i) (hind i)
      (Ln n i) (hLna n i) (hLnc n i) T H hH).trans hNI.symm
  have hloc (n i) := LocalItoLocality.continuousLocalIto_prefix_locality
    (hB i) ℱ (hBa i) (hind i) (L i) (Ln n i) (hLa i) (hLna n i) (hLc i) (hLnc n i)
  refine ⟨I,fun i => ⟨hIa i,
    continuousLocalIto_martingale_of_finiteEnergy (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i) (henergy i),
    hIc i,(fun T => continuousLocalIto_memLp_of_finiteEnergy
      (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i) T (henergy i T)),
    continuousLocalIto_own_terminal_of_finiteEnergy
      (hB i) ℱ (hBa i) (hind i) (L i) (hLa i) (hLc i) (henergy i)⟩,?_⟩
  filter_upwards [hXc,ae_all_iff.mpr hF,
    ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (hNe n)),
    ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (hloc n))] with ω hx hFω hNeω hlocω
  intro T
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hx.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hb (s : ℝ≥0) (hs : s ≤ T) : ‖X s ω‖ ≤ (n : ℝ) :=
    (hC s ⟨bot_le,hs⟩).trans (Nat.le_ceil C)
  have hIe (i) : I i T ω=N n i T ω := by
    apply (hlocω n i T (fun s hs => ?_) T le_rfl).trans (hNeω n i T)
    dsimp only [L,Ln]
    rw [(hjet n (X s ω) (hb s hs)).2.1 i]
  have hDrift (i) : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorPartial (g n) i (X r.toNNReal ω)*a r.toNNReal ω i) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω)*a r.toNNReal ω i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [(hjet n _ (hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).2.1 i]
  have hQuad (i) : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      vectorSecondPartial (g n) i i (X r.toNNReal ω)*K r.toNNReal ω i^2) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial f i i (X r.toNNReal ω)*K r.toNNReal ω i^2 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [(hjet n _ (hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))).2.2 i i]
  have h := hFω n T
  rw [(hjet n _ (hb T le_rfl)).1,(hjet n _ (hb 0 bot_le)).1] at h
  simpa only [hDrift,hQuad,← hIe] using h
end LaguerreGeneral.Internal
