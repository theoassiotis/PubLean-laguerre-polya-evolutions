module

public import MatrixBougerol.GeneralVectorDynkin
public import LaguerreEvolution.Internal.BoundedProcessExpectation

/-! Genuine Dynkin expectation formula for compact C² tests and continuous
state-dependent coefficients. All bounds and expected-energy inputs are
produced internally. No state moments or generator bounds are assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.GeneralVectorDynkin

namespace MatrixBougerol.CompactTestDynkin

noncomputable def driftTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : (ι → ℝ) → ι → ℝ) (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  vectorPartial f i x*b x i

noncomputable def hessianTerm {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (σ : (ι → ℝ) → ι → α → ℝ) (f : (ι → ℝ) → ℝ) (i j : ι) (x : ι → ℝ) : ℝ :=
  vectorSecondPartial f i j x*∑ a, σ x i a*σ x j a

noncomputable def generator {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (b : (ι → ℝ) → ι → ℝ) (σ : (ι → ℝ) → ι → α → ℝ)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, driftTerm b f i x)+(1/2:ℝ)*∑ i, ∑ j, hessianTerm σ f i j x

lemma continuous_driftTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : (ι → ℝ) → ι → ℝ) (hb : ∀ i, Continuous (fun x => b x i))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i : ι) : Continuous (driftTerm b f i) :=
  (vectorPartial_continuous f hf i).mul (hb i)

lemma continuous_hessianTerm {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (σ : (ι → ℝ) → ι → α → ℝ) (hσ : ∀ i a, Continuous (fun x => σ x i a))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i j : ι) : Continuous (hessianTerm σ f i j) :=
  (vectorSecondPartial_continuous f hf i j).mul (continuous_finsetSum _ fun a _ => (hσ i a).mul (hσ j a))

lemma continuous_generator {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (b : (ι → ℝ) → ι → ℝ) (hb : ∀ i, Continuous (fun x => b x i))
    (σ : (ι → ℝ) → ι → α → ℝ) (hσ : ∀ i a, Continuous (fun x => σ x i a))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) : Continuous (generator b σ f) :=
  (continuous_finsetSum _ fun i _ => continuous_driftTerm b hb f hf i).add
    ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_hessianTerm σ hσ f hf i j).const_mul (1/2:ℝ))

/-- Compact support controls the full genuine generator even when the
continuous drift and diffusion fields have unrestricted growth. -/
lemma hasCompactSupport_generator {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (b : (ι → ℝ) → ι → ℝ) (σ : (ι → ℝ) → ι → α → ℝ)
    (f : (ι → ℝ) → ℝ) (hc : HasCompactSupport f) : HasCompactSupport (generator b σ f) := by
  apply hc.mono'
  intro x hx
  by_contra hxf
  have hd : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hxf
  have hdd : fderiv ℝ (fderiv ℝ f) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hxf ((tsupport_fderiv_subset ℝ) h))
  exact hx (by simp [generator,driftTerm,hessianTerm,vectorPartial,vectorSecondPartial,hd,hdd])

/-- Actual Dynkin expectation identity. All transformed stochastic-integral
energy, bounded generator, observable integrability, and time/expectation
interchange are derived from compact C² support and continuous coefficients. -/
theorem compact_test_dynkin
    {Ω ι α : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a c, a ≠ c → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B c t ω-B c s ω) P)
    (hjoint : ∀ a c, a ≠ c → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω-B a s ω,B c t ω-B c s ω)) inferInstance) (ℱ s) P)
    (b : (ι → ℝ) → ι → ℝ) (σ : (ι → ℝ) → ι → α → ℝ)
    (hb : ∀ i, Continuous (fun x => b x i)) (hσ : ∀ i a, Continuous (fun x => σ x i a))
    (x₀ : ι → ℝ) (X : ℝ≥0 → Ω → ι → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX0 : X 0 =ᵐ[P] fun _ => x₀)
    (hXI : ∀ i T, (fun ω => X T ω i-X 0 ω i-
      ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (X t ω) i a)
        (fun t => (hσ i a).comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (hσ i a).comp hc) T ω)
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (T : ℝ≥0) :
    Integrable (fun ω => f (X T ω)) P ∧
    Integrable (fun ω => ∫ r in Ioc (0:ℝ) (T:ℝ), generator b σ f (X r.toNNReal ω)) P ∧
      (∫ ω, f (X T ω) ∂P) = f x₀+
        ∫ r in Ioc (0:ℝ) (T:ℝ), (∫ ω, generator b σ f (X r.toNNReal ω) ∂P) := by
  classical
  let a := fun t ω i => b (X t ω) i
  let K := fun i u t ω => σ (X t ω) i u
  have ha i : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t :=
    hXc.mono fun _ hc s t => ((hb i).comp (hc.comp continuous_real_toNNReal)).intervalIntegrable s t
  have hKa i u : StronglyAdapted ℱ (K i u) := fun t => (hσ i u).comp_stronglyMeasurable (hXa t)
  have hKc i u : ∀ᵐ ω ∂P, Continuous (fun t => K i u t ω) := hXc.mono fun _ hc => (hσ i u).comp hc
  choose C hC using compact_transformed_coefficient_bounded f hf hc σ hσ
  have hRes := vector_dynkin_residual_of_bound B hB ℱ hBa hind hcross hjoint X a K hXa hXc ha
    hKa hKc hXI f hf C (fun i u => Eventually.of_forall fun ω t => hC i u (X t ω)) T
  have hgc := continuous_generator b hb σ hσ f hf
  obtain ⟨D,hD⟩ := (hasCompactSupport_generator b σ f hc).exists_bound_of_continuous hgc
  let DN : ℝ≥0 := ⟨max D 0,le_max_right _ _⟩
  let G := fun t ω => generator b σ f (X t ω)
  have hGa : StronglyAdapted ℱ G := fun t => hgc.comp_stronglyMeasurable (hXa t)
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := hXc.mono fun _ hx => hgc.comp hx
  have hGb : ∀ᵐ ω ∂P, ∀ t, ‖G t ω‖ ≤ (DN:ℝ) :=
    Eventually.of_forall fun ω t => (hD (X t ω)).trans (le_max_left _ _)
  have hTime := bounded_process_time_expectation G
    (fun t => ((hGa t).mono (ℱ.le t)).aestronglyMeasurable) hGc DN hGb T
  have hIto : itoDriftIntegral f X a K T =ᵐ[P]
      (fun ω => ∫ r in Ioc (0:ℝ) (T:ℝ), G r.toNNReal ω) := by
    filter_upwards [hXc] with ω hx
    have hd i : IntegrableOn (fun r : ℝ => driftTerm b f i (X r.toNNReal ω)) (Ioc 0 (T:ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        (((continuous_driftTerm b hb f hf i).comp (hx.comp continuous_real_toNNReal)).intervalIntegrable 0 T)
    have hh i j : IntegrableOn (fun r : ℝ => hessianTerm σ f i j (X r.toNNReal ω)) (Ioc 0 (T:ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        (((continuous_hessianTerm σ hσ f hf i j).comp (hx.comp continuous_real_toNNReal)).intervalIntegrable 0 T)
    dsimp only [driftTerm] at hd
    dsimp only [hessianTerm] at hh
    dsimp only [itoDriftIntegral,a,K,G,generator,driftTerm,hessianTerm]
    rw [integral_add (integrable_finsetSum _ fun i _ => hd i)
      ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hh i j).const_mul _),
      integral_const_mul,integral_finsetSum _ fun i _ => hd i]
    congr 1
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hh i j]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_finsetSum _ fun j _ => hh i j).symm
  obtain ⟨F,hF⟩ := hc.exists_bound_of_continuous hf.continuous
  have hfInt u : Integrable (fun ω => f (X u ω)) P :=
    (integrable_const (max F 0)).mono'
      ((hf.continuous.comp_stronglyMeasurable ((hXa u).mono (ℱ.le u))).aestronglyMeasurable)
      (Eventually.of_forall fun ω => (hF _).trans (le_max_left _ _))
  have hDriftInt := hTime.1.congr hIto.symm
  have h0 : (∫ ω, f (X 0 ω) ∂P) = f x₀ := by
    rw [integral_congr_ae (hX0.mono fun _ h => congrArg f h)]
    simp
  have hMean := hRes.2
  have hsub : (∫ ω, f (X T ω)-f (X 0 ω) ∂P) =
      (∫ ω, f (X T ω) ∂P)-(∫ ω, f (X 0 ω) ∂P) :=
    integral_sub (hfInt T) (hfInt 0)
  have hsub2 : (∫ ω, f (X T ω)-f (X 0 ω)-itoDriftIntegral f X a K T ω ∂P) =
      (∫ ω, f (X T ω)-f (X 0 ω) ∂P)-(∫ ω, itoDriftIntegral f X a K T ω ∂P) := by
    simpa only [Pi.sub_apply] using integral_sub ((hfInt T).sub (hfInt 0)) hDriftInt
  rw [hsub2,hsub,h0] at hMean
  have hDriftMean : (∫ ω, itoDriftIntegral f X a K T ω ∂P) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), (∫ ω, G r.toNNReal ω ∂P) :=
    (integral_congr_ae hIto).trans hTime.2
  exact ⟨hfInt T,hTime.1,by linarith only [hMean,hDriftMean]⟩

end MatrixBougerol.CompactTestDynkin
