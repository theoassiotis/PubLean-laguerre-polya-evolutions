module

public import MatrixBougerol.MultiplicativeReversalItoSource
public import MatrixBougerol.MultiplicativeMeshCovariation
public import MatrixBougerol.MultiplicativeReverseAdaptation
public import MatrixBougerol.MultiplicativePrefixUniqueness
public import MatrixBougerol.WNaturalVariationConstructionMatrices
public import MatrixBougerol.MultiplicativeDriverIndependence
public import MatrixBougerol.MultiplicativeLawTransport

/-! Closed fixed-horizon multiplicative reversal from the paper's real
Brownian coordinates. Actual forward solutions and inverses are constructed;
reverse adaptation, mixed variation, and the reverse SDE are all proved
internally. The raw reversed ratio is identified only on the fixed prefix. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MultiplicativeReversalIto
open MatrixBougerol.MultiplicativeReverseAdaptation MatrixBougerol.ReverseBrownianFiltration
open MatrixBougerol.WNaturalVariationConstructionMatrices MatrixBougerol.NaturalFiltrationItoTransfer

namespace MatrixBougerol.MultiplicativeReversalLaw

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Reusable genuine prefix reversal for arbitrary supplied forward source
matrices. Reverse adaptation and mixed variation are derived inside this
proof. The produced global comparison process is adapted to the reversed
driver's original natural filtration, before augmentation is used for the
pathwise comparison. No comparison law or negative-drift solution is supplied. -/
theorem exists_multiplicative_reverse_prefix
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable (W a t)) (hpath : iIndepFun (fun a ω t => W a t ω) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω-W a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => W a t ω-W a s ω) (fun ω => W b t ω-W b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (W a t ω-W a s ω,W b t ω-W b s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hKa : StronglyAdapted ℱ K)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j t, (fun ω => matrixEntryCoordinate M r i j t ω-matrixEntryCoordinate M r i j 0 ω-
      ∫ u in Ioc (0:ℝ) (t:ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j t)
    (hMK : ∀ᵐ ω ∂P, ∀ t, M t ω*K t ω=1)
    (hKM : ∀ᵐ ω ∂P, ∀ t, K t ω*M t ω=1) (T : ℝ≥0) :
    let R := ReverseBrownianFiltration.reverseDriver W T
    let hR := reverseDriver_isBrownian hW T
    let mR := reverseDriver_measurable mW T
    let hRpath := reverseDriver_path_indep hpath T
    ∃ Mhat : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMhata : StronglyAdapted (naturalFiltration mR) Mhat,
    ∃ hMhatc : ∀ᵐ ω ∂P, Continuous (fun t => Mhat t ω),
      (Mhat 0 =ᵐ[P] fun _ => 1) ∧
      (∀ r i j t, (fun ω => matrixEntryCoordinate Mhat r i j t ω-matrixEntryCoordinate Mhat r i j 0 ω-
        ∫ u in Ioc (0:ℝ) (t:ℝ), matrixEntryCoordinate (fun t ω => (-ν) • Mhat t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue R hR (naturalFiltration mR) (stronglyAdapted_coordinate mR)
          (native_increment_indep R hR mR hRpath) forwardDiffusion continuous_forwardDiffusion Mhat hMhata hMhatc r i j t) ∧
      (∀ᵐ ω ∂P, ∀ u ≤ T, K T ω*M (T-u) ω=Mhat u ω) := by
  dsimp only
  let R := ReverseBrownianFiltration.reverseDriver W T
  have hR := reverseDriver_isBrownian hW T
  have mR := reverseDriver_measurable mW T
  have hRpath := reverseDriver_path_indep hpath T
  obtain ⟨Mhat,_Khat,hMhata,_hKhata,hMhatc,_hKhatc,hhat0,_hhatinv,hMhatI,_hKhatI,_hKhatAI⟩ :=
    exists_W_natural_source_matrices R hR mR hRpath (-ν)
  let 𝒢 := reverseAugmentedFiltration (P := P) mW T
  have hRa := reverseDriver_adapted_augmented (P := P) mW T
  have hindR a s t (hst : s ≤ t) := reverse_increment_indep_augmented hW mW hpath T a hst
  have hcrossR a b hab s t (_ : s ≤ t) := reverse_distinct_increment_indep hpath T a b hab s t
  have hjointR a b (_ : a ≠ b) s t (hst : s ≤ t) :=
    reverse_pair_increment_indep_augmented hW mW hpath T a b hst
  have hNa : StronglyAdapted 𝒢 (reverseProcess (K T) M T) := by
    change StronglyAdapted (reverseAugmentedFiltration (P := P) mW T)
      (fun u ω => K T ω*M (T-u) ω)
    rw [← reverseMultiplicative_eq_unclipped M K T]
    exact reverseMultiplicative_stronglyAdapted W hW mW hpath ℱ hWa hind hcross hjoint
      ν M K hMa hKa hMc hMI hMK hKM T
  have hNc := reverseProcess_continuous (K T) M hMc T
  have hQ u (hu : u ≤ T) :=
    MultiplicativeMeshCovariation.multiplicative_mixedSum_tendstoInMeasure_zero W hW ℱ hWa hind
      hcross hjoint ν M hMa hMc hMI (T-u) u
  have hrev := source_multiplicative_reverse_sde W hW ℱ hWa hind ν M hMa hMc hMI (K T) T
    𝒢 hRa hindR hNa (fun u hu => by simpa only [driverMatrix_directions] using hQ u hu)
  have hNa0 : reverseProcess (K T) M T 0 =ᵐ[P] fun _ => 1 := by
    filter_upwards [hKM] with ω h
    simpa only [reverseProcess, MultiplicativeReversalMesh.reverseMatrix, tsub_zero] using h T
  have hMhatA : StronglyAdapted 𝒢 Mhat := stronglyAdapted_transfer mR 𝒢 hRa Mhat hMhata
  have htransfer := MultiplicativeDriverIndependence.forward_integral_transfer R hR mR 𝒢 hRa hindR
    Mhat hMhata hMhatc
  have hMhatAug r i j t := (hMhatI r i j t).trans
    (htransfer.mono fun _ h => h t r i j)
  have heq := MultiplicativePrefixUniqueness.multiplicative_prefix_pathwise_unique hR 𝒢 hRa hindR
    hcrossR hjointR (-ν) T (reverseProcess (K T) M T) Mhat hNa hMhatA hNc hMhatc hNa0
    (hhat0.mono fun _ h => h.1)
    (fun r i j u hu => hrev.mono fun _ h => h u hu r i j)
    (fun r i j u _ => hMhatAug r i j u)
  exact ⟨Mhat,hMhata,hMhatc,hhat0.mono (fun _ h => h.1),hMhatI,heq⟩

/-- Closed source construction for the fixed-horizon matrix reversal in
Lemma 2.1. There is no supplied SDE solution, inverse, reverse adaptation,
quadratic-variation limit, or law premise. The actual global reverse-driven
solution has parameter `-ν`; equality of the raw reverse ratio is prefix-only. -/
theorem exists_multiplicative_reversal
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable (W a t)) (hpath : iIndepFun (fun a ω t => W a t ω) P)
    (ν : ℝ) (T : ℝ≥0) :
    let ℱ := naturalFiltration mW
    let hWa := stronglyAdapted_coordinate mW
    let hind := native_increment_indep W hW mW hpath
    let R := ReverseBrownianFiltration.reverseDriver W T
    let hR := reverseDriver_isBrownian hW T
    let mR := reverseDriver_measurable mW T
    let hRpath := reverseDriver_path_indep hpath T
    let ℱR := naturalFiltration mR
    let hRa := stronglyAdapted_coordinate mR
    let hindR := native_increment_indep R hR mR hRpath
    ∃ M K Mhat Mminus : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMa : StronglyAdapted ℱ M,
    ∃ _hKa : StronglyAdapted ℱ K,
    ∃ hMhata : StronglyAdapted ℱR Mhat,
    ∃ hMminusa : StronglyAdapted ℱ Mminus,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ hMhatc : ∀ᵐ ω ∂P, Continuous (fun t => Mhat t ω),
    ∃ hMminusc : ∀ᵐ ω ∂P, Continuous (fun t => Mminus t ω),
      (∀ᵐ ω ∂P, M 0 ω=1 ∧ K 0 ω=1 ∧ Mhat 0 ω=1 ∧ Mminus 0 ω=1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω) ∧ M t ω*K t ω=1 ∧ K t ω*M t ω=1 ∧ K t ω=(M t ω)⁻¹) ∧
      (∀ r i j t, (fun ω => matrixEntryCoordinate M r i j t ω-matrixEntryCoordinate M r i j 0 ω-
        ∫ u in Ioc (0:ℝ) (t:ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j t) ∧
      (∀ r i j t, (fun ω => matrixEntryCoordinate Mhat r i j t ω-matrixEntryCoordinate Mhat r i j 0 ω-
        ∫ u in Ioc (0:ℝ) (t:ℝ), matrixEntryCoordinate (fun t ω => (-ν) • Mhat t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue R hR ℱR hRa hindR forwardDiffusion continuous_forwardDiffusion Mhat hMhata hMhatc r i j t) ∧
      (∀ r i j t, (fun ω => matrixEntryCoordinate Mminus r i j t ω-matrixEntryCoordinate Mminus r i j 0 ω-
        ∫ u in Ioc (0:ℝ) (t:ℝ), matrixEntryCoordinate (fun t ω => (-ν) • Mminus t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion Mminus hMminusa hMminusc r i j t) ∧
      (∀ᵐ ω ∂P, ∀ u ≤ T, K T ω*M (T-u) ω=Mhat u ω) ∧
      IdentDistrib
        (fun ω => ((fun t => Mhat t ω), (fun p : (n × n × Bool) × ℝ≥0 => R p.1 p.2 ω)))
        (fun ω => ((fun t => Mminus t ω), (fun p : (n × n × Bool) × ℝ≥0 => W p.1 p.2 ω))) P P ∧
      IdentDistrib
        (fun ω (u : Iic T) => K T ω*M (T-u.1) ω)
        (fun ω (u : Iic T) => Mminus u.1 ω) P P := by
  dsimp only
  let ℱ := naturalFiltration mW
  have hWa := stronglyAdapted_coordinate mW
  have hind := native_increment_indep W hW mW hpath
  have hcross a b hab s t (_ : s ≤ t) := distinct_increment_indepFun hpath a b hab s t
  have hjoint a b (_ : a ≠ b) s t (hst : s ≤ t) :=
    pair_increment_indep_past (fun a => (hW a).toIsPreBrownianReal) mW hpath a b hst
  let R := ReverseBrownianFiltration.reverseDriver W T
  have hR := reverseDriver_isBrownian hW T
  have mR := reverseDriver_measurable mW T
  have hRpath := reverseDriver_path_indep hpath T
  obtain ⟨M,K,hMa,hKa,hMc,_hKc,h0,hinv,hMI,_hKI,_hKAI⟩ :=
    exists_W_natural_source_matrices W hW mW hpath ν
  have hMK := hinv.mono fun _ h t => (h t).2.1
  have hKM := hinv.mono fun _ h t => (h t).2.2.1
  obtain ⟨Mhat,hMhata,hMhatc,hhat0,hMhatI,heq⟩ :=
    exists_multiplicative_reverse_prefix W hW mW hpath ℱ hWa hind hcross hjoint
      ν M K hMa hKa hMc hMI hMK hKM T
  obtain ⟨Mminus,_Kminus,hMminusa,_hKminusa,hMminusc,_hKminusc,hminus0,_hminusinv,hMminusI,_hKminusI,_hKminusAI⟩ :=
    exists_W_natural_source_matrices W hW mW hpath (-ν)
  have hlaw := MultiplicativeLawTransport.natural_multiplicative_solution_joint_identDistrib
    R hR mR hRpath W hW mW hpath (-ν) Mhat Mminus hMhata hMminusa hMhatc hMminusc
    hhat0 (hminus0.mono fun _ h => h.1) hMhatI hMminusI
  have hlawPrefix := hlaw.comp (show Measurable
      (fun z : (ℝ≥0 → Matrix n n ℂ) × (((n × n × Bool) × ℝ≥0) → ℝ) =>
        fun u : Iic T => z.1 u.1) from Measurable.of_eval fun u =>
          (measurable_pi_apply u.1).comp measurable_fst)
  have hprefix : (fun ω (u : Iic T) => K T ω*M (T-u.1) ω) =ᵐ[P]
      (fun ω (u : Iic T) => Mhat u.1 ω) := heq.mono fun ω h => funext fun u => h u.1 u.2
  refine ⟨M,K,Mhat,Mminus,hMa,hKa,hMhata,hMminusa,hMc,hMhatc,hMminusc,?_,?_,hMI,hMhatI,hMminusI,heq,hlaw,?_⟩
  · filter_upwards [h0,hhat0,hminus0] with ω h hz hm
    exact ⟨h.1,h.2,hz,hm.1⟩
  · exact hinv.mono fun _ h t => ⟨(h t).1,(h t).2.1,(h t).2.2.1,(h t).2.2.2.1⟩
  · exact (IdentDistrib.of_ae_eq hlawPrefix.aemeasurable_fst hprefix.symm).symm.trans hlawPrefix

end MatrixBougerol.MultiplicativeReversalLaw
