module

public import MatrixBougerol.SourceForcingReversalModels
public import MatrixBougerol.HermitianForcingIntegral

/-! Actual source forcing noise reversal with terminal inverse conjugation.
The terminal coefficient is pulled through integrals only after moving into
the explicit whole-W initial enlargement. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.SourceForcingReversalBasic
open MatrixBougerol.SourceForcingReversalModels MatrixBougerol.WholePathMeasurability
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.MultiplicativeReverseAdaptation MatrixBougerol.ExtendedBrownianReversal
open MatrixBougerol.CanonicalItoDriverNeg

namespace MatrixBougerol.SourceForcingReversalNoise

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B W : (n × n × Bool) → ℝ≥0 → Ω → ℝ}

theorem forcingDiffusion_conjugation (C A : Matrix n n ℂ) (a : n × n × Bool) :
    forcingDiffusion (C*A) a=C*forcingDiffusion A a*Cᴴ := by
  simp only [forcingDiffusion,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem ratio_forcing_adapted (mB : ∀ a t, Measurable (B a t))
    (mW : ∀ a t, Measurable (W a t)) (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMW : StronglyAdapted (naturalFiltration mW) M) (hKW : StronglyAdapted (naturalFiltration mW) K)
    (T : ℝ≥0) (a : n × n × Bool) :
    StronglyAdapted (reverseFiltration mB mW T a)
      (fun u ω => forcingDiffusion (reverseMultiplicative M K T u ω) a) :=
  fun u => (continuous_forcingDiffusion a).comp_stronglyMeasurable
    ((ratio_initial_measurable mW M K hMW hKW T u).mono le_sup_right)

omit [IsProbabilityMeasure P] in
theorem ratio_forcing_continuous (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) (a : n × n × Bool) :
    ∀ᵐ ω ∂P, Continuous (fun u => forcingDiffusion (reverseMultiplicative M K T u ω) a) :=
  (reverseMultiplicative_continuous M K hMc T).mono fun _ hc => (continuous_forcingDiffusion a).comp hc

section Model

variable (hB : ∀ a, IsBrownianReal (B a) P) (hW : IsGaussianProcess (driver W) P)
  (mB : ∀ a t, Measurable (B a t)) (mW : ∀ a t, Measurable (W a t))
  (hBW : ∀ a, IndepFun (fun ω t => B a t ω) (fun ω p => driver W p ω) P)
  (M K : ℝ≥0 → Ω → Matrix n n ℂ)
  (hMW : StronglyAdapted (naturalFiltration mW) M) (hKW : StronglyAdapted (naturalFiltration mW) K)
  (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))

/-- Literal finite sum of actual reversed-noise integrals in their derived
per-coordinate initial enlargements, with the positive reversed B convention. -/
noncomputable def reversedNoise (T : ℝ≥0) : ℝ≥0 → Ω → Matrix n n ℂ :=
  fun S ω => ∑ a, matrixLocalIto (negDriver_isBrownian (extendedReversal_isBrownianReal (hB a) T))
    (reverseFiltration mB mW T a) (signed_reverse_adapted mB mW T a)
    (signed_reverse_indep hB hW mB mW hBW T a)
    (fun u ω => forcingDiffusion (reverseMultiplicative M K T u ω) a)
    (ratio_forcing_adapted mB mW M K hMW hKW T a) (ratio_forcing_continuous M K hMc T a) S ω

theorem forcing_noise_terminal_reversal
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (hMa : StronglyAdapted ℱ M) (T : ℝ≥0) (a : n × n × Bool) :
    (fun ω => K T ω * matrixLocalIto (hB a) ℱ (hBa a) (hind a)
      (fun u ω => forcingDiffusion (M u ω) a)
      (fun u => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa u))
      (hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc) T ω * (K T ω)ᴴ) =ᵐ[P]
    matrixLocalIto (negDriver_isBrownian (extendedReversal_isBrownianReal (hB a) T))
      (reverseFiltration mB mW T a) (signed_reverse_adapted mB mW T a)
      (signed_reverse_indep hB hW mB mW hBW T a)
      (fun u ω => forcingDiffusion (reverseMultiplicative M K T u ω) a)
      (ratio_forcing_adapted mB mW M K hMW hKW T a) (ratio_forcing_continuous M K hMc T a) T := by
  let σ := fun u ω => forcingDiffusion (M u ω) a
  have hσa : StronglyAdapted ℱ σ := fun u => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa u)
  have hσc : ∀ᵐ ω ∂P, Continuous (fun u => σ u ω) := hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc
  have hσW u : StronglyMeasurable[MeasurableSpace.comap (fun ω p => driver W p ω) inferInstance] (σ u) :=
    (continuous_forcingDiffusion a).comp_stronglyMeasurable (stronglyMeasurable_wholePath mW M hMW u)
  let F := forwardFiltration mB mW a
  let G := reverseFiltration mB mW T a
  have hσF : StronglyAdapted F σ := fun u => (hσW u).mono le_sup_right
  have ht := matrixLocalIto_filtration_independent (hB a) ℱ F (hBa a) (forward_adapted mB mW a)
    (hind a) (forward_indep hB hW mB mW hBW a) σ hσa hσF hσc
  have hr := matrixLocalIto_independent_reversal (hB a) hW (mB a) (fun p => mW p.1 p.2)
    (hBW a) T σ hσW hσc
  let σr := fun u ω => σ (T-u) ω
  have hσrG : StronglyAdapted G σr := fun u => (hσW (T-u)).mono le_sup_right
  have hσrc : ∀ᵐ ω ∂P, Continuous (fun u => σr u ω) := hσc.mono fun _ hc => hc.comp (continuous_const.sub continuous_id)
  let C := K T
  have hC : StronglyMeasurable[G 0] C := (stronglyMeasurable_wholePath mW K hKW T).mono le_sup_right
  have hCd : StronglyMeasurable[G 0] (fun ω => (C ω)ᴴ) :=
    (continuous_id.matrix_conjTranspose : Continuous (fun A : Matrix n n ℂ => Aᴴ)).comp_stronglyMeasurable hC
  let hR := extendedReversal_isBrownianReal (hB a) T
  let hRa := reverse_adapted mB mW T a
  let hRi := reverse_indep hB hW mB mW hBW T a
  have hp := matrixLocalIto_initial_two_sided hR G hRa hRi C (fun ω => (C ω)ᴴ) hC hCd σr hσrG hσrc
  let L := fun u ω => C ω*σr u ω*(C ω)ᴴ
  have hLa : StronglyAdapted G L := right_adapted G _ hCd _ (left_adapted G C hC σr hσrG)
  have hLc : ∀ᵐ ω ∂P, Continuous (fun u => L u ω) := right_continuous _ _ (left_continuous C σr hσrc)
  let J := fun u ω => forcingDiffusion (reverseMultiplicative M K T u ω) a
  have hJa := ratio_forcing_adapted mB mW M K hMW hKW T a
  have hJc := ratio_forcing_continuous M K hMc T a
  have hLJ : ∀ᵐ ω ∂P, ∀ u, L u ω=J u ω := Eventually.of_forall fun ω u => by
    have he := congrFun (congrFun (reverseMultiplicative_eq_unclipped M K T) u) ω
    change C ω*forcingDiffusion (M (T-u) ω) a*(C ω)ᴴ=forcingDiffusion _ a
    rw [he]
    exact (forcingDiffusion_conjugation (C ω) (M (T-u) ω) a).symm
  have hc := matrixLocalIto_indistinguishable hR G hRa hRi L J hLa hJa hLc hJc hLJ
  have hn := matrixLocalIto_neg_driver hR G hRa hRi J hJa hJc
  filter_upwards [ht,hr,hp,hc,hn] with ω ht hr hp hc hn
  have hr' : matrixLocalIto (hB a) F (forward_adapted mB mW a)
      (forward_indep hB hW mB mW hBW a) σ hσF hσc T ω =
      -matrixLocalIto hR G hRa hRi σr hσrG hσrc T ω := hr
  rw [hn T,← hc T,hp T,ht T,hr']
  simp only [C,mul_neg,neg_mul]

end Model

end MatrixBougerol.SourceForcingReversalNoise
