module

public import MatrixBougerol.SourceForcingRestartFixed
public import MatrixBougerol.HermitianAffineExpectation
public import MatrixBougerol.RandomAffineKernelComposition

/-! Actual affine Chapman–Kolmogorov for equation-(6) source terminal laws.
The future law, independence and affine cocycle come from genuine source
restart theorems, not from semigroup hypotheses. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.WNaturalVariationConstructionMatrices MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.SourceForcingRestartFixed
open MatrixBougerol.HermitianAffineExpectation MatrixBougerol.RandomAffineKernelComposition
open MatrixBougerol.HuaPickrellInfinitesimalInvariance

namespace MatrixBougerol.Equation6AffineSemigroup

noncomputable def matrixAffinePair (N : ℕ) (L F : Matrix (Fin N) (Fin N) ℂ) :
    AffinePair (HermitianMatrix N) := (conjugation N L, translation N F)

lemma continuous_matrixAffinePair (N : ℕ) :
    Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
      matrixAffinePair N p.1 p.2) :=
  ((continuous_conjugation N).comp continuous_fst).prodMk
    ((continuous_translation N).comp continuous_snd)

lemma apply_matrixAffinePair (N : ℕ) (L F : Matrix (Fin N) (Fin N) ℂ) (H : HermitianMatrix N) :
    applyPair (matrixAffinePair N L F) H = affineValue N L F H := (affineValue_eq N L F H).symm

lemma matrixAffinePair_comp (N : ℕ) (L F Q G : Matrix (Fin N) (Fin N) ℂ)
    (hG : G.IsHermitian) :
    matrixAffinePair N (L*Q) (F+L*G*Lᴴ) =
      composePair (matrixAffinePair N L F) (matrixAffinePair N Q G) := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro H
    apply Subtype.ext
    simp only [matrixAffinePair, composePair, ContinuousLinearMap.comp_apply,
      conjugation_coe, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · change translation N (F+L*G*Lᴴ) = conjugation N L (translation N G)+translation N F
    have htg : (translation N G : Matrix (Fin N) (Fin N) ℂ) = G :=
      Equation6CoordinateLipschitz.hermitianProjection_eq G hG
    have hc : conjugation N L (translation N G) = projection N (L*G*Lᴴ) := by
      apply Subtype.ext
      rw [conjugation_coe, htg]
      exact (Equation6CoordinateLipschitz.hermitianProjection_eq _
        (Matrix.isHermitian_mul_mul_conjTranspose L hG)).symm
    rw [hc]
    change projection N (F+L*G*Lᴴ) = projection N (L*G*Lᴴ)+projection N F
    rw [map_add, add_comm]

/-- The actual common source affine kernels satisfy integrated CK for every
bounded continuous observable. Future-pair law and independence, inverses and
restart identities are produced internally from the native source SDE. -/
theorem actual_affine_chapmanKolmogorov
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (Fin N × Fin N × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (L : ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hLW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) L)
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hL0 : L 0 =ᵐ[P] fun _ => 1)
    (hLI : ∀ r i j T, (fun ω => matrixEntryCoordinate L r i j T ω -
      matrixEntryCoordinate L r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => (-(s.re+(N : ℝ)/2)) • L t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a))
        (naturalFiltration (fun a t => mB (true,a) t))
        (stronglyAdapted_coordinate (fun a t => mB (true,a) t))
        (native_increment_indep (fun a => B (true,a)) (fun a => hB (true,a))
          (fun a t => mB (true,a) t) (hpath.precomp
            (show Function.Injective (fun a : Fin N × Fin N × Bool => (true,a)) from
              fun _ _ h => congrArg Prod.snd h)))
        forwardDiffusion continuous_forwardDiffusion L hLW hLc r i j T)
    (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N))
    (hκmap : ∀ u H, κ u H = P.map (fun ω => affineValue N (L u ω)
      (sourceForcingIntegral (fun a => hB (false,a)) (naturalFiltration mB)
        (fun a => stronglyAdapted_coordinate mB (false,a))
        (fun a => driver_increment_indep_past B hB mB hpath (false,a))
        L (Real.sqrt 2*s.im)
        (stronglyAdapted_transfer (fun a v => mB (true,a) v) (naturalFiltration mB)
          (W_adapted mB) L hLW) hLc u ω) H))
    (f : HermitianMatrix N → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ H, ‖f H‖ ≤ C)
    (t h : ℝ≥0) (H : HermitianMatrix N) :
    (∫ y, f y ∂κ (t+h) H) = ∫ y, (∫ z, f z ∂κ t y) ∂κ h H := by
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  let hLa := stronglyAdapted_transfer (fun a u => mB (true,a) u) ℱ (W_adapted mB) L hLW
  let μ := Real.sqrt 2*s.im
  let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ
    (fun a => hBa (false,a)) (fun a => hind (false,a)) L μ hLa hLc
  obtain ⟨Q,hQW,hQc,hQ0,hQI,hLrel,hFsplit,hLaw,hInd⟩ :=
    exists_fixed_source_forcing_restart B hB mB hpath (-(s.re+(N:ℝ)/2)) μ L hLW hLc hL0 hLI t
  let D := shiftedTaggedDriver B t
  let hD := fun a => CanonicalItoTimeShift.shiftedBrownian_isBrownian (hB a) t
  let mD := shiftedTagged_measurable mB t
  let hDi := shiftedTagged_path_indep hpath t
  let 𝒢 := naturalFiltration mD
  let hDa := stronglyAdapted_coordinate mD
  let hinc := driver_increment_indep_past D hD mD hDi
  let mDW := fun a u => mD (true,a) u
  let hQa := stronglyAdapted_transfer mDW 𝒢 (W_adapted mD) Q hQW
  let G := sourceForcingIntegral (fun a => hD (false,a)) 𝒢
    (fun a => hDa (false,a)) (fun a => hinc (false,a)) Q μ hQa hQc
  have hFspec := sourceForcingIntegral_spec (fun a => hB (false,a)) ℱ
    (fun a => hBa (false,a)) (fun a => hind (false,a)) L μ hLa hLc
  have hGspec := sourceForcingIntegral_spec (fun a => hD (false,a)) 𝒢
    (fun a => hDa (false,a)) (fun a => hinc (false,a)) Q μ hQa hQc
  let R := fun u ω => matrixAffinePair N (L u ω) (F u ω)
  let Rfuture := fun u ω => matrixAffinePair N (Q u ω) (G u ω)
  have hLm u : Measurable (L u) := ((hLa u).mono (ℱ.le u)).measurable
  have hFm u : Measurable (F u) := ((hFspec.1 u).mono (ℱ.le u)).measurable
  have hQm u : Measurable (Q u) := ((hQa u).mono (𝒢.le u)).measurable
  have hGm u : Measurable (G u) := ((hGspec.1 u).mono (𝒢.le u)).measurable
  have hRm u : Measurable (R u) := by
    change Measurable ((fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
      matrixAffinePair N p.1 p.2) ∘ (fun ω => (L u ω,F u ω)))
    exact (continuous_matrixAffinePair N).measurable.comp ((hLm u).prodMk (hFm u))
  have hRfm u : Measurable (Rfuture u) := by
    change Measurable ((fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
      matrixAffinePair N p.1 p.2) ∘ (fun ω => (Q u ω,G u ω)))
    exact (continuous_matrixAffinePair N).measurable.comp ((hQm u).prodMk (hGm u))
  let pastMap := fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
    matrixAffinePair N p.2 p.1
  let futureMap := fun p : (ℝ≥0 → Matrix (Fin N) (Fin N) ℂ) × (ℝ≥0 → Matrix (Fin N) (Fin N) ℂ) =>
    matrixAffinePair N (p.2 h) (p.1 h)
  have hpm : Measurable pastMap := by
    change Measurable ((fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
      matrixAffinePair N p.1 p.2) ∘ Prod.swap)
    exact (continuous_matrixAffinePair N).measurable.comp measurable_swap
  have hfm : Measurable futureMap := by
    change Measurable ((fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
      matrixAffinePair N p.1 p.2) ∘
      (fun p : (ℝ≥0 → Matrix (Fin N) (Fin N) ℂ) × (ℝ≥0 → Matrix (Fin N) (Fin N) ℂ) => (p.2 h,p.1 h)))
    exact (continuous_matrixAffinePair N).measurable.comp
      (((measurable_pi_apply h).comp measurable_snd).prodMk ((measurable_pi_apply h).comp measurable_fst))
  have hrLaw : IdentDistrib (Rfuture h) (R h) P P := by
    change IdentDistrib (futureMap ∘ (fun ω => ((fun u => G u ω),(fun u => Q u ω))))
      (futureMap ∘ (fun ω => ((fun u => F u ω),(fun u => L u ω)))) P P
    exact (hLaw.comp hfm).symm
  have hrInd : IndepFun (R t) (Rfuture h) P := by
    change IndepFun (pastMap ∘ (fun ω => (F t ω,L t ω)))
      (futureMap ∘ (fun ω => ((fun u => G u ω),(fun u => Q u ω)))) P
    exact hInd.symm.comp hpm hfm
  have hrComp : R (t+h) =ᵐ[P] fun ω => composePair (R t ω) (Rfuture h ω) := by
    filter_upwards [hLrel,hFsplit,hGspec.2] with ω hl hf hg
    change matrixAffinePair N (L (t+h) ω) (F (t+h) ω) = _
    change ∀ u, F (t+u) ω=F t ω+L t ω*G u ω*(L t ω)ᴴ at hf
    rw [hl h,hf h]
    exact matrixAffinePair_comp N _ _ _ _ (hg.2.2 h)
  have hκR u Y : κ u Y = P.map (fun ω => applyPair (R u ω) Y) := by
    rw [hκmap]
    congr 1
    funext ω
    exact (apply_matrixAffinePair N _ _ Y).symm
  simp_rw [hκR]
  exact integrated_chapmanKolmogorov (R t) (R (t+h)) (Rfuture h) (R h)
    (hRm t) (hRm (t+h)) (hRfm h) (hRm h) hrLaw hrInd hrComp f hf C hC H

end MatrixBougerol.Equation6AffineSemigroup
