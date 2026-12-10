module

public import MatrixBougerol.ReverseBrownianFiltration
public import MatrixBougerol.MultiplicativeRestartVersion
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! The raw multiplicative reverse ratio is adapted to the ambient-relative
augmentation of the genuine reversed Brownian natural filtration. Future
increment measurable versions are produced from the actual source SDE. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.ReverseBrownianFiltration MatrixBougerol.RelativeNullAugmentation
open MatrixBougerol.MultiplicativeRestartVersion MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MatrixItoProduct MatrixBougerol.VariationIto MatrixBougerol.JointSourceMatrices

namespace MatrixBougerol.MultiplicativeReverseAdaptation

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω}

set_option backward.isDefEq.respectTransparency false in
/-- Global measurability is sufficient; the matrix inverse is not globally
continuous at singular matrices. -/
theorem matrixInverse_measurable : Measurable (fun A : Matrix n n ℂ => A⁻¹) := by
  have hd : Measurable (fun A : Matrix n n ℂ => A.det) := continuous_id.matrix_det.measurable
  have ha : Measurable (fun A : Matrix n n ℂ => A.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using hd.fun_inv.fun_smul ha

/-- Literal reverse ratio, held at its terminal reversed value after T. -/
def reverseMultiplicative (M K : ℝ≥0 → Ω → Matrix n n ℂ) (T : ℝ≥0) :
    ℝ≥0 → Ω → Matrix n n ℂ := fun u ω => K T ω*M (T-min u T) ω

omit [DecidableEq n] in
theorem reverseMultiplicative_eq_unclipped (M K : ℝ≥0 → Ω → Matrix n n ℂ) (T : ℝ≥0) :
    reverseMultiplicative M K T = fun u ω => K T ω*M (T-u) ω := by
  funext u ω
  simp only [reverseMultiplicative, min_comm u T, tsub_min]

omit [DecidableEq n] in
theorem reverseMultiplicative_of_le (M K : ℝ≥0 → Ω → Matrix n n ℂ) (T u : ℝ≥0)
    (hu : u ≤ T) (ω : Ω) : reverseMultiplicative M K T u ω=K T ω*M (T-u) ω := by
  simp only [reverseMultiplicative, min_eq_left hu]

omit [DecidableEq n] in
theorem reverseMultiplicative_of_ge (M K : ℝ≥0 → Ω → Matrix n n ℂ) (T u : ℝ≥0)
    (hu : T ≤ u) (ω : Ω) : reverseMultiplicative M K T u ω=K T ω*M 0 ω := by
  simp only [reverseMultiplicative, min_eq_right hu, tsub_self]

theorem reverseMultiplicative_measurable (ℱ : Filtration ℝ≥0 mΩ)
    (M K : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hKa : StronglyAdapted ℱ K) (T u : ℝ≥0) :
    Measurable[mΩ] (reverseMultiplicative M K T u) := by
  exact (((hKa T).mono (ℱ.le T)).measurable).mul
    (((hMa (T-min u T)).mono (ℱ.le (T-min u T))).measurable)

omit [DecidableEq n] in
theorem reverseMultiplicative_continuous (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun u => reverseMultiplicative M K T u ω) := by
  filter_upwards [hMc] with ω hω
  exact continuous_const.mul (hω.comp (continuous_const.sub (continuous_id.min continuous_const)))

variable [IsProbabilityMeasure P]

/-- A genuine fixed-time reversed-past measurable version of the raw ratio.
The future-natural process is constructed inside this proof from the source
SDE, rather than assumed as a reverse-adaptation premise. -/
theorem reverseMultiplicative_natural_modification
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable[mΩ] (W a t)) (hpath : iIndepFun (fun a ω t => W a t ω) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a p q, p ≤ q → Indep
      (MeasurableSpace.comap (fun ω => W a q ω-W a p ω) inferInstance) (ℱ p) P)
    (hcross : ∀ a b, a ≠ b → ∀ p q, p ≤ q →
      IndepFun (fun ω => W a q ω-W a p ω) (fun ω => W b q ω-W b p ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ p q, p ≤ q → Indep (MeasurableSpace.comap
      (fun ω => (W a q ω-W a p ω, W b q ω-W b p ω)) inferInstance) (ℱ p) P)
    (ν : ℝ) (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hKa : StronglyAdapted ℱ K)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ v in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i j v.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)
    (hMK : ∀ᵐ ω ∂P, ∀ t, M t ω*K t ω=1)
    (hKM : ∀ᵐ ω ∂P, ∀ t, K t ω*M t ω=1) (T u : ℝ≥0) :
    ∃ V : Ω → Matrix n n ℂ, StronglyMeasurable[reverseNaturalFiltration mW T u] V ∧
      reverseMultiplicative M K T u =ᵐ[P] V := by
  let v := min u T
  let s := T-v
  have hv : v ≤ T := min_le_right u T
  have hsu : s+v=T := tsub_add_cancel_of_le hv
  obtain ⟨Q, hQa, _, _, _, hQ⟩ := exists_restart_natural_version W hW mW hpath
    ℱ hWa hind hcross hjoint ν M K hMa hKa hMc hMI s (hKM.mono fun _ h => h s)
  have hle : naturalFiltration (shifted_driver_measurable W mW s) v ≤
      reverseNaturalFiltration mW T u :=
    (shifted_natural_le_reverse mW T v hv).trans
      ((reverseNaturalFiltration mW T).mono (min_le_left u T))
  have hVa : StronglyMeasurable[reverseNaturalFiltration mW T u] (fun ω => (Q v ω)⁻¹) :=
    (matrixInverse_measurable.comp ((hQa v).mono hle).measurable).stronglyMeasurable
  refine ⟨fun ω => (Q v ω)⁻¹, hVa, ?_⟩
  filter_upwards [hQ, hMK, hKM] with ω hQω hMKω hKMω
  have hq : Q v ω=K s ω*M T ω := by simpa only [hsu] using hQω v
  have hinv : (K T ω*M s ω)*(K s ω*M T ω)=1 := by
    calc
      _ = K T ω*(M s ω*K s ω)*M T ω := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMKω s]; simpa only [Matrix.mul_one] using hKMω T
  change K T ω*M s ω=(Q v ω)⁻¹
  rw [hq, Matrix.inv_eq_left_inv hinv]

/-- Exact raw reverse adaptation in a genuine augmented reverse Brownian
filtration, produced from the forward source equation and inverse identities. -/
theorem reverseMultiplicative_stronglyAdapted
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable[mΩ] (W a t)) (hpath : iIndepFun (fun a ω t => W a t ω) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a p q, p ≤ q → Indep
      (MeasurableSpace.comap (fun ω => W a q ω-W a p ω) inferInstance) (ℱ p) P)
    (hcross : ∀ a b, a ≠ b → ∀ p q, p ≤ q →
      IndepFun (fun ω => W a q ω-W a p ω) (fun ω => W b q ω-W b p ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ p q, p ≤ q → Indep (MeasurableSpace.comap
      (fun ω => (W a q ω-W a p ω, W b q ω-W b p ω)) inferInstance) (ℱ p) P)
    (ν : ℝ) (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hKa : StronglyAdapted ℱ K)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ v in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i j v.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)
    (hMK : ∀ᵐ ω ∂P, ∀ t, M t ω*K t ω=1)
    (hKM : ∀ᵐ ω ∂P, ∀ t, K t ω*M t ω=1) (T : ℝ≥0) :
    StronglyAdapted (reverseAugmentedFiltration (P := P) mW T) (reverseMultiplicative M K T) := by
  apply stronglyAdapted_of_measurable_modifications P (reverseNaturalFiltration mW T)
    (reverseMultiplicative M K T) (reverseMultiplicative_measurable ℱ M K hMa hKa T)
  exact reverseMultiplicative_natural_modification W hW mW hpath ℱ hWa hind hcross hjoint
    ν M K hMa hKa hMc hMI hMK hKM T

end MatrixBougerol.MultiplicativeReverseAdaptation
