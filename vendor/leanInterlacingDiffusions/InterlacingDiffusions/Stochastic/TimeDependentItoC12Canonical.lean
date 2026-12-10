module

public import InterlacingDiffusions.Stochastic.TimeDependentItoC12Continuous
public import LaguerreEvolution.Internal.ContinuousLocalItoObject
import Mathlib.Tactic

/-! The actual canonical local Itô formula for a test with separate C¹,²
derivatives and globally bounded spatial jets. Amplitude clipping is applied
to the original noise, and agreement on each finite prefix removes that
clipping. Compact test cutoffs supply the spatial-jet bounds in applications. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

section Weights

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {F : ℝ → (ι → ℝ) → ℝ}

def c12NoiseWeight (J : C12Jets F) (X K : ℝ≥0 → Ω → ι → ℝ) (i : ι)
    (t : ℝ≥0) (ω : Ω) : ℝ := c12LinearWeight J X i t ω * K t ω i

theorem c12NoiseWeight_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (J : C12Jets F) (X K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i)) (i : ι) :
    StronglyAdapted ℱ (c12NoiseWeight J X K i) := fun t =>
  ((J.continuous_partial i).comp_stronglyMeasurable (timeSpacePair_stronglyAdapted ℱ X hXa t)).mul (hKa i t)

theorem c12NoiseWeight_continuous {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : C12Jets F) (X K : ℝ≥0 → Ω → ι → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (i : ι) :
    ∀ᵐ ω ∂P, Continuous (fun t => c12NoiseWeight J X K i t ω) := by
  filter_upwards [hXc, hKc i] with ω hx hk
  exact ((J.continuous_partial i).comp (timeSpacePair_continuous X ω hx)).mul hk

def c12CanonicalIto {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (J : C12Jets F) (X K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (i : ι) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB i) ℱ (hBa i) (hind i) (c12NoiseWeight J X K i)
    (c12NoiseWeight_adapted ℱ J X K hXa hKa i) (c12NoiseWeight_continuous P J X K hXc hKc i)

end Weights

set_option backward.isDefEq.respectTransparency false in
theorem timeDependent_ito_C12_finiteVariation_continuous {Ω ι : Type*}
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
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hXI : ∀ i T,
      (fun ω => X T ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) - (kL i ω T - kU i ω T)) =ᵐ[P]
        continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i) T)
    (F : ℝ → (ι → ℝ) → ℝ) (J : C12Jets F) (C₁ C₂ : ℝ≥0)
    (hb₁ : ∀ t x i, ‖J.partial i t x‖ ≤ (C₁ : ℝ))
    (hb₂ : ∀ t x i j, ‖J.secondPartial i j t x‖ ≤ (C₂ : ℝ)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, F T (X T ω) - F 0 (X 0 ω) =
        (∑ i, c12CanonicalIto B hB ℱ hBa hind J X K hXa hXc hKa hKc i T ω) +
        c12TimeIntegral J X T ω +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), c12LinearWeight J X i r.toNNReal ω * a r.toNNReal ω i) +
        (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J X i t ω ∂(kL i ω).measure) -
          (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J X i t ω ∂(kU i ω).measure))) +
        (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          c12QuadraticWeight J X i i r.toNNReal ω * K r.toNNReal ω i ^ 2)
 := by
  classical
  let M : ι → ℝ≥0 → Ω → ℝ := fun i =>
    continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i)
  have hMspec (i) := continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i)
    (fun t ω => K t ω i) (hKa i) (hKc i)
  choose hMa hMc I hIf hchar using hMspec
  have hM0 (i) : M i 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (hB i) ℱ (hBa i) (hind i) (fun t ω => K t ω i) (hKa i) (hKc i)
  have hXi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  let Kn : ℕ → ℝ≥0 → Ω → ι → ℝ := fun n t ω i => realAmplitudeClip n (K t ω i)
  have hKna (n i) : StronglyAdapted ℱ (fun t ω => Kn n t ω i) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa i t)
  have hKnc (n i) : ∀ᵐ ω ∂P, Continuous (fun t => Kn n t ω i) :=
    (hKc i).mono fun _ h => (realAmplitudeClip_continuous n).comp h
  have hKbound (n : ℕ) (i : ι) : ∀ᵐ ω ∂P, ∀ t, ‖Kn n t ω i‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Filter.Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K t ω i)
  let Xn : ℕ → ℝ≥0 → Ω → ι → ℝ := fun n t ω i => X t ω i - M i t ω + I i n t ω
  have hXna (n) : StronglyAdapted ℱ (Xn n) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i =>
      (((hXi i t).sub (hMa i t)).add ((hIf i n).1 t)).measurable).stronglyMeasurable
  have hXnc (n) : ∀ᵐ ω ∂P, Continuous (fun t => Xn n t ω) := by
    filter_upwards [hXc, ae_all_iff.mpr hMc,
      ae_all_iff.mpr (fun i => (hIf i n).2.2.1)] with ω hXω hMω hIω
    exact continuous_pi fun i => (((continuous_apply i).comp hXω).sub (hMω i)).add (hIω i)
  have hI0 (i : ι) (n : ℕ) : I i n 0 =ᵐ[P] 0 := by
    obtain ⟨H, hH, hI⟩ := (hIf i n).2.2.2.2 0
    exact hI.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) _ H hH)
  have hXnI (n : ℕ) (i : ι) (S : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => Kn n t ω i) S ∧
        (fun ω => Xn n S ω i - Xn n 0 ω i -
          (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    obtain ⟨H, hH, hI⟩ := (hIf i n).2.2.2.2 S
    refine ⟨H, hH, ?_⟩
    filter_upwards [hXI i S, hM0 i, hI0 i n, hI] with ω hXω hMω hIω hISω
    change X S ω i - X 0 ω i - _ - (kL i ω S - kU i ω S) = M i S ω at hXω
    change M i 0 ω = 0 at hMω
    change I i n 0 ω = 0 at hIω
    dsimp only [Xn]
    linarith only [hXω, hMω, hIω, hISω]
  have hbounded (n : ℕ) := timeDependent_ito_C12_bounded_finiteVariation_continuous
    B hB ℱ hBa hind hcross hjoint (Xn n) a (Kn n)
    (hXna n) (hXnc n) ha (hKna n) (hKnc n) (fun _ => n) (hKbound n)
    kL kU hkL hkU (hXnI n) F J C₁ C₂
    (Filter.Eventually.of_forall fun ω t i => hb₁ t (Xn n t ω) i)
    (Filter.Eventually.of_forall fun ω t i j => hb₂ t (Xn n t ω) i j)
  choose N hNs hFormula using hbounded
  let W := c12NoiseWeight J X K
  let L := fun n => c12NoiseWeight J (Xn n) (Kn n)
  have hWa := c12NoiseWeight_adapted ℱ J X K hXa hKa
  have hWc := c12NoiseWeight_continuous P J X K hXc hKc
  have hLa (n : ℕ) := c12NoiseWeight_adapted ℱ J (Xn n) (Kn n) (hXna n) (hKna n)
  have hLc (n : ℕ) := c12NoiseWeight_continuous P J (Xn n) (Kn n) (hXnc n) (hKnc n)
  have hLb (n : ℕ) (i : ι) :
      ∀ᵐ ω ∂P, ∀ t, ‖L n i t ω‖ ≤ ((C₁ * (n : ℝ≥0) : ℝ≥0) : ℝ) := by
    filter_upwards [hKbound n i] with ω hKω
    intro t
    simpa only [L, c12NoiseWeight, c12LinearWeight, norm_mul, NNReal.coe_mul] using
      mul_le_mul (hb₁ t (Xn n t ω) i) (hKω t) (norm_nonneg _) C₁.coe_nonneg
  have hJN (n : ℕ) (i : ι) := continuousLocalIto_prefix_bounded_agreement
    (hB i) ℱ (hBa i) (hind i) (W i) (hWa i) (hWc i)
    (L n i) (hLa n i) (hLc n i) (C₁ * (n : ℝ≥0)) (hLb n i)
    (N n i) (hNs n i).2.2.1 (hNs n i).2.2.2.2
  filter_upwards [ae_all_iff.mpr hKc, ae_all_iff.mpr hchar,
    ae_all_iff.mpr hFormula, ae_all_iff.mpr (fun n : ℕ => ae_all_iff.mpr (hJN n))]
    with ω hKω hcharω hFormulaω hJNω
  intro T
  have hKvec : Continuous (fun t => K t ω) := continuous_pi hKω
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hKvec.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hKb (i : ι) (s : ℝ≥0) (hs : s ≤ T) : ‖K s ω i‖ ≤ (n : ℝ) :=
    (norm_le_pi_norm (K s ω) i).trans ((hC s ⟨bot_le, hs⟩).trans (Nat.le_ceil C))
  have hXe (s : ℝ≥0) (hs : s ≤ T) : Xn n s ω = X s ω := by
    funext i
    dsimp only [Xn, M]
    rw [hcharω i T n (hKb i) s hs]
    ring
  have hKe (i : ι) (s : ℝ≥0) (hs : s ≤ T) : Kn n s ω i = K s ω i :=
    realAmplitudeClip_eq_of_bound n _ (hKb i s hs)
  have hweights (i : ι) : ∀ s ≤ T, W i s ω = L n i s ω := by
    intro s hs
    simp only [W, L, c12NoiseWeight, c12LinearWeight, hXe s hs, hKe i s hs]
  have hJe : (∑ i, N n i T ω) = ∑ i, c12CanonicalIto B hB ℱ hBa hind J X K hXa hXc hKa hKc i T ω := by
    apply Finset.sum_congr rfl
    intro i _
    exact (hJNω n i T (hweights i) T le_rfl).symm
  have hTime : c12TimeIntegral J (Xn n) T ω = c12TimeIntegral J X T ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp only [c12TimeWeight, hXe _ hs]
  have hDrift : (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      c12LinearWeight J (Xn n) i r.toNNReal ω * a r.toNNReal ω i) =
      ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), c12LinearWeight J X i r.toNNReal ω * a r.toNNReal ω i := by
    apply Finset.sum_congr rfl
    intro i _
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp only [c12LinearWeight, hXe _ hs]
  have hQuad : (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
      c12QuadraticWeight J (Xn n) i i r.toNNReal ω * Kn n r.toNNReal ω i ^ 2) =
      ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), c12QuadraticWeight J X i i r.toNNReal ω * K r.toNNReal ω i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp only [c12QuadraticWeight, hXe _ hs, hKe i _ hs]
  have hStieltjes (i : ι) (k : StieltjesFunction ℝ≥0) :
      (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J (Xn n) i t ω ∂k.measure) =
        ∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J X i t ω ∂k.measure := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    simp only [c12LinearWeight, hXe s hs.2]
  have hR : (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J (Xn n) i t ω ∂(kL i ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J (Xn n) i t ω ∂(kU i ω).measure))) =
      ∑ i, ((∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J X i t ω ∂(kL i ω).measure) -
        (∫ t in Icc (0 : ℝ≥0) T, c12LinearWeight J X i t ω ∂(kU i ω).measure)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hStieltjes i (kL i ω), hStieltjes i (kU i ω)]
  have h := hFormulaω n T
  rw [hXe T le_rfl, hXe 0 bot_le, hJe, hDrift, hR, hQuad] at h
  change _ = _ + c12TimeIntegral J (Xn n) T ω + _ + _ + _ at h
  rw [hTime] at h
  exact h

end InterlacingDiffusions.Stochastic
