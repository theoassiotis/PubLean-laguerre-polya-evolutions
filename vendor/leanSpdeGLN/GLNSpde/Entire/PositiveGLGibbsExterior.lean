import GLNSpde.Entire.PositiveGLGibbsLimit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Exterior monotone-class passage for Proposition 2.16. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace GLNSpde
open Draft

/-- Exterior events whose indicators are pointwise limits of continuous
exterior scores with values in the unit interval. -/
private def glGibbsExteriorApproximable (l k : ℕ) (a b : Time) :
    Set (Set (Path UpsilonPlus)) :=
  {s | MeasurableSet[external l k a b] s ∧
    ∃ G : ℕ → Path UpsilonPlus → ℝ,
      (∀ n, Continuous (G n)) ∧ (∀ n, Measurable[external l k a b] (G n)) ∧
      (∀ n p, G n p ∈ Icc (0 : ℝ) 1) ∧
      ∀ p, Tendsto (fun n => G n p) atTop (𝓝 (s.indicator 1 p))}

private theorem glGibbsExteriorApproximable_inter (l k : ℕ) (a b : Time) :
    IsPiSystem (glGibbsExteriorApproximable l k a b) := by
  intro s hs t ht _
  obtain ⟨hsm, G, hGc, hGm, hGb, hGt⟩ := hs
  obtain ⟨htm, H, hHc, hHm, hHb, hHt⟩ := ht
  refine ⟨hsm.inter htm, fun n p => G n p * H n p, fun n => (hGc n).mul (hHc n),
    fun n => (hGm n).mul (hHm n), fun n p => ⟨mul_nonneg (hGb n p).1 (hHb n p).1, ?_⟩, ?_⟩
  · simpa only [mul_one] using mul_le_mul (hGb n p).2 (hHb n p).2 (hHb n p).1 zero_le_one
  · intro p
    have he : s.indicator (1 : Path UpsilonPlus → ℝ) p * t.indicator 1 p =
        (s ∩ t).indicator 1 p := by
      by_cases hs : p ∈ s <;> by_cases ht : p ∈ t <;> simp [hs, ht]
    rw [← he]
    exact (hGt p).mul (hHt p)

private theorem glGibbsExteriorApproximable_cut {l k : ℕ} {a b : Time}
    (i : GLGibbsExteriorIndex l k a b) (r : ℝ) :
    {p | (p i.val.2).val.1 i.val.1 < r} ∈ glGibbsExteriorApproximable l k a b := by
  let X : Path UpsilonPlus → ℝ := fun p => (p i.val.2).val.1 i.val.1
  let A := X ⁻¹' Iio r
  let G (n : ℕ) (p : Path UpsilonPlus) := min 1 (max 0 ((n : ℝ) * (r - X p)))
  have hXm : Measurable[external l k a b] X := measurable_glGibbsExteriorCoordinate i
  have hXc : Continuous X := continuous_glGibbsExteriorCoordinate i
  change A ∈ glGibbsExteriorApproximable l k a b
  refine ⟨hXm measurableSet_Iio, G,
    fun n => continuous_const.min (continuous_const.max
      (continuous_const.mul (continuous_const.sub hXc))),
    fun n => measurable_const.min (measurable_const.max
      (measurable_const.mul (measurable_const.sub hXm))),
    fun n p => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  intro p
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp]
    have hd : 0 < r - X p := sub_pos.mpr hp
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - X p))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hprod : 1 ≤ (n : ℝ) * (r - X p) := (div_le_iff₀ hd).mp (hN.le.trans hn')
    exact (min_eq_left (hprod.trans (le_max_right _ _))).symm
  · rw [indicator_of_notMem hp]
    have hd : r - X p ≤ 0 := sub_nonpos.mpr (le_of_not_gt hp)
    have he (n : ℕ) : G n p = 0 := by
      dsimp only [G]
      rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hd),
        min_eq_right zero_le_one]
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private theorem glGibbsExterior_eq_generateFrom (l k : ℕ) (a b : Time) :
    external l k a b = MeasurableSpace.generateFrom (glGibbsExteriorApproximable l k a b) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs => hs.1)
  apply iSup_le
  intro i
  rw [borel_eq_generateFrom_Iio, MeasurableSpace.comap_generateFrom]
  apply MeasurableSpace.generateFrom_le
  rintro s ⟨_, ⟨r, rfl⟩, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom (glGibbsExteriorApproximable_cut i r)

private theorem glGibbsExterior_setIntegral_of_continuous
    (μ : Measure (Path UpsilonPlus)) [IsFiniteMeasure μ]
    (l k : ℕ) (a b : Time)
    {F H : Path UpsilonPlus → ℝ} (hFm : Measurable F) (hHm : Measurable H)
    {C : ℝ} (hFb : ∀ p, ‖F p‖ ≤ C) (hHb : ∀ p, ‖H p‖ ≤ C)
    (h : ∀ G : Path UpsilonPlus → ℝ, Continuous G →
      Measurable[external l k a b] G → (∀ p, G p ∈ Icc (0 : ℝ) 1) →
      (∫ p, G p * F p ∂μ) = ∫ p, G p * H p ∂μ)
    (s : Set (Path UpsilonPlus)) (hs : MeasurableSet[external l k a b] s) :
    (∫ p in s, F p ∂μ) = ∫ p in s, H p ∂μ := by
  have hle := glGibbsExterior_le l k a b
  have hF : Integrable F μ := Integrable.of_bound hFm.aestronglyMeasurable C (ae_of_all μ hFb)
  have hH : Integrable H μ := Integrable.of_bound hHm.aestronglyMeasurable C (ae_of_all μ hHb)
  have huniv : (∫ p, F p ∂μ) = ∫ p, H p ∂μ := by
    simpa only [one_mul] using h (fun _ => 1) continuous_const measurable_const
      (fun _ => ⟨zero_le_one, le_rfl⟩)
  induction s, hs using MeasurableSpace.induction_on_inter
      (glGibbsExterior_eq_generateFrom l k a b) (glGibbsExteriorApproximable_inter l k a b) with
  | empty => simp
  | basic s hs =>
    obtain ⟨hsm, G, hGc, hGm, hGb, hGt⟩ := hs
    have hlim {J : Path UpsilonPlus → ℝ} (hJm : Measurable J) (hJb : ∀ p, ‖J p‖ ≤ C) :
        Tendsto (fun n => ∫ p, G n p * J p ∂μ) atTop (𝓝 (∫ p in s, J p ∂μ)) := by
      rw [← integral_indicator (hle s hsm)]
      apply tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => ((hGc n).measurable.mul hJm).aestronglyMeasurable) (integrable_const C)
      · intro n
        exact ae_of_all μ fun p => by
          change ‖G n p * J p‖ ≤ C
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hGb n p).1]
          simpa only [one_mul] using
            mul_le_mul (hGb n p).2 (hJb p) (norm_nonneg _) zero_le_one
      · exact ae_of_all μ fun p => by
          have he : s.indicator (1 : Path UpsilonPlus → ℝ) p * J p = s.indicator J p := by
            by_cases hp : p ∈ s <;> simp [hp]
          rw [← he]
          exact (hGt p).mul tendsto_const_nhds
    exact tendsto_nhds_unique
      ((hlim hFm hFb).congr' (Eventually.of_forall fun n => h (G n) (hGc n) (hGm n) (hGb n)))
      (hlim hHm hHb)
  | compl s hs hEq =>
    rw [setIntegral_compl (hle s hs) hF, setIntegral_compl (hle s hs) hH, hEq, huniv]
  | iUnion S hdisj hSm hEq =>
    have hSm' (n : ℕ) := hle (S n) (hSm n)
    rw [integral_iUnion hSm' hdisj hF.integrableOn,
      integral_iUnion hSm' hdisj hH.integrableOn]
    exact tsum_congr hEq

/-- Bounded continuous block and exterior tests suffice to identify the
full conditional law on the exterior sigma-algebra. -/
theorem glGibbs_condExp_of_continuous_tests
    (μ : Measure (Path UpsilonPlus)) [IsFiniteMeasure μ]
    (l k : ℕ) (a b : Time)
    (h : ∀ (f : BridgePaths a b k →ᵇ ℝ) (G : Path UpsilonPlus → ℝ),
      Continuous G → Measurable[external l k a b] G →
      (∀ p, G p ∈ Icc (0 : ℝ) 1) →
      (∫ p, G p * f (positiveLogWindow l k a b p) ∂μ) =
        ∫ p, G p * (∫ q, f q ∂glGibbsConditionalKernel l k a b p) ∂μ)
    (f : BridgePaths a b k → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ q, ‖f q‖ ≤ C) :
    condExp (external l k a b) μ (fun p => f (positiveLogWindow l k a b p)) =ᵐ[μ]
      fun p => ∫ q, f q ∂glGibbsConditionalKernel l k a b p := by
  let L := positiveLogWindow l k a b
  let K := glGibbsConditionalKernel l k a b
  have hle := glGibbsExterior_le l k a b
  have hL := measurable_positiveLogWindow l k a b
  have hKm {F : BridgePaths a b k → ℝ} (hF : Measurable F) :
      Measurable[external l k a b] (fun p => ∫ q, F q ∂K p) :=
    measurable_glGibbsConditionalIntegral l k a b hF
  have hKb {F : BridgePaths a b k → ℝ} {D : ℝ} (hD : 0 ≤ D) (hFb : ∀ q, ‖F q‖ ≤ D)
      (p : Path UpsilonPlus) : ‖∫ q, F q ∂K p‖ ≤ D :=
    norm_glGibbsConditionalIntegral_le l k a b hD hFb p
  have hFint : Integrable (fun p => f (L p)) μ :=
    Integrable.of_bound (hf.comp hL).aestronglyMeasurable C (ae_of_all _ fun p => hfb (L p))
  have hKint : Integrable (fun p => ∫ q, f q ∂K p) μ :=
    Integrable.of_bound ((hKm hf).mono hle le_rfl).aestronglyMeasurable C
      (ae_of_all _ (hKb hC hfb))
  let : IsFiniteMeasure (μ.trim hle) := inferInstance
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hFint
    (fun _ _ _ => hKint.integrableOn) ?_ (hKm hf).stronglyMeasurable.aestronglyMeasurable).symm
  intro s hs _
  let ν := μ.restrict s
  let η := K ∘ₘ (ν.trim hle)
  let ρ := ν.map L
  have hmap {g : BridgePaths a b k → ℝ} (hg : Measurable g) :
      (∫ q, g q ∂ρ) = ∫ p, g (L p) ∂ν :=
    integral_map hL.aemeasurable hg.aestronglyMeasurable
  have hmix {g : BridgePaths a b k → ℝ} (hg : Measurable g)
      {D : ℝ} (hgb : ∀ q, ‖g q‖ ≤ D) :
      (∫ q, g q ∂η) = ∫ p, ∫ q, g q ∂K p ∂ν := by
    have hgi : Integrable g η :=
      Integrable.of_bound hg.aestronglyMeasurable D (ae_of_all _ hgb)
    unfold η at hgi ⊢
    rw [Measure.comp_eq_comp_const_apply] at hgi ⊢
    rw [Kernel.integral_comp hgi, Kernel.const_apply]
    exact (integral_trim hle (hKm hg).stronglyMeasurable).symm
  have hEq : ρ = η := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [hmap g.continuous.measurable, hmix g.continuous.measurable g.norm_coe_le_norm]
    exact glGibbsExterior_setIntegral_of_continuous μ l k a b
      (g.continuous.measurable.comp hL) ((hKm g.continuous.measurable).mono hle le_rfl)
      (fun p => g.norm_coe_le_norm (L p)) (hKb (norm_nonneg g) g.norm_coe_le_norm)
      (h g) s hs
  change (∫ p, ∫ q, f q ∂K p ∂ν) = ∫ p, f (L p) ∂ν
  rw [← hmix hf hfb, ← hmap hf, hEq]

/-- Conditional on the finite bridge test identities, strict limiting
paths inherit the exponential Brownian Gibbs resampling law. The finite
tests use the enhanced finite laws, including the edge scaling. -/
theorem exponentialBrownianGibbs_of_weak {μN : ℕ → PathLaw UpsilonPlus}
    {μ : PathLaw UpsilonPlus} (hμ : Tendsto μN atTop (𝓝 μ))
    (hstrict : ∀ᵐ p ∂(μ : Measure (Path UpsilonPlus)), ∀ t : Time, strictPositive (p t).val.1)
    (hfinite : ∀ (l k : ℕ) (a b : Time), 0 < k → a < b →
      ∀ (f : BridgePaths a b k →ᵇ ℝ) (G : Path UpsilonPlus → ℝ),
        Continuous G → Measurable[external l k a b] G →
        (∀ p, G p ∈ Icc (0 : ℝ) 1) → ∀ᶠ n : ℕ in atTop,
        (∫ p, G p * f (positiveLogWindow l k a b p) ∂(μN n : Measure (Path UpsilonPlus))) =
        ∫ p, G p * (∫ q, f q ∂glGibbsConditionalKernel l k a b p)
          ∂(μN n : Measure (Path UpsilonPlus))) :
    exponentialBrownianGibbs μ := by
  refine ⟨interiorBridgeWienerLaw, interiorBridgeWienerLaw_brownian, positiveLogWindow,
    measurable_positiveLogWindow, ?_, ?_⟩
  · exact hstrict.mono fun p hp l k a b i t =>
      positiveLogWindow_apply (fun j u => (hp u.val).2 (l+j.val)) i t
  intro l k a b hk hab
  refine ⟨hstrict.mono fun p hp => (glGibbsAvoidance_pos p l k hab hp).ne', ?_⟩
  intro f hf hfB
  obtain ⟨C, hCb⟩ := hfB
  have h0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hCb 0)
  have htest (F : BridgePaths a b k →ᵇ ℝ) (G : Path UpsilonPlus → ℝ)
      (hG : Continuous G) (hGm : Measurable[external l k a b] G)
      (hGb : ∀ p, G p ∈ Icc (0 : ℝ) 1) :
      (∫ p, G p * F (positiveLogWindow l k a b p) ∂(μ : Measure (Path UpsilonPlus))) =
        ∫ p, G p * (∫ q, F q ∂glGibbsConditionalKernel l k a b p)
          ∂(μ : Measure (Path UpsilonPlus)) := by
    exact glGibbsContinuousTest_of_weak hμ hstrict l k hab F.continuous
      (norm_nonneg F) F.norm_coe_le_norm hG zero_le_one
      (fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hGb p).1]; exact (hGb p).2)
      (hfinite l k a b hk hab F G hG hGm hGb)
  refine (glGibbs_condExp_of_continuous_tests (μ : Measure (Path UpsilonPlus))
    l k a b htest f hf h0 (fun q => by simpa only [Real.norm_eq_abs] using hCb q)).trans ?_
  filter_upwards [hstrict] with p hp
  rw [glGibbsConditionalKernel_eq_of_strict l k a b p hp]

end GLNSpde
