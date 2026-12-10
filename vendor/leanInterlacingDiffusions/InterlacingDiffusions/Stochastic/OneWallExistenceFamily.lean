module

public import InterlacingDiffusions.Stochastic.OneWallExistenceFamilyPrefix
public import InterlacingDiffusions.Stochastic.ReflectedYWLocalCoefficients
import Mathlib.Tactic

/-! Actual bounded artificial-wall family for the source one-lower-wall
real-domain equation. Original coefficients are identified on every construction
prefix. Upper pushes are proved zero through actual first artificial contact.
No consistency or exhaustion of the produced one-wall prefixes is assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem exists_oneWallExistenceFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb M : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : Continuous σ)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x y : ℝ, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hinit : ∀ ω, l ω 0 ≤ ξ ω)
    (hl0 : ∀ ω, ‖l ω 0‖ ≤ (M : ℝ)) (hξ0 : ∀ ω, ‖ξ ω‖ ≤ (M : ℝ)) :
    Nonempty (OneWallExistenceFamily P B hB ℱ hBa hind σ b M ξ l) := by
  let ll := fun n ω => Reflection.stoppedContinuous (l ω) (oneWallWallClock l M n ω)
  let uu := fun n (_ω : Ω) => ContinuousMap.const ℝ≥0 (oneWallArtificialUpper M n : ℝ)
  let A := oneWallNormCap M
  let R := oneWallArtificialUpper M
  obtain ⟨hgap, hinitAux⟩ := oneWallAuxUpper_initial_geometry l M hl0
  have hla (n : ℕ) : Adapted ℱ (fun t ω => ll n ω t) :=
    (ywLifetimeClock_stopped_adapted ℱ l (oneWallAuxUpper l) hl
      (oneWallAuxUpper_adapted ℱ l hl) (2*M+1) n).1.adapted
  have hua (n : ℕ) : Adapted ℱ (fun t ω => uu n ω t) := fun _ => measurable_const
  have hcap (n : ℕ) (ω : Ω) (t : ℝ≥0) : ‖ll n ω t‖ ≤ (A n : ℝ) :=
    oneWallWallClock_frozen_bound l M hl0 n ω t
  have hAR (n : ℕ) : (A n : ℝ) < (R n : ℝ) :=
    NNReal.coe_lt_coe.mpr (oneWallArtificialUpper_gt_cap M n)
  have hsep (n : ℕ) (ω : Ω) (t : ℝ≥0) : ll n ω t < uu n ω t := by
    change ll n ω t < (R n : ℝ)
    exact ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hcap n ω t)).trans_lt (hAR n)
  have hinitL (n : ℕ) : ∀ ω, ll n ω 0 ≤ ξ ω := by simpa [ll] using hinit
  have hinitU (n : ℕ) : ∀ ω, ξ ω ≤ uu n ω 0 := by
    intro ω
    change ξ ω ≤ (R n : ℝ)
    have hξ : ξ ω ≤ (M : ℝ) := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hξ0 ω)
    exact hξ.trans ((NNReal.coe_le_coe.mpr (oneWallNormCap_ge_initial M n)).trans (hAR n).le)
  have hdom (n : ℕ) (ω : Ω) (t : ℝ≥0) : -(A n : ℝ) ≤ ll n ω t ∧ uu n ω t ≤ (R n : ℝ) := by
    constructor
    · exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hcap n ω t)).1
    · rfl
  choose D I hwall hXa hnet hzero hIa hIm hIc hI2 heq hraw using fun n =>
    exists_yw_reflected_on_compact_prefix hB ℱ hBa hind hnull b σ (-(A n : ℝ)) (R n : ℝ)
      (by linarith [(A n).coe_nonneg, (R n).coe_nonneg]) Lb hb.lipschitzOnWith hσ.continuousOn
      hρ K (fun x _ y _ hxy => hnoise x y hxy) ξ hξa (ll n) (uu n) (hla n) (hua n)
      (n+1) (fun ω t _ => hsep n ω t) (hinitL n) (hinitU n) (fun ω t _ => hdom n ω t)
  have hwallGlobal (n : ℕ) (ω : Ω) :
      (D n ω).lower = ll n ω ∧ (D n ω).upper = uu n ω := by
    constructor
    · exact (hwall n ω).1.trans
        (ywLifetimeClock_stopped_wall_idempotent l l (oneWallAuxUpper l) (2*M+1) n ω)
    · exact (hwall n ω).2.trans (by ext t; rfl)
  have hpathdom (n : ℕ) : ∀ ω t, additiveReflectedPath (D n) t ω ∈ Icc (-(A n : ℝ)) (R n : ℝ) :=
    reflectedPath_mem_Icc_of_stopped_walls (D n) (ll n) (uu n) (n+1) _ _
      (hwall n) (fun ω t _ => hdom n ω t)
  have hbound (n : ℕ) : ∃ Cσ : ℝ≥0, ∀ ω t, ‖σ (additiveReflectedPath (D n) t ω)‖ ≤ (Cσ : ℝ) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ.continuousOn
    exact ⟨Real.toNNReal C, fun ω t => (hC _ (hpathdom n ω t)).trans (Real.le_coe_toNNReal C)⟩
  choose Cσ hCσ using hbound
  have hrec (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ (n+1 : ℝ≥0) → additiveReflectedPath (D n) t ω -
      additiveReflectedPath (D n) 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath (D n) r.toNNReal ω)) -
      (additiveReflectedLower (D n) ω t - additiveReflectedUpper (D n) ω t) = I n t ω := by
    filter_upwards [heq n] with ω h t ht
    rw [hzero n ω]
    linarith only [h t ht]
  let E := fun n => reflectedPrefixEquationOfBoundedNoiseData (hB := hB) b σ hb.continuous hσ
    (Cσ n) (ll n) (uu n) (n+1) (D n) (hCσ n) (hwall n) (hXa n) (hnet n)
    (I n) (hIc n) (hrec n) (hraw n)
  have hreg (n : ℕ) : StronglyAdapted ℱ (fun t ω => additiveReflectedLower (D n) ω t) := by
    apply (stronglyAdapted_twoWall_regulators ℱ (fun ω => (D n ω).input)
      (fun ω => (D n ω).lower) (fun ω => (D n ω).upper) (fun ω => Reflection.globalSolution (D n ω))
      (fun ω => (D n ω).property.1) ?_ ?_ (hXa n).adapted (hnet n).adapted).1
    · have he : (fun t ω => (D n ω).lower t) = (fun t ω => ll n ω t) := by
        funext t ω
        rw [(hwallGlobal n ω).1]
      rw [he]
      exact hla n
    · have he : (fun t ω => (D n ω).upper t) = (fun t ω => uu n ω t) := by
        funext t ω
        rw [(hwallGlobal n ω).2]
      rw [he]
      exact hua n
  have hκ (n : ℕ) (ω : Ω) : oneWallExistenceClock D l M n ω ≤ (n+1 : ℝ≥0) :=
    (min_le_left _ _).trans (ywLifetimeClock_le l (oneWallAuxUpper l) (2*M+1) n ω)
  let Q := fun n => (E n).restrictPrefix (oneWallExistenceClock D l M n)
    (Eventually.of_forall (hκ n)) l (uu n)
    (Eventually.of_forall fun ω t ht => congrArg (fun s => l ω s)
      (min_eq_left (ht.trans (min_le_left _ _))))
    (Eventually.of_forall fun _ _ _ => rfl)
  have hUzero (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ oneWallExistenceClock D l M n ω →
      (Q n).upperPush ω t = 0 := by
    apply Eventually.of_forall
    intro ω t ht
    let F := (Reflection.globalSolution (D n ω)).reframe rfl rfl (hwallGlobal n ω).2
    have htHit : t ≤ boundedClosedExitTime
        (fun s (_ : Unit) => (R n : ℝ) - F.path s) (n+1) () :=
      ht.trans (min_le_right _ _)
    exact F.upperPush_zero_through_first_hit (R n) (n+1) t htHit
  exact ⟨{
    data := D
    integral := I
    walls := hwallGlobal
    path_adapted := hXa
    net_adapted := hnet
    initial := hzero
    integral_adapted := hIa
    integral_martingale := hIm
    integral_continuous := hIc
    integral_memLp := hI2
    equation := heq
    terminal := hraw
    prefix_data := fun n => (Q n).toOneLowerWall (hreg n) (hUzero n)
    prefix_path := fun _ => rfl
    prefix_push := fun _ => rfl }⟩

end InterlacingDiffusions.Stochastic
