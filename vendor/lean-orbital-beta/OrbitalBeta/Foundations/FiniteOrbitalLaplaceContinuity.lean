module

public import OrbitalBeta.Foundations.FiniteJointLaplaceAnalytic
public import OrbitalBeta.Foundations.OrbitalFeller
public import OrbitalBeta.Foundations.ComplexLaplaceConvergence

/-! Continuity of actual finite orbital joint Laplace transforms in weak top
rows and complex arguments. Weak continuity is used only after a genuine
common compact support supplies bounded continuous weak tests. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators BoundedContinuousFunction
namespace OrbitalBeta.Foundations
open Draft

/-- A continuous complex function agrees on any compact set with an actual
bounded continuous weak test. Coordinate clipping is explicit. -/
theorem exists_boundedContinuous_eqOn_compact {Y : Type*} [TopologicalSpace Y]
    (f : Y → ℂ) (hf : Continuous f) {C : Set Y} (hC : IsCompact C) :
    ∃ g : Y →ᵇ ℂ, EqOn g f C := by
  obtain ⟨B,hB⟩ := (hC.image hf).isBounded.exists_norm_le
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  let g : Y → ℂ := fun x => (laplaceClip R (f x).re : ℂ)+
    (laplaceClip R (f x).im : ℂ)*Complex.I
  have hg : Continuous g := by
    exact (Complex.continuous_ofReal.comp ((continuous_laplaceClip R).comp
      (Complex.continuous_re.comp hf))).add
      ((Complex.continuous_ofReal.comp ((continuous_laplaceClip R).comp
        (Complex.continuous_im.comp hf))).mul continuous_const)
  have hgn (x : Y) : ‖g x‖ ≤ 2*R := by
    calc
      _ ≤ ‖(laplaceClip R (f x).re : ℂ)‖+
          ‖(laplaceClip R (f x).im : ℂ)*Complex.I‖ := norm_add_le _ _
      _ = |laplaceClip R (f x).re|+|laplaceClip R (f x).im| := by
        rw [norm_mul, Complex.norm_I, mul_one]
        simp only [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R+R := add_le_add (abs_laplaceClip_le hR _) (abs_laplaceClip_le hR _)
      _ = 2*R := by ring
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hg (2*R) hgn, ?_⟩
  intro x hx
  have hfx : ‖f x‖ ≤ R := (hB _ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  change g x = f x
  dsimp only [g]
  rw [laplaceClip_eq_self ((Complex.abs_re_le_norm _).trans hfx),
    laplaceClip_eq_self ((Complex.abs_im_le_norm _).trans hfx)]
  exact Complex.re_add_im (f x)

/-- Weakly continuous probability measures integrate a continuous unbounded
function continuously when a common compact support holds on a neighborhood. -/
theorem continuousAt_integral_of_eventual_compact_support
    {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : B → ProbabilityMeasure Y) {b₀ : B} (hμ : ContinuousAt μ b₀)
    (f : Y → ℂ) (hf : Continuous f) {C : Set Y} (hC : IsCompact C)
    (hS : ∀ᶠ b in 𝓝 b₀, ∀ᵐ y ∂(μ b : Measure Y), y ∈ C) :
    ContinuousAt (fun b => ∫ y, f y ∂(μ b : Measure Y)) b₀ := by
  obtain ⟨g,hg⟩ := exists_boundedContinuous_eqOn_compact f hf hC
  have heq (b : B) (hb : ∀ᵐ y ∂(μ b : Measure Y), y ∈ C) :
      (∫ y, g y ∂(μ b : Measure Y)) = ∫ y, f y ∂(μ b : Measure Y) :=
    integral_congr_ae (hb.mono (fun y hy => hg hy))
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ g
  rw [heq b₀ hS.self_of_nhds] at ht
  exact ht.congr' (hS.mono (fun b hb => heq b hb))

/-- Top rows in a neighborhood of a fixed weak row have one common compact
interlacing-prefix support, including signed rows and repeated coordinates. -/
theorem exists_eventual_compact_support_orbitalBetaPrefix
    (θ : Theta) (n : ℕ) (b₀ : Row (n+1)) :
    ∃ C : Set (OrbitalPrefix (n+1)), IsCompact C ∧
      ∀ᶠ b in 𝓝 b₀, ∀ᵐ p ∂orbitalBetaPrefix θ n b, p ∈ C := by
  let l := b₀.val (Fin.last n)-1
  let u := b₀.val 0+1
  let T := rowIntervalBox (n+1) l u
  let C : Set (OrbitalPrefix (n+1)) :=
    {p | PrefixInterlaces (n+1) p ∧ p.2 ∈ T}
  have hT : IsCompact T := isCompact_rowIntervalBox (n+1) l u
  refine ⟨C,isCompact_interlacingPrefix_top_mem n hT,?_⟩
  have hl : ∀ᶠ b : Row (n+1) in 𝓝 b₀, l < b.val (Fin.last n) :=
    (((continuous_apply (Fin.last n)).comp continuous_subtype_val).continuousAt).eventually
      (lt_mem_nhds (by change b₀.val (Fin.last n)-1 < b₀.val (Fin.last n); linarith))
  have hu : ∀ᶠ b : Row (n+1) in 𝓝 b₀, b.val 0 < u :=
    (((continuous_apply 0).comp continuous_subtype_val).continuousAt).eventually
      (gt_mem_nhds (by change b₀.val 0 < b₀.val 0+1; linarith))
  filter_upwards [hl,hu] with b hbl hbu
  have hb : b ∈ T := by
    constructor <;> intro i
    · exact hbl.le.trans (b.property (Fin.le_last i))
    · exact (b.property (Fin.zero_le i)).trans hbu.le
  filter_upwards [orbitalBetaPrefix_ae_interlaces θ n b,
    finiteOrbital_top_ae (OrbitalBeta.dixonAnderson θ) n b] with p hp htop
  exact ⟨hp,htop ▸ hb⟩

/-- Actual finite joint Laplace transforms are continuous in every weak top
row, at arbitrary complex arguments and with no strictness assumption. -/
theorem continuous_topRow_finiteJointDiagonalLaplace (t : PositiveTheta) (n K : ℕ)
    (hK : K ≤ n+1) (z : Fin K → ℂ) :
    Continuous (fun b : Row (n+1) => finiteJointDiagonalLaplace t n K b hK z) := by
  apply continuous_iff_continuousAt.mpr
  intro b₀
  obtain ⟨C,hC,hS⟩ := exists_eventual_compact_support_orbitalBetaPrefix (.finite t) n b₀
  simpa only [finiteJointDiagonalLaplace, Measure.coe_toProbabilityMeasure] using
    continuousAt_integral_of_eventual_compact_support
      (fun b : Row (n+1) => (orbitalBetaPrefix (.finite t) n b).toProbabilityMeasure)
      (continuous_orbitalBetaPrefix_probabilityMeasure (.finite t) n).continuousAt
      (finiteJointDiagonalIntegrand hK z) (continuous_finiteJointDiagonalIntegrand hK z) hC hS

/-- Joint continuity in the weak top row and every complex transform coordinate. -/
theorem continuous_joint_finiteJointDiagonalLaplace (t : PositiveTheta) (n K : ℕ)
    (hK : K ≤ n+1) :
    Continuous (fun q : Row (n+1) × (Fin K → ℂ) =>
      finiteJointDiagonalLaplace t n K q.1 hK q.2) := by
  let μ (q : Row (n+1) × (Fin K → ℂ)) :
      ProbabilityMeasure (OrbitalPrefix (n+1) × (Fin K → ℂ)) :=
    ((orbitalBetaPrefix (.finite t) n q.1).toProbabilityMeasure).prod (diracProba q.2)
  have hμ : Continuous μ := ProbabilityMeasure.continuous_prod.comp
    (((continuous_orbitalBetaPrefix_probabilityMeasure (.finite t) n).comp continuous_fst).prodMk
      (continuous_diracProba.comp continuous_snd))
  let f : OrbitalPrefix (n+1) × (Fin K → ℂ) → ℂ :=
    fun w => finiteJointDiagonalIntegrand hK w.2 w.1
  have hf : Continuous f := by
    dsimp only [f]
    simp_rw [finiteJointDiagonalIntegrand_eq_exp_linearForm]
    exact Complex.continuous_exp.comp
      (((continuous_prefixDiagonalLinearForm hK).comp continuous_fst).clm_apply continuous_snd)
  have hI (q : Row (n+1) × (Fin K → ℂ)) :
      (∫ w, f w ∂(μ q : Measure (OrbitalPrefix (n+1) × (Fin K → ℂ)))) =
        finiteJointDiagonalLaplace t n K q.1 hK q.2 := by
    change (∫ w, f w ∂(orbitalBetaPrefix (.finite t) n q.1).prod (Measure.dirac q.2)) = _
    rw [Measure.prod_dirac, integral_map
      (φ := fun p : OrbitalPrefix (n+1) => (p,q.2)) (by fun_prop) hf.aestronglyMeasurable]
    rfl
  have hc : Continuous (fun q => ∫ w, f w ∂(μ q : Measure (OrbitalPrefix (n+1) × (Fin K → ℂ)))) := by
    apply continuous_iff_continuousAt.mpr
    intro q₀
    obtain ⟨C,hC,hS⟩ := exists_eventual_compact_support_orbitalBetaPrefix (.finite t) n q₀.1
    let D := C ×ˢ Metric.closedBall q₀.2 1
    have hD : IsCompact D := hC.prod (isCompact_closedBall q₀.2 1)
    apply continuousAt_integral_of_eventual_compact_support μ hμ.continuousAt f hf hD
    have hS' := (continuous_fst.tendsto q₀).eventually hS
    have hZ := (continuous_snd.tendsto q₀).eventually
      (Metric.closedBall_mem_nhds q₀.2 zero_lt_one)
    filter_upwards [hS',hZ] with q hq hqZ
    change ∀ᵐ w ∂(orbitalBetaPrefix (.finite t) n q.1).prod (Measure.dirac q.2), w ∈ D
    rw [Measure.prod_dirac]
    apply (ae_map_iff (f := fun p : OrbitalPrefix (n+1) => (p,q.2))
      (by fun_prop) hD.measurableSet).mpr
    filter_upwards [hq] with p hp
    exact ⟨hp,hqZ⟩
  simpa only [hI] using hc

end OrbitalBeta.Foundations
