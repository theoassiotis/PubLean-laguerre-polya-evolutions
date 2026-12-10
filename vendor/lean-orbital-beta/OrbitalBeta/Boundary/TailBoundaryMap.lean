module

public import OrbitalBeta.Boundary.TailExtremality
public import OrbitalBeta.Foundations.OVExtractor
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-! The actual O-V extractor is tail measurable, including on arrays where limits
fail to exist. Extremality therefore makes its pushforward a Dirac law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

def tailZeroRow (N : ℕ) : Row N := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

def fillInitialRows (N : ℕ) (a : Array) : Array :=
  fun n => if n < N then tailZeroRow (n+1) else a n

theorem measurable_fillInitialRows (N : ℕ) :
    @Measurable Array Array (tailSigma N) inferInstance (fillInitialRows N) := by
  refine (@Measurable.of_eval Array ℕ (fun n => Row (n+1)) (tailSigma N)
    (fun n => inferInstance) (fillInitialRows N)) ?_
  intro n
  by_cases hn : n < N
  · simpa only [fillInitialRows, ite_eq_left hn] using
      (measurable_const : @Measurable Array (Row (n+1)) (tailSigma N) inferInstance
        (fun _ => tailZeroRow (n+1)))
  · have hNn : N ≤ n := Nat.le_of_not_gt hn
    have he : @Measurable Array (Row (n+1)) (tailSigma N) inferInstance (fun a => a n) := by
      apply measurable_iff_comap_le.mpr
      exact le_iSup_of_le ⟨n, hNn⟩ le_rfl
    simpa only [fillInitialRows, ite_eq_right hn] using he

theorem fillInitialRows_eventually_eq (N : ℕ) (a : Array) :
    ∀ᶠ n in atTop, fillInitialRows N a n = a n :=
  (eventually_ge_atTop N).mono fun n hn => by simp only [fillInitialRows, ite_eq_right (not_lt.mpr hn)]

private theorem limUnder_eq_of_eventuallyEq {f g : ℕ → ℝ} (h : f =ᶠ[atTop] g) :
    limUnder atTop f = limUnder atTop g := by
  unfold limUnder
  rw [Filter.map_congr h]

theorem rawOVLimits_eq_of_eventually_rows_eq {a b : Array}
    (h : ∀ᶠ n in atTop, a n = b n) : rawOVLimits a = rawOVLimits b := by
  have hp (k : ℕ) : (fun n => alphaPlusAt a n k) =ᶠ[atTop] (fun n => alphaPlusAt b n k) :=
    h.mono fun n hn => by simp only [alphaPlusAt, hn]
  have hm (k : ℕ) : (fun n => alphaMinusAt a n k) =ᶠ[atTop] (fun n => alphaMinusAt b n k) :=
    h.mono fun n hn => by simp only [alphaMinusAt, hn]
  have hg : gamma1At a =ᶠ[atTop] gamma1At b :=
    h.mono fun n hn => by simp only [gamma1At, hn]
  have hd : deltaAt a =ᶠ[atTop] deltaAt b :=
    h.mono fun n hn => by simp only [deltaAt, hn]
  exact Prod.ext (funext fun k => limUnder_eq_of_eventuallyEq (hp k))
    (Prod.ext (funext fun k => limUnder_eq_of_eventuallyEq (hm k))
      (Prod.ext (limUnder_eq_of_eventuallyEq hg) (limUnder_eq_of_eventuallyEq hd)))

theorem ovBoundary_eq_of_eventually_rows_eq {a b : Array}
    (h : ∀ᶠ n in atTop, a n = b n) : ovBoundary a = ovBoundary b := by
  unfold ovBoundary
  rw [rawOVLimits_eq_of_eventually_rows_eq h]

theorem ovBoundary_fillInitialRows (N : ℕ) (a : Array) :
    ovBoundary (fillInitialRows N a) = ovBoundary a :=
  ovBoundary_eq_of_eventually_rows_eq (fillInitialRows_eventually_eq N a)

theorem measurable_ovBoundary_tailSigma (N : ℕ) :
    @Measurable Array Omega (tailSigma N) inferInstance ovBoundary := by
  have h := measurable_ovBoundary.comp (measurable_fillInitialRows N)
  simpa only [Function.comp_def, ovBoundary_fillInitialRows] using h

theorem measurable_ovBoundary_arrayTailSigma :
    @Measurable Array Omega arrayTailSigma inferInstance ovBoundary := by
  apply measurable_iff_comap_le.mpr
  exact le_iInf fun N => (measurable_ovBoundary_tailSigma N).comap_le

theorem extremal_ovBoundary_dirac {K : Links} {M : Law} (hM : Extremal K M) :
    ∃ ω : Omega, Measure.map ovBoundary (M : Measure Array) = Measure.dirac ω := by
  let ν := Measure.map ovBoundary (M : Measure Array)
  let : IsZeroOneMeasure ν := ⟨by
    intro S hS
    change (Measure.map ovBoundary (M : Measure Array)) S = 0 ∨
      (Measure.map ovBoundary (M : Measure Array)) S = 1
    rw [Measure.map_apply measurable_ovBoundary hS]
    exact extremal_tail_zero_one hM (measurable_ovBoundary_arrayTailSigma hS)⟩
  exact IsZeroOneMeasure.exists_eq_dirac (μ := ν)

theorem extremal_ovBoundary_ae_constant {K : Links} {M : Law} (hM : Extremal K M) :
    ∃ ω : Omega, ∀ᵐ a ∂(M : Measure Array), ovBoundary a = ω := by
  obtain ⟨ω, hω⟩ := extremal_ovBoundary_dirac hM
  refine ⟨ω, ?_⟩
  have h : ∀ᵐ z ∂Measure.map ovBoundary (M : Measure Array), z = ω := by
    rw [hω]
    exact ae_eq_dirac id
  exact ae_of_ae_map measurable_ovBoundary.aemeasurable h

/-- A fixed extremal parameter follows once a.s. existence is separately proved.
No a.s. existence hypothesis is discharged by tail triviality itself. -/
theorem extremal_unique_ov_parameter_of_ae_hasOVLimit {K : Links} {M : Law}
    (hM : Extremal K M) (hex : ∀ᵐ a ∂(M : Measure Array), HasOVLimit a) :
    ∃! ω : Omega, ∀ᵐ a ∂(M : Measure Array), OVLimit a ω := by
  obtain ⟨ω, hω⟩ := extremal_ovBoundary_ae_constant hM
  have hlim : ∀ᵐ a ∂(M : Measure Array), OVLimit a ω := by
    filter_upwards [hex, hω] with a ha hconst
    simpa only [hconst] using (hasOVLimit_iff_boundary a).mp ha
  refine ⟨ω, hlim, ?_⟩
  intro η hη
  obtain ⟨a, ha, hηa⟩ := (hlim.and hη).exists
  exact ovLimit_unique hηa ha

end OrbitalBeta
