module

public import OrbitalBeta.Boundary.FiniteBottomDirichlet
public import OrbitalBeta.Foundations.WeightedTraceExponential
public import OrbitalBeta.Foundations.ComplexLaplaceConvergence
public import OrbitalBeta.Foundations.OVApproximation





@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

/-- The source strip written without division, so zero leading alpha gives all C. -/
def finiteLaplaceStrip (t : PositiveTheta) (ω : Omega) : Set ℂ :=
  {z : ℂ | |z.re| * max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val}

/-- The actual finite orbital bottom transform at upper length n+1. -/
def finiteBottomLaplace (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) (z : ℂ) : ℂ :=
  complexLaplace (finiteBottomKernel (.finite t) n b) z

/-- A measure-defined complex extension of the finite scalar characteristic law. -/
def finiteDiagonalLaplace (t : PositiveTheta) (ω : Omega) (z : ℂ) : ℂ :=
  complexLaplace (finiteDiagonalLaw t ω) z

lemma isOpen_finiteLaplaceStrip (t : PositiveTheta) (ω : Omega) :
    IsOpen (finiteLaplaceStrip t ω) := by
  exact isOpen_lt (by fun_prop) continuous_const

lemma exists_radius_in_finiteLaplaceStrip (t : PositiveTheta) (ω : Omega)
    (z : ℂ) (hz : z ∈ finiteLaplaceStrip t ω) :
    ∃ R : ℝ, 0 < R ∧ |z.re| < R ∧ R * max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val := by
  let m := max (ω.alphaPlus 0) (ω.alphaMinus 0)
  have hm : 0 ≤ m := le_max_of_le_left (ω.plus_nonneg 0)
  by_cases hm0 : m = 0
  · refine ⟨|z.re|+1, by positivity, by linarith, ?_⟩
    change (|z.re|+1)*m < t.val
    rw [hm0, mul_zero]
    exact t.property
  · have hmp : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hz' : |z.re| < t.val/m := (lt_div_iff₀ hmp).mpr hz
    obtain ⟨R, hzR, hRt⟩ := exists_between hz'
    exact ⟨R, (abs_nonneg z.re).trans_lt hzR, hzR, (lt_div_iff₀ hmp).mp hRt⟩

/-- Every finite orbital bottom transform is integrable at every complex point,
by the actual compact interlacing support. -/
theorem integrable_finiteBottomLaplace (t : PositiveTheta) (n : ℕ)
    (b : Row (n+1)) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z*(x:ℂ)))
      (finiteBottomKernel (.finite t) n b) := by
  have hc : Continuous (fun x : ℝ => Complex.exp (z*(x:ℂ))) := by fun_prop
  have h := hc.continuousOn.integrableOn_compact
    (isCompact_Icc (a := b.val (Fin.last n)) (b := b.val 0))
    (μ := finiteBottomKernel (.finite t) n b)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
    (finiteBottomKernel_ae_mem_Icc (.finite t) n b)] at h

/-- Every point in the source strip is integrable under the actual limiting
Gaussian/Gamma scalar law. This uses a proved finite-row O-V approximation. -/
theorem integrable_finiteDiagonalLaplace (t : PositiveTheta) (ω : Omega)
    (z : ℂ) (hz : z ∈ finiteLaplaceStrip t ω) :
    Integrable (fun x : ℝ => Complex.exp (z*(x:ℂ))) (finiteDiagonalLaw t ω) := by
  obtain ⟨a, ha⟩ := exists_ovLimit ω
  obtain ⟨R, hR, hzR, hstrip⟩ := exists_radius_in_finiteLaplaceStrip t ω z hz
  obtain ⟨C, _, hi, hb⟩ := uniform_exp_abs_weightedTraceLaw_of_ovLimit t ha hR hstrip
  have hweak := (ovLimit_iff_tendsto_weightedTraceLaw t a ω).mp ha
  have hlim := integrable_exp_abs_of_weak_tendsto hweak R C
    (by simpa only [Measure.coe_toProbabilityMeasure] using hi)
    (by simpa only [Measure.coe_toProbabilityMeasure] using hb)
  exact integrable_complexLaplace_integrand
    (by simpa only [Measure.coe_toProbabilityMeasure] using hlim.1) z hzR.le

/-- Actual finite bottom Laplace transforms converge uniformly on compact
subsets of the full source strip, including the entire plane when max alpha=0. -/
theorem tendstoLocallyUniformlyOn_finiteBottomLaplace_of_ovLimit
    (t : PositiveTheta) {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    TendstoLocallyUniformlyOn (fun n z => finiteBottomLaplace t n (a n) z)
      (finiteDiagonalLaplace t ω) atTop (finiteLaplaceStrip t ω) := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_finiteLaplaceStrip t ω)).mpr
  intro K hsub hK
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.abs.continuousOn
    obtain ⟨R, hR, hzR, hstrip⟩ := exists_radius_in_finiteLaplaceStrip t ω z (hsub hz)
    obtain ⟨C, _, hi, hb⟩ := uniform_exp_abs_weightedTraceLaw_of_ovLimit t hω hR hstrip
    have hweak := (ovLimit_iff_tendsto_weightedTraceLaw t a ω).mp hω
    have hgen := tendstoUniformlyOn_complexLaplace_of_weak_tendsto hweak
      (by simpa only [Measure.coe_toProbabilityMeasure] using hi)
      (by simpa only [Measure.coe_toProbabilityMeasure] using hb)
      hzR K hK (fun w hw => hmax hw)
    unfold finiteBottomLaplace finiteDiagonalLaplace
    simpa only [Measure.coe_toProbabilityMeasure, finiteBottomKernel_dirichlet] using hgen
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp only [hKempty, tendstoUniformlyOn_empty]

/-- The zero-alpha endpoint is genuinely locally uniform on all of C. -/
theorem tendstoLocallyUniformly_finiteBottomLaplace_of_ovLimit_of_maxAlpha_zero
    (t : PositiveTheta) {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω)
    (hm : max (ω.alphaPlus 0) (ω.alphaMinus 0) = 0) :
    TendstoLocallyUniformly (fun n z => finiteBottomLaplace t n (a n) z)
      (finiteDiagonalLaplace t ω) atTop := by
  have hstrip : finiteLaplaceStrip t ω = Set.univ := by
    ext z
    simp only [finiteLaplaceStrip, hm, mul_zero, t.property, Set.ofPred_true]
  have h := tendstoLocallyUniformlyOn_finiteBottomLaplace_of_ovLimit t hω
  rwa [hstrip, tendstoLocallyUniformlyOn_univ] at h



theorem finiteDiagonalLaplace_imaginary (t : PositiveTheta) (ω : Omega) (x : ℝ) :
    finiteDiagonalLaplace t ω (Complex.I*(x:ℂ)) = characteristic ω (.finite t) x := by
  rw [← charFun_finiteDiagonalLaw t ω x, charFun_apply_real,
    finiteDiagonalLaplace, complexLaplace]
  congr 1
  funext y
  congr 1
  ring

end OrbitalBeta
