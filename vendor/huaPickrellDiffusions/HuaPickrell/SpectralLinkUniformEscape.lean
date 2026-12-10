module

public import HuaPickrell.SpectralLinkEscape
public import HuaPickrell.FinitePathEstimates
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Tactic

/-! Compact escape of the adjacent link from the atom-free Dirichlet residual. -/

public section

open Filter MeasureTheory Set OrbitalBeta.Draft OrbitalBeta.Foundations
open scoped BigOperators Topology

namespace HuaPickrell.SpectralLink

private theorem continuous_residual {k : ℕ} :
    Continuous (fun p : Chamber (k + 2) × (Fin (k + 2) → ℝ) =>
      dirichletResidual p.1 p.2) := by
  have h (i : Fin (k + 2)) : Continuous
      (fun p : Chamber (k + 2) × (Fin (k + 2) → ℝ) => p.1.val i.rev) :=
    ((continuous_apply i.rev).comp continuous_subtype_val).comp continuous_fst
  exact (continuous_finsetSum _ fun i _ => h i).sub
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul (h i))

private noncomputable def normalize {k : ℕ} (x : Chamber (k + 2)) : Chamber (k + 2) :=
  ⟨fun i => ‖x.val‖⁻¹ * x.val i,
    fun _ _ hij => mul_le_mul_of_nonneg_left (x.property hij) (inv_nonneg.mpr (norm_nonneg _))⟩

private theorem norm_normalize {k : ℕ} (x : Chamber (k + 2)) (hx : 0 < ‖x.val‖) :
    ‖(normalize x).val‖ = 1 := by
  change ‖‖x.val‖⁻¹ • x.val‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']

private theorem residual_normalize {k : ℕ} (x : Chamber (k + 2)) (w : Fin (k + 2) → ℝ) :
    dirichletResidual (normalize x) w = ‖x.val‖⁻¹ * dirichletResidual x w := by
  unfold dirichletResidual normalize
  simp_rw [mul_left_comm (w _) ‖x.val‖⁻¹, ← Finset.mul_sum, ← mul_sub]

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise non-atomicity of the Dirichlet residual at zero on the unit sphere
gives uniform small-ball escape, by Dini's theorem on that compact sphere. -/
theorem dirichlet_residual_escape_of_zero_mass (k : ℕ)
    (hAtom : ∀ z : Chamber (k + 2), ‖z.val‖ = 1 →
      ((dirichletWeights (k + 2) thetaOne).map (dirichletResidual z)) {0} = 0)
    (R : ℝ) (_hR : 0 < R) :
    Tendsto (fun x : Chamber (k + 2) =>
      ((dirichletWeights (k + 2) thetaOne).map (dirichletResidual x)).real (Icc (-R) R))
      (cocompact (Chamber (k + 2))) (𝓝 0) := by
  let μ := dirichletWeights (k + 2) thetaOne
  let S : Set (Chamber (k + 2)) := {x | ‖x.val‖ = 1}
  have hCont_norm : Continuous (fun x : Chamber (k + 2) => ‖x.val‖) :=
    continuous_subtype_val.norm
  have hS : IsCompact S :=
    (compact_norm_sublevel_chamber (k + 2) 1).of_isClosed_subset
      (isClosed_eq hCont_norm continuous_const) (fun _ hx => le_of_eq hx)
  let g := fun (j : ℕ) (z : Chamber (k + 2)) w =>
    max (0 : ℝ) (1 - (j : ℝ) * |dirichletResidual z w|)
  let F := fun j z => ∫ w, g j z w ∂μ
  have hgC (j : ℕ) : Continuous (fun p : Chamber (k + 2) × (Fin (k + 2) → ℝ) => g j p.1 p.2) := by
    exact continuous_const.max (continuous_const.sub (continuous_const.mul continuous_residual.abs))
  have hg (j : ℕ) (z : Chamber (k + 2)) (w : Fin (k + 2) → ℝ) : g j z w ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (sub_le_self _ (by positivity))⟩
  have hgI (j : ℕ) (z : Chamber (k + 2)) : Integrable (g j z) μ := by
    have hc : Continuous (g j z) := (hgC j).comp (continuous_const.prodMk continuous_id)
    apply (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hg j z w).1]; exact (hg j z w).2
  have hF (j : ℕ) : Continuous (F j) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun x => (hgI j x).aestronglyMeasurable)
    · exact Eventually.of_forall fun x => Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (hg j x w).1]
        exact (hg j x w).2
    · exact integrable_const _
    · exact Eventually.of_forall fun w =>
        ((hgC j).comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto
  have hAnt (z : Chamber (k + 2)) : Antitone (fun j => F j z) := by
    intro i j hij
    exact integral_mono (hgI j z) (hgI i z) (fun w => max_le_max_left _ (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (abs_nonneg _)) _))
  have hFzero (z : Chamber (k + 2)) (hz : z ∈ S) :
      Tendsto (fun j => F j z) atTop (𝓝 0) := by
    have hae : ∀ᵐ w ∂μ, dirichletResidual z w ≠ 0 := by
      have h := hAtom z hz
      have hr : Measurable (dirichletResidual z) :=
        (continuous_residual.comp (continuous_const.prodMk continuous_id)).measurable
      rw [Measure.map_apply hr (measurableSet_singleton 0)] at h
      have he : (dirichletResidual z) ⁻¹' ({0} : Set ℝ) =
          {w | dirichletResidual z w = 0} := by ext w; simp
      rw [he] at h
      apply ae_iff.mpr
      simpa only [not_not, μ] using h
    have hzInt : (∫ _ : Fin (k + 2) → ℝ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hzInt]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact fun j => (hgI j z).aestronglyMeasurable
    · exact integrable_const _
    · exact fun j => Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (hg j z w).1]
        exact (hg j z w).2
    · filter_upwards [hae] with w hw
      have hTop := (tendsto_mul_const_atTop_of_pos (abs_pos.mpr hw)).mpr
        (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop)
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_atTop.mp hTop) 1] with j hj
      exact (max_eq_left (sub_nonpos.mpr hj)).symm
  have hU := Antitone.tendstoUniformlyOn_of_forall_tendsto hS
    (fun j => (hF j).continuousOn) (fun z _ => hAnt z) continuous_const.continuousOn hFzero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hU) (ε / 2) (half_pos hε))
  let M := max 1 (2 * (j : ℝ) * R)
  have hOut : ∀ᶠ x : Chamber (k + 2) in cocompact (Chamber (k + 2)), M < ‖x.val‖ := by
    exact mem_cocompact.mpr ⟨_, compact_norm_sublevel_chamber _ M, fun x hx =>
      lt_of_not_ge (show ¬ ‖x.val‖ ≤ M from hx)⟩
  filter_upwards [hOut] with x hx
  have hnorm : 0 < ‖x.val‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hx.le)
  let z := normalize x
  have hz : z ∈ S := norm_normalize x hnorm
  have hsmall : F j z < ε / 2 := by
    have hh := hj j le_rfl z hz
    rw [dist_comm 0, dist_zero_right, Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans_lt hh
  have hr : Measurable (dirichletResidual x) :=
    (continuous_residual.comp (continuous_const.prodMk continuous_id)).measurable
  rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg, measureReal_def,
    Measure.map_apply hr measurableSet_Icc]
  have hSub : (dirichletResidual x) ⁻¹' Icc (-R) R ⊆ {w | (1 / 2 : ℝ) ≤ g j z w} := by
    intro w hw
    have hwAbs : |dirichletResidual x w| ≤ R := abs_le.mpr hw
    have hm : 2 * (j : ℝ) * R ≤ ‖x.val‖ := (le_max_right _ _).trans hx.le
    have hmul : (j : ℝ) * |dirichletResidual z w| ≤ 1 / 2 := by
      change (j : ℝ) * |dirichletResidual (normalize x) w| ≤ 1 / 2
      rw [residual_normalize, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnorm.le)]
      rw [mul_left_comm, ← div_eq_inv_mul]
      apply (div_le_iff₀ hnorm).mpr
      nlinarith only [hm, mul_le_mul_of_nonneg_left hwAbs (Nat.cast_nonneg j)]
    change (1 / 2 : ℝ) ≤ max 0 (1 - (j : ℝ) * |dirichletResidual z w|)
    exact (show (1 / 2 : ℝ) ≤ 1 - (j : ℝ) * |dirichletResidual z w| by linarith only [hmul]).trans
      (le_max_right _ _)
  have hmeasure : μ.real ((dirichletResidual x) ⁻¹' Icc (-R) R) ≤
      μ.real {w | (1 / 2 : ℝ) ≤ g j z w} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun w => (hg j z w).1) (hgI j z) (1 / 2 : ℝ)
  change (1 / 2 : ℝ) * _ ≤ F j z at hMarkov
  change μ.real ((dirichletResidual x) ⁻¹' Icc (-R) R) < ε
  linarith only [hmeasure, hMarkov, hsmall]

/-- The canonical adjacent Dixon–Anderson kernel maps C₀ to C₀ on all closed starts. -/
theorem mapsC0_canonical (k : ℕ) : MapsC0 (kernel k) := by
  apply mapsC0_of_dirichlet_residual_escape
  apply dirichlet_residual_escape_of_zero_mass
  intro z hz
  have hn : ∃ i, z.val i ≠ 0 := by
    by_contra! h
    have he : z.val = 0 := funext h
    rw [he, norm_zero] at hz
    norm_num at hz
  exact dirichletResidual_map_singleton_zero k z hn

theorem mapsC0_of_isSpectralLink (n : ℕ) (hn : 0 < n)
    (K : ProbabilityTheory.Kernel (Chamber (n + 1)) (Chamber n))
    (hK : IsSpectralLink K) : MapsC0 K := by
  obtain _ | k := n
  · omega
  rw [eq_canonical K hK]
  exact mapsC0_canonical k

end HuaPickrell.SpectralLink
