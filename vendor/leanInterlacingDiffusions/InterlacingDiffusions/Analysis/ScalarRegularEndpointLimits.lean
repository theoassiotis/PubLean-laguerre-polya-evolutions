module

public import InterlacingDiffusions.Analysis.ScalarDiffusionScale
public import InterlacingDiffusions.Analysis.YWModulusContinuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Endpoint coefficient limits at an already selected finite regular end.
Source: arXiv:1607.07182v3, Definition 2.4 and the continuous extensions in
Definition 2.8. -/

@[expose] public section
noncomputable section

open Set Filter
open scoped NNReal Topology

namespace InterlacingDiffusions

/-- The coefficient part of (BC+) at a selected finite regular endpoint.
The extended boundary values of `a,b` are the actual limits, and the
Siegmund-dual drift has a finite real limit. -/
structure ScalarRegularEndpointLimits (a b : ℝ → ℝ) (I : Set ℝ) (e : ℝ) : Prop where
  endpoint_outside : e ∉ I
  positive : 0 < a e
  diffusion_limit : Tendsto a (𝓝[I] e) (𝓝 (a e))
  drift_limit : Tendsto b (𝓝[I] e) (𝓝 (b e))
  dual_drift_limit : ∃ d : ℝ, Tendsto (fun x => deriv a x - b x) (𝓝[I] e) (𝓝 d)

private theorem continuousOn_compact_of_endpoint_limit
    {f : ℝ → ℝ} {I : Set ℝ} {l u e : ℝ} (hI : IsOpen I)
    (hf : ContinuousOn f I) (he : ContinuousWithinAt f I e)
    (hdom : Icc l u \ {e} ⊆ I) : ContinuousOn f (Icc l u) := by
  intro x hx
  by_cases hxe : x = e
  · subst x
    apply ((he.mono hdom).union continuousWithinAt_singleton).mono
    intro y hy
    by_cases hye : y = e
    · exact Or.inr (mem_singleton_iff.mpr hye)
    · exact Or.inl ⟨hy, fun hm => hye (mem_singleton_iff.mp hm)⟩
  · exact (hf.continuousAt (hI.mem_nhds (hdom ⟨hx, fun hm =>
      hxe (mem_singleton_iff.mp hm)⟩))).continuousWithinAt

/-- Both original extended coefficients are continuous on a compact interval
whose only point outside the original open domain is the reflecting endpoint. -/
theorem ScalarRegularEndpointLimits.continuousOn_compact
    {a b : ℝ → ℝ} {I : Set ℝ} {e l u : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I e)
    (hdom : Icc l u \ {e} ⊆ I) :
    ContinuousOn a (Icc l u) ∧ ContinuousOn b (Icc l u) :=
  ⟨continuousOn_compact_of_endpoint_limit R.isOpen R.diffusion.continuousOn D.diffusion_limit hdom,
    continuousOn_compact_of_endpoint_limit R.isOpen R.drift D.drift_limit hdom⟩

/-- The compact interval ending at the selected regular point is
nondegenerate everywhere, including the actual endpoint value. -/
theorem ScalarRegularEndpointLimits.positive_on_compact
    {a b : ℝ → ℝ} {I : Set ℝ} {e l u : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I e)
    (hdom : Icc l u \ {e} ⊆ I) :
    ∀ x ∈ Icc l u, 0 < a x := by
  intro x hx
  by_cases he : x = e
  · rw [he]
    exact D.positive
  · exact R.positive x (hdom ⟨hx, fun hm => he (mem_singleton_iff.mp hm)⟩)

/-- The dual drift can be given its finite limiting value at the selected
endpoint, preserving its literal interior coefficient. The two finite drift
limits then exchange. -/
theorem ScalarRegularEndpointLimits.exists_dual_extension
    {a b : ℝ → ℝ} {I : Set ℝ} {e : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I e) :
    ∃ bDual : ℝ → ℝ,
      EqOn bDual (fun x => deriv a x - b x) I ∧
      ScalarDiffusionRegularOn a bDual I ∧ ScalarRegularEndpointLimits a bDual I e := by
  classical
  obtain ⟨d, hd⟩ := D.dual_drift_limit
  let bDual (x : ℝ) := if x = e then d else deriv a x - b x
  have hEq : EqOn bDual (fun x => deriv a x - b x) I := fun _ hx =>
    ite_eq_right (ne_of_mem_of_not_mem hx D.endpoint_outside)
  have hBd : Tendsto bDual (𝓝[I] e) (𝓝 (bDual e)) := by
    rw [show bDual e = d from ite_eq_left rfl]
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hEq hx).symm
  have hBdual : Tendsto (fun x => deriv a x - bDual x) (𝓝[I] e) (𝓝 (b e)) := by
    apply D.drift_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hEq hx, sub_sub_cancel]
  refine ⟨bDual, hEq, { R.dual with drift := R.dual.drift.congr hEq }, ?_⟩
  exact ⟨D.endpoint_outside, D.positive, D.diffusion_limit, hBd, b e, hBdual⟩

private theorem Ioo_subset_of_endpoint_complement
    {l u : ℝ} {I : Set ℝ} (isLower : Bool)
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I) : Ioo l u ⊆ I := by
  intro x hx
  apply hdom
  refine ⟨Ioo_subset_Icc_self hx, ?_⟩
  cases isLower
  · intro h
    have he : x = u := mem_singleton_iff.mp h
    exact (ne_of_lt hx.2) he
  · intro h
    have he : x = l := mem_singleton_iff.mp h
    exact (ne_of_gt hx.1) he

private theorem yw_bound_on_closed_segment
    {σ ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) {K : ℝ≥0} {l u : ℝ}
    (hlu : l < u) (hσ : ContinuousOn σ (Icc l u))
    (hnoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
      (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|) :
    ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y| := by
  intro x hx y hy hxy
  let c := (l + u) / 2
  have hc : c ∈ Ioo l u := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  let f (z p : ℝ) := (1-z)*p + z*c
  let F := 𝓝[Ioo (0 : ℝ) 1] 0
  have : NeBot F := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact left_mem_Icc.mpr zero_le_one
  have hMem (z p : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Icc l u) :
      f z p ∈ Ioo l u := by
    have hz0 : 0 < 1-z := sub_pos.mpr hz.2
    have h1 := mul_nonneg hz0.le (sub_nonneg.mpr hp.1)
    have h2 := mul_pos hz.1 (sub_pos.mpr hc.1)
    have h3 := mul_nonneg hz0.le (sub_nonneg.mpr hp.2)
    have h4 := mul_pos hz.1 (sub_pos.mpr hc.2)
    exact ⟨by dsimp [f]; nlinarith, by dsimp [f]; nlinarith⟩
  have hParam : ∀ᶠ z in F, z ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hLimit (p : ℝ) (hp : p ∈ Icc l u) :
      Tendsto (fun z => σ (f z p)) F (𝓝 (σ p)) := by
    have hCont : Continuous (fun z => f z p) := by dsimp [f]; fun_prop
    have hPoint : Tendsto (fun z => f z p) F (𝓝 p) := by
      have h := (hCont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
      simpa only [f, sub_zero, one_mul, zero_mul, add_zero] using h
    have hWithin : Tendsto (fun z => f z p) F (𝓝[Icc l u] p) :=
      tendsto_nhdsWithin_iff.mpr ⟨hPoint, hParam.mono fun z hz => Ioo_subset_Icc_self (hMem z p hz hp)⟩
    exact (hσ p hp).tendsto.comp hWithin
  apply le_of_tendsto (((hLimit x hx).sub (hLimit y hy)).pow 2)
  filter_upwards [hParam] with z hz
  have hz0 : 0 < 1-z := sub_pos.mpr hz.2
  have hDiff : f z x - f z y = (1-z) * (x-y) := by dsimp [f]; ring
  have hne : f z x ≠ f z y := by
    exact sub_ne_zero.mp (hDiff ▸ mul_ne_zero hz0.ne' (sub_ne_zero.mpr hxy))
  have hLe : |f z x - f z y| ≤ |x-y| := by
    rw [hDiff, abs_mul, abs_of_nonneg hz0.le]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hz.1])
  exact (hnoise _ (hMem z x hz hx) _ (hMem z y hz hy) hne).trans
    (mul_le_mul_of_nonneg_left (hρ.monotone (abs_pos.mpr (sub_ne_zero.mpr hne))
      (abs_pos.mpr (sub_ne_zero.mpr hxy)) hLe) K.coe_nonneg)

/-- The original interior YW drift and square-root noise bounds extend to the
actual finite regular endpoint. The same modulus is retained even if it is
discontinuous. The factor of two is the source SDE normalization. -/
theorem ScalarRegularEndpointLimits.compact_coefficients
    {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b I)
    (isLower : Bool) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|) :
    LipschitzOnWith L b (Icc l u) ∧
    ContinuousOn (fun x => Real.sqrt (2 * a x)) (Icc l u) ∧
    ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≠ y →
      (Real.sqrt (2 * a x) - Real.sqrt (2 * a y))^2 ≤ (2 : ℝ) * ρ |x-y| := by
  obtain ⟨hac, hbc⟩ := D.continuousOn_compact R hdom
  have hin := Ioo_subset_of_endpoint_complement isLower hdom
  refine ⟨?_, Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hac), ?_⟩
  · rw [← closure_Ioo hlu.ne] at hbc ⊢
    exact LipschitzOnWith.closure hbc (hb.mono hin)
  · intro x hx y hy hxy
    have h := yw_bound_on_closed_segment hρ (K := 1) hlu
      (Real.continuous_sqrt.comp_continuousOn hac)
      (fun p hp q hq hpq => by simpa using hnoise p (hin hp) q (hin hq) hpq)
      x hx y hy hxy
    have hs (z : ℝ) : Real.sqrt (2 * a z) = Real.sqrt 2 * Real.sqrt (a z) :=
      Real.sqrt_mul (by norm_num) _
    rw [hs x, hs y, ← mul_sub, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (by simpa using h) (by norm_num)

/-- The finite limits of the two drifts extend the interior derivative
of the diffusion coefficient continuously to the selected regular end. -/
theorem ScalarRegularEndpointLimits.exists_continuous_deriv_on_compact
    {a b : ℝ → ℝ} {I : Set ℝ} {l u e : ℝ} (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I e) (hdom : Icc l u \ {e} ⊆ I) :
    ∃ a' : ℝ → ℝ, ContinuousOn a' (Icc l u) ∧ EqOn a' (deriv a) I := by
  classical
  obtain ⟨d, hd⟩ := D.dual_drift_limit
  let a' (x : ℝ) := if x = e then d + b e else deriv a x
  have heq : EqOn a' (deriv a) I := fun x hx =>
    ite_eq_right (ne_of_mem_of_not_mem hx D.endpoint_outside)
  have hcI : ContinuousOn a' I :=
    (R.diffusion.continuousOn_deriv_of_isOpen R.isOpen le_rfl).congr heq
  have hLim : Tendsto (deriv a) (𝓝[I] e) (𝓝 (d + b e)) := by
    simpa only [sub_add_cancel] using hd.add D.drift_limit
  have hLim' : ContinuousWithinAt a' I e := by
    change Tendsto a' (𝓝[I] e) (𝓝 (a' e))
    rw [show a' e = d + b e from ite_eq_left rfl]
    apply hLim.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (heq hx).symm
  exact ⟨a', continuousOn_compact_of_endpoint_limit R.isOpen hcI hLim' hdom, heq⟩

/-- The finite limits of the two drifts bound the interior derivative of
the diffusion coefficient up to the selected regular end. Nondegeneracy and
the mean-value theorem then give a genuine Lipschitz noise on the whole
closed compact interval. -/
theorem ScalarRegularEndpointLimits.exists_lipschitzOn_sqrt_two_compact
    {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b I)
    (isLower : Bool) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => Real.sqrt (2 * a x)) (Icc l u) := by
  obtain ⟨a', ha'c, heq⟩ := D.exists_continuous_deriv_on_compact R hdom
  let σ (x : ℝ) := Real.sqrt (2 * a x)
  have hσ : ContinuousOn σ (Icc l u) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (D.continuousOn_compact R hdom).1)
  have hσ_pos : ∀ x ∈ Icc l u, 0 < σ x := fun x hx =>
    Real.sqrt_pos.2 (mul_pos (by norm_num) (D.positive_on_compact R hdom x hx))
  let σ' (x : ℝ) := a' x / σ x
  have hσ' : ContinuousOn σ' (Icc l u) := ha'c.div hσ (fun x hx => (hσ_pos x hx).ne')
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ'
  have hInner := Ioo_subset_of_endpoint_complement isLower hdom
  have hDeriv (x : ℝ) (hx : x ∈ Ioo l u) : HasDerivAt σ (σ' x) x := by
    have hxI := hInner hx
    have hA := (R.diffusion.differentiableOn_one x hxI).differentiableAt (R.isOpen.mem_nhds hxI)
    have h := (hA.hasDerivAt.const_mul 2).sqrt
      (mul_pos (show (0 : ℝ) < 2 by norm_num) (R.positive x hxI)).ne'
    change HasDerivAt σ (a' x / σ x) x
    rw [heq hxI, show deriv a x / σ x = 2 * deriv a x / (2 * σ x) by ring]
    exact h
  have hL : LipschitzOnWith C.toNNReal σ (Ioo l u) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x hx => (hDeriv x hx).differentiableAt)
      (fun x hx => by
        rw [(hDeriv x hx).deriv]
        exact NNReal.coe_le_coe.mp ((hC x (Ioo_subset_Icc_self hx)).trans (Real.le_coe_toNNReal C)))
      (convex_Ioo l u)
  refine ⟨C.toNNReal, ?_⟩
  rw [← closure_Ioo hlu.ne] at hσ ⊢
  exact LipschitzOnWith.closure hσ hL

end InterlacingDiffusions
