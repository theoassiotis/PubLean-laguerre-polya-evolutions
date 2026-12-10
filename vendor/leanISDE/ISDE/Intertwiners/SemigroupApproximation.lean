import ISDE.Intertwiners.SemigroupOrbit
import ISDE.Intertwiners.ResolventApproximation
import Mathlib.Analysis.Calculus.MeanValue

/-! The contraction-semigroup implication of Ethier–Kurtz, Chapter 1,
Theorem 6.1, used in Corollary 2.29 of arXiv:2408.00717v2. -/

open Filter Set
open scoped Topology

namespace ISDE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : ℕ → Type*} [∀ n, NormedAddCommGroup (U n)] [∀ n, NormedSpace ℝ (U n)]

private theorem eventually_small_on_compact {E : ∀ n, V →L[ℝ] U n}
    (hE : ∀ n f, ‖E n f‖ ≤ 2*‖f‖)
    (hlim : ∀ f, Tendsto (fun n => ‖E n f‖) atTop (𝓝 0))
    {K : Set V} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f ∈ K, ‖E n f‖ < ε := by
  obtain ⟨S, hcover⟩ := hK.elim_finite_subcover (fun a : K => Metric.ball (a : V) (ε/4))
    (fun _ => Metric.isOpen_ball) (fun a ha =>
      mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (by positivity)⟩)
  have hS : ∀ᶠ n in atTop, ∀ a ∈ S, ‖E n a‖ < ε/2 := by
    apply (Filter.eventually_all_finset S).mpr
    intro a _
    simpa only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using
      Metric.tendsto_nhds.mp (hlim a) (ε/2) (by positivity)
  filter_upwards [hS] with n hn
  intro f hf
  obtain ⟨a, ha, hfa⟩ := by simpa only [mem_iUnion] using hcover hf
  have hdist : ‖f-(a : V)‖ < ε/4 := by simpa only [Metric.mem_ball, dist_eq_norm] using hfa
  have hb := norm_add_le (E n (f-(a : V))) (E n a)
  rw [show E n (f-(a : V)) + E n a = E n f by rw [map_sub, sub_add_cancel]] at hb
  linarith [hE n (f-(a : V)), hn a ha]

variable {P : Time → V →L[ℝ] V} {Pn : ∀ n, Time → U n →L[ℝ] U n}
variable {π : ∀ n, V →L[ℝ] U n}
variable (hC : ∀ t f, ‖P t f‖ ≤ ‖f‖) (hCn : ∀ n t f, ‖Pn n t f‖ ≤ ‖f‖)
variable (hCont : ∀ f, Continuous (fun t => P t f))
variable (hContn : ∀ n f, Continuous (fun t => Pn n t f))
variable (hAdd : ∀ s t, P (s+t) = (P s).comp (P t))
variable (hAddn : ∀ n s t, Pn n (s+t) = (Pn n s).comp (Pn n t))
variable (hZero : P 0 = ContinuousLinearMap.id ℝ V)
variable (hZeron : ∀ n, Pn n 0 = ContinuousLinearMap.id ℝ (U n))
variable (hπ : ∀ n f, ‖π n f‖ ≤ ‖f‖)
variable (R : GeneratorResolvent P 1) (Rn : ∀ n, GeneratorResolvent (Pn n) 1)
variable (hR : ∀ f, ‖R.map f‖ ≤ ‖f‖) (hRn : ∀ n f, ‖(Rn n).map f‖ ≤ ‖f‖)

include hAdd in
private theorem resolvent_commutes (t : Time) (y : V) :
    R.map (P t y) = P t (R.map y) := by
  have hcomm (s : Time) : (P s).comp (P t) = (P t).comp (P s) := by
    rw [← hAdd, ← hAdd, add_comm]
  have h := (R.hasValue y).intertwine (P t) hcomm
  simpa only [one_smul, map_sub, sub_sub_cancel] using R.recover h

private noncomputable def resolventDefect (n : ℕ) : V →L[ℝ] U n :=
  (Rn n).map.comp (π n) - (π n).comp R.map

include hR hRn hπ in
private theorem norm_resolventDefect (n : ℕ) (y : V) :
    ‖resolventDefect (π := π) R Rn n y‖ ≤ 2*‖y‖ := by
  change ‖(Rn n).map (π n y) - π n (R.map y)‖ ≤ _
  have h := (norm_sub_le ((Rn n).map (π n y)) (π n (R.map y))).trans
    (add_le_add ((hRn n _).trans (hπ n _)) ((hπ n _).trans (hR _)))
  linarith

include hCn hCont hContn hAdd hAddn hZero hZeron hπ hR hRn in
private theorem eventually_semigroup_on_resolvent_square
    (hlim : ∀ y, Tendsto (fun n => ‖resolventDefect (π := π) R Rn n y‖) atTop (𝓝 0))
    (x : V) (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ≤ T,
      ‖Pn n t (π n (R.map (R.map x))) - π n (P t (R.map (R.map x)))‖ < ε := by
  let y := R.map x
  let f := R.map y
  let E := resolventDefect (π := π) R Rn
  let J (n : ℕ) := (Rn n).map.comp (π n)
  let u (n : ℕ) (s : ℝ) := J n (P s.toNNReal y)
  let δ := ε / (2 * ((T : ℝ)+2))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hε (by linarith [T.coe_nonneg])
  let Kx := (fun s : ℝ => P s.toNNReal x) '' Icc (0 : ℝ) (T : ℝ)
  let Ky := (fun s : Time => P s y) '' Icc 0 T
  have hKx : IsCompact Kx := isCompact_Icc.image ((hCont x).comp continuous_real_toNNReal)
  have hKy : IsCompact Ky := isCompact_Icc.image (hCont y)
  have hsmall_x := eventually_small_on_compact (E := E) (norm_resolventDefect (π := π) hπ R Rn hR hRn)
    hlim hKx hδ
  have hsmall_y := eventually_small_on_compact (E := E) (norm_resolventDefect (π := π) hπ R Rn hR hRn)
    hlim hKy hδ
  have hstart := Metric.tendsto_nhds.mp (hlim y) δ hδ
  filter_upwards [hsmall_x, hsmall_y, hstart] with n hn hnY hn₀
  intro t htT
  have hn₁ : ‖E n (P t y)‖ < δ := hnY _ ⟨t, ⟨zero_le,htT⟩, rfl⟩
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hn₀
  let G (n : ℕ) (s : ℝ) := Pn n ((t : ℝ)-s).toNNReal (u n s)
  have hy : HasGeneratorValue P y (y-x) := by simpa only [y, one_smul] using R.hasValue x
  have hu (n : ℕ) : Continuous (u n) := (J n).continuous.comp
    ((hCont y).comp continuous_real_toNNReal)
  have hG (n : ℕ) : Continuous (G n) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    apply tendsto_semigroup_apply (hCn n) (hContn n)
      (f := u n) (t := fun r => ((t : ℝ)-r).toNNReal)
      _ ((hu n).tendsto s)
    exact (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).tendsto s
  have hder (n : ℕ) (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (t : ℝ)) :
      HasDerivWithinAt (G n) (Pn n ((t : ℝ)-s).toNNReal (-(E n (P s.toNNReal x)))) (Ici s) s := by
    have hy' := hy.hasDerivWithinAt_orbit_right hAdd hs.1
    have hu' : HasDerivWithinAt (u n) (J n (P s.toNNReal (y-x))) (Ici s) s :=
      (J n).hasFDerivAt.comp_hasDerivWithinAt s hy'
    have huA : HasGeneratorValue (Pn n) (u n s) (u n s - π n (P s.toNNReal y)) := by
      simpa only [u, J, ContinuousLinearMap.comp_apply, one_smul] using
        (Rn n).hasValue (π n (P s.toNNReal y))
    have h := hasDerivWithinAt_semigroup_reverse (hCn n) (hContn n) (hAddn n) hs.2 hu' huA
    have he : J n (P s.toNNReal (y-x)) - (u n s - π n (P s.toNNReal y)) = -(E n (P s.toNNReal x)) := by
      rw [map_sub, map_sub]
      change J n (P s.toNNReal y) - J n (P s.toNNReal x) -
        (J n (P s.toNNReal y) - π n (P s.toNNReal y)) =
        -(J n (P s.toNNReal x) - π n (R.map (P s.toNNReal x)))
      rw [resolvent_commutes hAdd R]
      abel
    rwa [he] at h
  have hdiff : ‖G n (t : ℝ) - G n 0‖ ≤ δ*(t : ℝ) := by
    have hb (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (t : ℝ)) :
        ‖Pn n ((t : ℝ)-s).toNNReal (-(E n (P s.toNNReal x)))‖ ≤ δ := by
      exact (hCn n _ _).trans (by
        rw [norm_neg]
        exact (hn _ ⟨s, ⟨hs.1, hs.2.le.trans (by exact_mod_cast htT)⟩, rfl⟩).le)
    simpa only [sub_zero] using
      norm_image_sub_le_of_norm_deriv_right_le_segment (hG n).continuousOn (hder n) hb
        (t : ℝ) (right_mem_Icc.mpr t.coe_nonneg)
  have h0 : G n 0 = Pn n t (J n y) := by
    simp only [G, u, sub_zero, Real.toNNReal_zero, Real.toNNReal_coe, hZero, ContinuousLinearMap.id_apply]
  have h1 : G n (t : ℝ) = J n (P t y) := by
    simp only [G, u, sub_self, Real.toNNReal_zero, Real.toNNReal_coe, hZeron, ContinuousLinearMap.id_apply]
  have e0 : ‖Pn n t (π n f) - G n 0‖ ≤ ‖E n y‖ := by
    rw [h0, ← map_sub]
    exact (hCn n _ _).trans_eq (by
      rw [norm_sub_rev]
      rfl)
  have e1 : ‖G n (t : ℝ) - π n (P t f)‖ = ‖E n (P t y)‖ := by
    rw [h1]
    change _ = ‖J n (P t y) - π n (R.map (P t y))‖
    rw [resolvent_commutes hAdd R]
  have ht := (dist_triangle (Pn n t (π n f)) (G n 0) (π n (P t f))).trans
    (add_le_add le_rfl (dist_triangle (G n 0) (G n (t : ℝ)) (π n (P t f))))
  simp only [dist_eq_norm, e1] at ht
  have hb : ‖Pn n t (π n f) - π n (P t f)‖ ≤ ‖E n y‖ + (δ*(t : ℝ) + ‖E n (P t y)‖) :=
    ht.trans (add_le_add e0 (add_le_add (by simpa only [norm_sub_rev] using hdiff) le_rfl))
  have hδε : δ * ((T : ℝ)+2) = ε/2 := by
    dsimp [δ]
    field_simp
  have hδt : δ*(t:ℝ) ≤ δ*(T:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast htT) hδ.le
  change ‖Pn n t (π n f) - π n (P t f)‖ < ε
  linarith

variable [CompleteSpace V]

include hC hCn hCont hContn hAdd hAddn hZero hZeron hπ hR hRn in
/-- Semigroup convergence on each test, uniformly over bounded time intervals,
from convergence of the shift-one resolvents. -/
theorem eventually_uniform_semigroup_of_resolvent
    (hlim : ∀ y, Tendsto (fun n => ‖(Rn n).map (π n y) - π n (R.map y)‖) atTop (𝓝 0))
    (f : V) (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ≤ T, ‖Pn n t (π n f) - π n (P t f)‖ < ε := by
  let e (n : ℕ) (t : Time) : V →L[ℝ] U n := (Pn n t).comp (π n) - (π n).comp (P t)
  have hLip (n : ℕ) (t : Time) (z : V) : ‖e n t z‖ ≤ 2*‖z‖ := by
    change ‖Pn n t (π n z) - π n (P t z)‖ ≤ _
    have h := (norm_sub_le (Pn n t (π n z)) (π n (P t z))).trans
      (add_le_add ((hCn n _ _).trans (hπ n _)) ((hπ n _).trans (hC _ _)))
    linarith
  have hR_dense := denseRange_generatorResolvent hCont hAdd hZero R
  have hRR := hR_dense.comp hR_dense R.map.continuous
  obtain ⟨z, ⟨x, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hRR f) (ε/4) (by positivity)
  have hz := eventually_semigroup_on_resolvent_square (π := π) hCn hCont hContn hAdd hAddn
    hZero hZeron hπ R Rn hR hRn hlim x T (half_pos hε)
  filter_upwards [hz] with n hn
  intro t ht
  change ‖e n t f‖ < ε
  have he : ‖e n t (R.map (R.map x))‖ < ε/2 := hn t ht
  rw [dist_eq_norm] at hdist
  change ‖f - R.map (R.map x)‖ < ε/4 at hdist
  have hb := norm_add_le (e n t (f - R.map (R.map x))) (e n t (R.map (R.map x)))
  rw [show e n t (f - R.map (R.map x)) + e n t (R.map (R.map x)) = e n t f by
    rw [map_sub, sub_add_cancel]] at hb
  linarith [hLip n t (f - R.map (R.map x))]

include hC hCn hCont hContn hAdd hAddn hZero hZeron hπ hR hRn in
/-- Fixed-time semigroup convergence for contractive pullbacks between the
varying Banach spaces. -/
theorem tendsto_semigroup_of_resolvent
    (hlim : ∀ y, Tendsto (fun n => ‖(Rn n).map (π n y) - π n (R.map y)‖) atTop (𝓝 0))
    (f : V) (t : Time) :
    Tendsto (fun n => ‖Pn n t (π n f) - π n (P t f)‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_uniform_semigroup_of_resolvent (π := π) hC hCn hCont hContn
    hAdd hAddn hZero hZeron hπ R Rn hR hRn hlim f t hε] with n hn
  simpa only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using hn t le_rfl

end ISDE
