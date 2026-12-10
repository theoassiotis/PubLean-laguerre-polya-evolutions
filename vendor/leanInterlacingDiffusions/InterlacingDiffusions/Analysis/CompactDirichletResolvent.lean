module

public import InterlacingDiffusions.Analysis.CompactDirichletResolventBoundary
import Mathlib.Tactic

/-! A genuine compact positive-discount Dirichlet resolvent under exact (R).
Actual flux IVPs and the proved invertible boundary map supply existence. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped NNReal Topology Interval
namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)

include R in
/-- Positive-discount compact Dirichlet Poisson solutions are constructed
under (R), using actual IVPs and genuine boundary inversion. -/
theorem exists_compact_dirichlet_poisson {A l u C rate : ℝ}
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo A C) ∧
      (∀ z ∈ Icc l u, rate*v z-scalarDiffusionGenerator a b v z = f z) ∧ v l = 0 ∧ v u = 0 := by
  have hAC : A < C := hAl.trans (hlu.trans huC)
  have hlI : l ∈ I := hseg ⟨hAl.le,(hlu.trans huC).le⟩
  obtain ⟨Y,hY0,hY,_hYC,_hYL⟩ := R.exists_poisson_flux_ivp hlI (by norm_num : (0 : ℝ) < 1)
    hAC hseg (f := fun _ => 0) continuousOn_const (1,0)
  obtain ⟨Z,hZ0,hZ,_hZC,_hZL⟩ := R.exists_poisson_flux_ivp hlI (by norm_num : (0 : ℝ) < 1)
    hAC hseg (f := fun _ => 0) continuousOn_const (0,1)
  obtain ⟨P,_hP0,hP,_hPC,_hPL⟩ := R.exists_poisson_flux_ivp hlI (by norm_num : (0 : ℝ) < 1)
    hAC hseg hf (0,0)
  have hsurj := R.poissonFlux_boundary_surjective hlI (by norm_num : (0 : ℝ) < 1)
    hAl hlu huC hseg hRate hY0 hZ0 hY hZ
  obtain ⟨α,hα⟩ := hsurj ((P l).1,(P u).1)
  let H : ℝ → ℝ × ℝ := fun t => P t-α.1 • Y t-α.2 • Z t
  have hH : IsScalarPoissonFluxSolution a b l 1 rate f A C H :=
    poissonFlux_subtract_homogeneous hP hY hZ α.1 α.2
  obtain ⟨hHC,hHL⟩ := R.poisson_of_flux hlI (by norm_num : (0 : ℝ) < 1) hseg hf H hH
  refine ⟨fun t => (H t).1,hHC,?_,?_,?_⟩
  · intro z hz
    have h := hHL z ⟨hAl.trans_le hz.1,hz.2.trans_lt huC⟩
    linarith only [h]
  · have h := congrArg Prod.fst hα
    change α.1*(Y l).1+α.2*(Z l).1 = (P l).1 at h
    change (P l).1-α.1*(Y l).1-α.2*(Z l).1 = 0
    linarith only [h]
  · have h := congrArg Prod.snd hα
    change α.1*(Y u).1+α.2*(Z u).1 = (P u).1 at h
    change (P u).1-α.1*(Y u).1-α.2*(Z u).1 = 0
    linarith only [h]

private lemma generator_sub_on {U : Set ℝ} (hU : IsOpen U) {v w : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U) {z : ℝ} (hz : z ∈ U) :
    scalarDiffusionGenerator a b (v-w) z = scalarDiffusionGenerator a b v z-scalarDiffusionGenerator a b w z := by
  have hdv : ContDiffOn ℝ 1 (deriv v) U :=
    (contDiffOn_succ_iff_deriv_of_isOpen hU).mp (show ContDiffOn ℝ (1+1) v U from hv) |>.2.2
  have hdw : ContDiffOn ℝ 1 (deriv w) U :=
    (contDiffOn_succ_iff_deriv_of_isOpen hU).mp (show ContDiffOn ℝ (1+1) w U from hw) |>.2.2
  have hfirst (t) (ht : t ∈ U) : deriv (v-w) t = deriv v t-deriv w t :=
    deriv_sub ((hv.differentiableOn (by norm_num) t ht).differentiableAt (hU.mem_nhds ht))
      ((hw.differentiableOn (by norm_num) t ht).differentiableAt (hU.mem_nhds ht))
  have he : deriv (v-w) =ᶠ[𝓝 z] deriv v-deriv w :=
    Filter.Eventually.mono (hU.mem_nhds hz) fun t ht => hfirst t ht
  have hsecond : deriv (deriv (v-w)) z = deriv (deriv v) z-deriv (deriv w) z :=
    he.deriv_eq.trans (deriv_sub
      ((hdv.differentiableOn (by norm_num) z hz).differentiableAt (hU.mem_nhds hz))
      ((hdw.differentiableOn (by norm_num) z hz).differentiableAt (hU.mem_nhds hz)))
  rw [scalarDiffusionGenerator,hfirst z hz,hsecond,scalarDiffusionGenerator,scalarDiffusionGenerator]
  ring

include R in
/-- Positive-discount Dirichlet uniqueness is equality on the actual compact
carrier, allowing irrelevant outside-domain extensions to differ. -/
theorem compact_dirichlet_poisson_unique {A l u C rate : ℝ}
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    {v w f : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioo A C)) (hw : ContDiffOn ℝ 2 w (Ioo A C))
    (hvEq : ∀ z ∈ Icc l u, rate*v z-scalarDiffusionGenerator a b v z = f z)
    (hwEq : ∀ z ∈ Icc l u, rate*w z-scalarDiffusionGenerator a b w z = f z)
    (hvl : v l = 0) (hvu : v u = 0) (hwl : w l = 0) (hwu : w u = 0) :
    EqOn v w (Icc l u) := by
  have hJI : Ioo A C ⊆ I := Ioo_subset_Icc_self.trans hseg
  let RJ : ScalarDiffusionRegularOn a b (Ioo A C) := {
    isOpen := isOpen_Ioo
    ordConnected := ordConnected_Ioo
    diffusion := R.diffusion.mono hJI
    positive := fun z hz => R.positive z (hJI hz)
    drift := R.drift.mono hJI }
  have hlJ : l ∈ Ioo A C := ⟨hAl,hlu.trans huC⟩
  have huJ : u ∈ Ioo A C := ⟨hAl.trans hlu,huC⟩
  have hh := RJ.eqOn_zero_of_homogeneousPoisson (hv.sub hw) (c := l) (k := 1) hlJ (by norm_num)
    hlJ huJ hlu hRate
    (fun z hz => by
      change scalarDiffusionGenerator a b (v-w) z = rate*(v z-w z)
      rw [generator_sub_on isOpen_Ioo hv hw ⟨hAl.trans_le hz.1,hz.2.trans_lt huC⟩]
      change scalarDiffusionGenerator a b v z-scalarDiffusionGenerator a b w z = rate*(v z-w z)
      linarith only [hvEq z hz,hwEq z hz])
    (by simp only [hvl,hwl,sub_self,zero_mul])
    (by simp only [hvu,hwu,sub_self,zero_mul])
  intro z hz
  exact sub_eq_zero.mp (hh hz)

/-- The actual constructed compact Dirichlet resolvent. Values outside the
larger open compact carrier are irrelevant and no regularity is asserted there. -/
def compactDirichletResolvent {A l u C rate : ℝ}
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) : ℝ → ℝ :=
  (R.exists_compact_dirichlet_poisson hAl hlu huC hseg hRate f hf).choose

/-- Every actual analytic property of the constructed resolvent is proved. -/
theorem compactDirichletResolvent_spec {A l u C rate : ℝ}
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    ContDiffOn ℝ 2 (R.compactDirichletResolvent hAl hlu huC hseg hRate f hf) (Ioo A C) ∧
      (∀ z ∈ Icc l u, rate*(R.compactDirichletResolvent hAl hlu huC hseg hRate f hf) z-
        scalarDiffusionGenerator a b (R.compactDirichletResolvent hAl hlu huC hseg hRate f hf) z = f z) ∧
      (R.compactDirichletResolvent hAl hlu huC hseg hRate f hf) l = 0 ∧
      (R.compactDirichletResolvent hAl hlu huC hseg hRate f hf) u = 0 :=
  (R.exists_compact_dirichlet_poisson hAl hlu huC hseg hRate f hf).choose_spec

/-- The compact bound of the actual resolvent is constructed independently of
any stochastic observation horizon. -/
theorem compactDirichletResolvent_bounded {A l u C rate : ℝ}
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    ∃ D : ℝ≥0, ∀ z ∈ Icc l u,
      ‖R.compactDirichletResolvent hAl hlu huC hseg hRate f hf z‖ ≤ (D : ℝ) := by
  have hv := (R.compactDirichletResolvent_spec hAl hlu huC hseg hRate f hf).1.continuousOn.mono
    (show Icc l u ⊆ Ioo A C from fun z hz => ⟨hAl.trans_le hz.1,hz.2.trans_lt huC⟩)
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hv
  exact ⟨⟨max D 0,le_max_right _ _⟩,fun z hz => (hD z hz).trans (le_max_left _ _)⟩

/-- The actual constructed compact Dirichlet resolvent is symmetric against
the literal source speed density. No stochastic or analytic symmetry premise
is supplied. -/
theorem compactDirichletResolvent_speed_symmetry {A l u C rate : ℝ}
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (f g : ℝ → ℝ) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    {c k : ℝ} (hc : c ∈ Ioo A C) (hk : 0 < k) :
    (∫ z in l..u, scalarSpeedDensity a b c k z *
      R.compactDirichletResolvent hAl hlu huC hseg hRate g hg z * f z) =
    ∫ z in l..u, scalarSpeedDensity a b c k z *
      R.compactDirichletResolvent hAl hlu huC hseg hRate f hf z * g z := by
  let v := R.compactDirichletResolvent hAl hlu huC hseg hRate f hf
  let w := R.compactDirichletResolvent hAl hlu huC hseg hRate g hg
  obtain ⟨hv,hvEq,hvl,hvu⟩ := R.compactDirichletResolvent_spec hAl hlu huC hseg hRate f hf
  obtain ⟨hw,hwEq,hwl,hwu⟩ := R.compactDirichletResolvent_spec hAl hlu huC hseg hRate g hg
  have hJI : Ioo A C ⊆ I := Ioo_subset_Icc_self.trans hseg
  let RJ : ScalarDiffusionRegularOn a b (Ioo A C) := {
    isOpen := isOpen_Ioo
    ordConnected := ordConnected_Ioo
    diffusion := R.diffusion.mono hJI
    positive := fun z hz => R.positive z (hJI hz)
    drift := R.drift.mono hJI }
  exact RJ.integral_speed_poisson_symmetry hv hw hc hk
    ⟨hAl,hlu.trans huC⟩ ⟨hAl.trans hlu,huC⟩ hlu.le
    (fun z hz => by linarith only [hvEq z hz])
    (fun z hz => by linarith only [hwEq z hz])
    (by rw [hvl,hwl]; simp) (by rw [hvu,hwu]; simp)
    (hf.mono fun z hz => hseg ⟨hAl.le.trans hz.1,hz.2.trans huC.le⟩)
    (hg.mono fun z hz => hseg ⟨hAl.le.trans hz.1,hz.2.trans huC.le⟩)

end InterlacingDiffusions.ScalarDiffusionRegularOn
