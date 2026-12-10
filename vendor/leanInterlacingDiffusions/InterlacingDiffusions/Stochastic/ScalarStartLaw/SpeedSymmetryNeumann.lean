module

public import InterlacingDiffusions.Analysis.CompactDirichletResolvent

/-! The compact Neumann Poisson problem and its speed-primitive transform
with genuine conservative-absorption endpoint values for the dual. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)

private theorem flux_of_fluxSolution {c k A C rate : ℝ} {f : ℝ → ℝ} (hk : 0 < k)
    {Y : ℝ → ℝ × ℝ} (hY : IsScalarPoissonFluxSolution a b c k rate f A C Y)
    {t : ℝ} (ht : t ∈ Ioo A C) :
    scalarScaleFlux a b c k (fun z => (Y z).1) t = (Y t).2 := by
  have hD : HasDerivAt (fun z => (Y z).1)
      (scalarScaleDensity a b c k t * (Y t).2) t :=
    ((hY t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).fst
  rw [scalarScaleFlux, hD.deriv, mul_comm, mul_div_cancel_right₀ _ (scalarScaleDensity_pos a b c hk t).ne']

include R in
/-- Positive discount and exact source regularity solve the actual compact
Poisson equation with two reflecting boundary conditions. -/
theorem exists_compact_neumann_poisson {A l u C rate : ℝ}
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo A C) ∧
      (∀ z ∈ Icc l u, rate * v z - scalarDiffusionGenerator a b v z = f z) ∧
      deriv v l = 0 ∧ deriv v u = 0 := by
  have hAC := hAl.trans (hlu.trans huC)
  have hlJ : l ∈ Ioo A C := ⟨hAl, hlu.trans huC⟩
  have huJ : u ∈ Ioo A C := ⟨hAl.trans hlu, huC⟩
  have hJI : Ioo A C ⊆ I := Ioo_subset_Icc_self.trans hseg
  have hlI := hJI hlJ
  have h₁ : (0 : ℝ) < 1 := by norm_num
  let RJ : ScalarDiffusionRegularOn a b (Ioo A C) := {
    isOpen := isOpen_Ioo
    ordConnected := ordConnected_Ioo
    diffusion := R.diffusion.mono hJI
    positive := fun z hz => R.positive z (hJI hz)
    drift := R.drift.mono hJI }
  obtain ⟨Y, hY₀, hY, _, _⟩ := R.exists_poisson_flux_ivp (rate := rate) hlI h₁
    hAC hseg (f := fun _ => 0) continuousOn_const (1,0)
  obtain ⟨Z, hZ₀, hZ, _, _⟩ := R.exists_poisson_flux_ivp (rate := rate) hlI h₁
    hAC hseg (f := fun _ => 0) continuousOn_const (0,1)
  obtain ⟨P, _, hP, _, _⟩ := R.exists_poisson_flux_ivp (rate := rate) hlI h₁
    hAC hseg hf (0,0)
  let M := scalarFluxBoundaryMap (fun z => (Y z).swap) (fun z => (Z z).swap) l u
  have hker (α : ℝ × ℝ) (hα : M α = 0) : α = 0 := by
    let H : ℝ → ℝ × ℝ := fun z => α.1 • Y z + α.2 • Z z
    have hH : IsScalarPoissonFluxSolution a b l 1 rate (fun _ => 0) A C H :=
      poissonFlux_homogeneous_combination hY hZ α.1 α.2
    obtain ⟨hHC, hHL⟩ := R.poisson_of_flux hlI h₁ hseg continuousOn_const H hH
    have hleft : (H l).2 = 0 := congrArg Prod.fst hα
    have hright : (H u).2 = 0 := congrArg Prod.snd hα
    have hz := RJ.eqOn_zero_of_homogeneousPoisson hHC hlJ h₁ hlJ huJ hlu hRate
      (fun z hz => by
        simpa only [sub_zero] using hHL z ⟨hAl.trans_le hz.1, hz.2.trans_lt huC⟩)
      (by rw [flux_of_fluxSolution h₁ hH hlJ, hleft, mul_zero])
      (by rw [flux_of_fluxSolution h₁ hH huJ, hright, mul_zero])
    let x := (l + u) / 2
    have hx : x ∈ Ioo l u := by dsimp [x]; constructor <;> linarith
    have hxJ : x ∈ Ioo A C := ⟨hAl.trans hx.1, hx.2.trans huC⟩
    have hVx : (H x).1 = 0 := hz (Ioo_subset_Icc_self hx)
    have he : (fun z => (H z).1) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun z hz' => hz (Ioo_subset_Icc_self hz')
    have hd : deriv (fun z => (H z).1) x = 0 := by simpa only [deriv_const] using he.deriv_eq
    have hFx : (H x).2 = 0 := by
      rw [← flux_of_fluxSolution h₁ hH hxJ, scalarScaleFlux, hd, zero_div]
    have hZero : IsScalarPoissonFluxSolution a b l 1 rate (fun _ => 0) A C (fun _ => 0) := by
      simpa only [zero_smul, add_zero] using poissonFlux_homogeneous_combination hY hZ 0 0
    have hAll := R.poissonFlux_unique hlI h₁ hseg hH hZero hxJ (Prod.ext hVx hFx)
    have hHA : H A = α := by
      dsimp only [H]
      rw [hY₀, hZ₀]
      ext <;> simp
    exact hHA.symm.trans (hAll ⟨le_rfl, hAC.le⟩)
  have hsurj : Function.Surjective M := by
    apply LinearMap.injective_iff_surjective.mp
    intro α β he
    have hh : M (α - β) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp (hker _ hh)
  obtain ⟨α, hα⟩ := hsurj ((P l).2, (P u).2)
  let H : ℝ → ℝ × ℝ := fun z => P z - α.1 • Y z - α.2 • Z z
  have hH : IsScalarPoissonFluxSolution a b l 1 rate f A C H :=
    poissonFlux_subtract_homogeneous hP hY hZ α.1 α.2
  obtain ⟨hHC, hHEq⟩ := R.poisson_of_flux hlI h₁ hseg hf H hH
  have hleft : (H l).2 = 0 := by
    have hh := congrArg Prod.fst hα
    change α.1 * (Y l).2 + α.2 * (Z l).2 = (P l).2 at hh
    change (P l).2 - α.1 * (Y l).2 - α.2 * (Z l).2 = 0
    linarith only [hh]
  have hright : (H u).2 = 0 := by
    have hh := congrArg Prod.snd hα
    change α.1 * (Y u).2 + α.2 * (Z u).2 = (P u).2 at hh
    change (P u).2 - α.1 * (Y u).2 - α.2 * (Z u).2 = 0
    linarith only [hh]
  have hzero (z : ℝ) (hz : z ∈ Ioo A C) (h : (H z).2 = 0) :
      deriv (fun x => (H x).1) z = 0 := by
    have hh := flux_of_fluxSolution h₁ hH hz
    rw [h, scalarScaleFlux, div_eq_zero_iff] at hh
    exact hh.resolve_right (scalarScaleDensity_pos a b l h₁ z).ne'
  exact ⟨fun x => (H x).1, hHC, fun z hz => by
    linarith only [hHEq z ⟨hAl.trans_le hz.1, hz.2.trans_lt huC⟩],
    hzero l hlJ hleft, hzero u huJ hright⟩

include R in
/-- The speed integral of a compact Neumann solution satisfies the dual
interior Poisson equation and the actual absorbed endpoint values for
the integrated test. Endpoint values are derived from both flux traces. -/
theorem compact_neumann_speedPrimitive_absorbed {A l u C rate c k : ℝ}
    (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (hc : c ∈ Ioo A C) (hk : 0 < k) (hRate : 0 < rate)
    {v f : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioo A C)) (hf : ContinuousOn f I)
    (hEq : ∀ z ∈ Icc l u, rate * v z - scalarDiffusionGenerator a b v z = f z)
    (hvl : deriv v l = 0) (hvu : deriv v u = 0) :
    let w := scalarSpeedIntegral a b c k l v
    let g := scalarSpeedIntegral a b c k l f
    ContDiffOn ℝ 2 w (Ioo A C) ∧ ContinuousOn g (Ioo A C) ∧
      (∀ z ∈ Icc l u, rate * w z - scalarDiffusionGenerator a (fun y => deriv a y - b y) w z = g z) ∧
      w l = g l / rate ∧ w u = g u / rate := by
  let J := Ioo A C
  let w := scalarSpeedIntegral a b c k l v
  let g := scalarSpeedIntegral a b c k l f
  have hJI : J ⊆ I := Ioo_subset_Icc_self.trans hseg
  let RJ : ScalarDiffusionRegularOn a b J := {
    isOpen := isOpen_Ioo
    ordConnected := ordConnected_Ioo
    diffusion := R.diffusion.mono hJI
    positive := fun z hz => R.positive z (hJI hz)
    drift := R.drift.mono hJI }
  have hJ (z : ℝ) (hz : z ∈ Icc l u) : z ∈ J := ⟨hAl.trans_le hz.1, hz.2.trans_lt huC⟩
  have hl : l ∈ J := hJ l ⟨le_rfl, hlu.le⟩
  have hu : u ∈ J := hJ u ⟨hlu.le, le_rfl⟩
  have hmf : ContDiffOn ℝ 1 (scalarSpeedDensity a b c k) J := by
    change ContDiffOn ℝ 1 (fun z => 1 / (a z * scalarScaleDensity a b c k z)) J
    exact contDiffOn_const.div (RJ.diffusion.mul (RJ.scaleDensity_contDiffOn hc k)) (fun z hz =>
      (mul_pos (RJ.positive z hz) (scalarScaleDensity_pos a b c hk z)).ne')
  have hd (z : ℝ) (hz : z ∈ J) : HasDerivAt w (scalarSpeedDensity a b c k z * v z) z :=
    RJ.hasDerivAt_speedIntegral hv.continuousOn hc hk hl hz
  have hC : ContDiffOn ℝ 2 w J := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen (show IsOpen J from isOpen_Ioo)]
    exact ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, by simp,
      (hmf.mul (hv.of_le (by norm_num))).congr (fun z hz => (hd z hz).deriv)⟩
  have hGc : ContinuousOn g J := fun z hz =>
    (RJ.hasDerivAt_speedIntegral (hf.mono hJI) hc hk hl hz).continuousAt.continuousWithinAt
  have hlF : scalarScaleFlux a b c k v l = 0 := by simp [scalarScaleFlux, hvl]
  have huF : scalarScaleFlux a b c k v u = 0 := by simp [scalarScaleFlux, hvu]
  have heq (z : ℝ) (hz : z ∈ Icc l u) :
      ∀ y ∈ uIcc l z, scalarDiffusionGenerator a b v y - rate * v y = -f y := by
    intro y hy
    rw [uIcc_of_le hz.1] at hy
    linarith only [hEq y ⟨hy.1, hy.2.trans hz.2⟩]
  refine ⟨hC, hGc, ?_, ?_, ?_⟩
  · intro z hz
    linarith only [RJ.dualPoisson_speedIntegral hv (hf.mono hJI) hc hk hl (hJ z hz) (heq z hz), hlF]
  · simp [scalarSpeedIntegral]
  · apply (eq_div_iff hRate.ne').mpr
    have h := RJ.scaleFlux_sub_eq_speedIntegral hv (hf.mono hJI) hc hk hl hu
      (heq u ⟨hlu.le, le_rfl⟩)
    linarith only [h, hlF, huF]

end InterlacingDiffusions.ScalarDiffusionRegularOn
