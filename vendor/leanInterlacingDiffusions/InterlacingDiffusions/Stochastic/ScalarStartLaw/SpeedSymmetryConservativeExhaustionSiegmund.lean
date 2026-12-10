module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedInteriorLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedSiegmund
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryExhaustion

/-! Compact Siegmund duality passes to the actual open-interval lifetime
laws at each pair of conservative rows. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem measureReal_contact_error (μ ν : Measure ℝ) (hμ : μ univ ≤ 1)
    (hν : ∃ η : Measure ℝ, ν = μ + η ∧ η univ = 1 - μ univ)
    (S : Set ℝ) : μ.real S ≤ ν.real S ∧ ν.real S ≤ μ.real S + (1 - μ.real univ) := by
  obtain ⟨η,hEq,hη⟩ := hν
  have hμF : μ univ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hμ
  have hηF : η univ ≠ ∞ := by
    rw [hη]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hμS := ne_top_of_le_ne_top hμF (measure_mono (subset_univ S))
  have hηS := ne_top_of_le_ne_top hηF (measure_mono (subset_univ S))
  have hηB : η.real S ≤ 1 - μ.real univ := by
    have h := ENNReal.toReal_mono hηF (measure_mono (subset_univ S))
    rw [hη,ENNReal.toReal_sub_of_le hμ ENNReal.one_ne_top,ENNReal.toReal_one] at h
    exact h
  rw [measureReal_def, measureReal_def, hEq, Measure.add_apply, ENNReal.toReal_add hμS hηS]
  exact ⟨le_add_of_nonneg_right ENNReal.toReal_nonneg, add_le_add_right hηB _⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

/-- The two actual interior lifetime kernels satisfy the source CDF
identity at any starting pair and time where both rows have total mass
one. Conservativity is expressed on the actual kernels. -/
theorem lifetime_siegmund_of_mass_one
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x y : I) (t : ℝ≥0)
    (hF : F.kernel R (x,t) univ = 1) (hG : G.kernel R.dual (y,t) univ = 1) :
    (F.kernel R (x,t)).real (Iic y.val) = (G.kernel R.dual (y,t)).real (Ici x.val) := by
  obtain ⟨U⟩ := exists_uncappedSpatialStages_of_regular hB ℱ hBa hind hnull R hc E
  obtain ⟨V⟩ := exists_uncappedSpatialStages_of_regular hB ℱ hBa hind hnull R.dual hc E
  let p := (x.val,t)
  let q := (y.val,t)
  let M (n : ℕ) := U.kernel R n p
  let N (n : ℕ) := V.kernel R.dual n q
  let μ := F.realStartKernel R p
  let ν := G.realStartKernel R.dual q
  have hμ : μ = F.kernel R (x,t) := by
    exact F.realStartKernel_apply_of_mem R p x.property
  have hν : ν = G.kernel R.dual (y,t) := by
    exact G.realStartKernel_apply_of_mem R.dual q y.property
  have hμ₁ : μ.real univ = 1 := by rw [hμ,measureReal_def,hF,ENNReal.toReal_one]
  have hν₁ : ν.real univ = 1 := by rw [hν,measureReal_def,hG,ENNReal.toReal_one]
  have hLim (S : Set ℝ) (hS : MeasurableSet S) :
      Tendsto (fun n => (M n).real S) atTop (𝓝 (μ.real S)) := by
    have hFinite : μ S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (subset_univ S)).trans (F.realStartKernel_mass_le_one R p))
    apply (ENNReal.tendsto_toReal hFinite).comp
    change Tendsto (fun n => U.kernel R n p S) atTop (𝓝 (F.realStartKernel R p S))
    rw [F.realStartKernel_eq_iSup_uncapped R U p hS]
    exact tendsto_atTop_iSup fun n m hnm => (U.kernel_monotone R p hnm) S
  have hLim' (S : Set ℝ) (hS : MeasurableSet S) :
      Tendsto (fun n => (N n).real S) atTop (𝓝 (ν.real S)) := by
    have hFinite : ν S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (subset_univ S)).trans (G.realStartKernel_mass_le_one R.dual q))
    apply (ENNReal.tendsto_toReal hFinite).comp
    change Tendsto (fun n => V.kernel R.dual n q S) atTop (𝓝 (G.realStartKernel R.dual q S))
    rw [G.realStartKernel_eq_iSup_uncapped R.dual V q hS]
    exact tendsto_atTop_iSup fun n m hnm => (V.kernel_monotone R.dual q hnm) S
  obtain ⟨i,hi⟩ := E.covers x.val x.property
  obtain ⟨j,hj⟩ := E.covers y.val y.property
  have hevent : ∀ᶠ n : ℕ in atTop,
      (M n).real (Iic y.val) ≤ (N n).real (Ici x.val) + (1 - (N n).real univ) ∧
      (N n).real (Ici x.val) ≤ (M n).real (Iic y.val) + (1 - (M n).real univ) := by
    apply eventually_atTop.mpr
    refine ⟨max i j, fun n hn => ?_⟩
    have hx := stage_inside ((le_max_left i j).trans hn) hi
    have hy := stage_inside ((le_max_right i j).trans hn) hj
    have hlu := hx.1.trans hx.2
    obtain ⟨A,C,hAl,huC,hseg⟩ := E.outer_margin R.isOpen R.ordConnected n
    have hcAC : c ∈ Ioo A C := ⟨hAl.trans (E.lower_initial n), (E.upper_initial n).trans huC⟩
    obtain ⟨X,Y,hDual⟩ := exists_compact_mixed_siegmund_of_regular hB ℱ hBa hind hnull R
      hcAC hAl hlu huC hseg
    let X₀ := X ⟨x.val,Ioo_subset_Icc_self hx⟩
    let Y₀ := Y ⟨y.val,Ioo_subset_Icc_self hy⟩
    let S := (U n).horizonFamily ⟨x.val,hx⟩
    let T := (V n).horizonFamily ⟨y.val,hy⟩
    have hMs : M n = S.killedLaw t :=
      extendStartKernel_apply_of_mem measurableSet_Ioo _ p hx
    have hNt : N n = T.killedLaw t :=
      extendStartKernel_apply_of_mem measurableSet_Ioo _ q hy
    have hX := X₀.mixedPath_law_eq_killedLaw_add_contact R hc hAl hx.1 hx.2 huC hseg hnull S true t
    have hY := Y₀.mixedPath_law_eq_killedLaw_add_contact R.dual hc hAl hy.1 hy.2 huC hseg hnull T false t
    rw [← hMs] at hX
    rw [← hNt] at hY
    have hXbounds := measureReal_contact_error (M n) _ (U.kernel_mass_le_one R n p) hX (Iic y.val)
    have hYbounds := measureReal_contact_error (N n) _ (V.kernel_mass_le_one R.dual n q) hY (Ici x.val)
    have he := hDual ⟨x.val,hx⟩ ⟨y.val,hy⟩ t
    change (Measure.map (X₀.mixedPath true t) P).real (Iic y.val) =
      (Measure.map (Y₀.mixedPath false t) P).real (Ici x.val) at he
    exact ⟨hXbounds.1.trans (he.trans_le hYbounds.2), hYbounds.1.trans (he.symm.trans_le hXbounds.2)⟩
  have hL := hLim (Iic y.val) measurableSet_Iic
  have hR := hLim' (Ici x.val) measurableSet_Ici
  have hPlus := hR.add ((tendsto_const_nhds (x := (1 : ℝ))).sub (hLim' univ MeasurableSet.univ))
  have hPlus' := hL.add ((tendsto_const_nhds (x := (1 : ℝ))).sub (hLim univ MeasurableSet.univ))
  rw [hν₁,sub_self,add_zero] at hPlus
  rw [hμ₁,sub_self,add_zero] at hPlus'
  rw [← hμ,← hν]
  exact le_antisymm (le_of_tendsto_of_tendsto hL hPlus (hevent.mono fun _ h => h.1))
    (le_of_tendsto_of_tendsto hR hPlus' (hevent.mono fun _ h => h.2))


/-- Almost-sure nonarrival at both sides for the two actual start paths
implies the interior Siegmund identity at every time. -/
theorem lifetime_siegmund_of_nonarrival
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x y : I) (hF : ∀ᵐ ω ∂P, (F.interior x).lifetime ω = ⊤)
    (hG : ∀ᵐ ω ∂P, (G.interior y).lifetime ω = ⊤) (t : ℝ≥0) :
    (F.kernel R (x,t)).real (Iic y.val) = (G.kernel R.dual (y,t)).real (Ici x.val) := by
  have hMass {b₀ : ℝ → ℝ} {z : ℝ} {D : ScalarInteriorExhaustion I z}
      (S : ScalarInteriorFamily P B hB ℱ hBa hind a b₀ D)
      (hS : ∀ᵐ ω ∂P, S.lifetime ω = ⊤) : S.killedLaw t univ = 1 := by
    rw [S.killedLaw_mass]
    refine (measure_congr ?_).trans (measure_univ (μ := P))
    filter_upwards [hS] with ω hω
    rw [hω]
    exact propext ⟨fun _ => mem_univ _, fun _ => WithTop.coe_lt_top _⟩
  exact lifetime_siegmund_of_mass_one F G R hc hnull x y t
    (hMass (F.interior x) hF) (hMass (G.interior y) hG)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
