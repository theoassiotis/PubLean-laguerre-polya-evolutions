module

public import LaguerreEvolution.Internal.JacobiCoordinateCutoffGenerator
public import LaguerreEvolution.Internal.GeneralJacobiTestLimit
public import LaguerreEvolution.Internal.ItoIntervalLocality
public import LaguerreEvolution.Internal.JacobiLimitDriftIntegrability
public import LaguerreEvolution.Internal.JacobiGapSensor
import Mathlib.Tactic

/-! Coordinate equations after positive-time entrance, obtained from actual
collision-flat coordinate tests and interval locality of the constructed noise. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_positive_path_exists_countable_gap (n : ℕ)
    (Y : ℝ≥0 → Fin n → ℝ) (hc : Continuous Y)
    (hsep : ∀ t, 0 < t → Function.Injective (Y t))
    (r T : ℝ≥0) (hr : 0 < r) (hrT : r ≤ T) :
    ∃ k : ℕ, ∀ t ∈ Icc r T, ∀ i j, i ≠ j → 1/((k : ℝ)+1) ≤ |Y t i-Y t j| := by
  have hg := (jacobiGapSensor_continuous n 0).comp hc
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r,le_rfl,hrT⟩ hg.continuousOn
  have hp : 0 < jacobiGapSensor n 0 (Y s) := by
    apply (jacobiGapSensor_pos_iff n 0 _).mpr
    intro i j hij
    exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hij (hsep s (hr.trans_le hs.1) h)))
  obtain ⟨k,hk⟩ := (eventually_atTop.1
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hp)))
  refine ⟨k,?_⟩
  intro t ht i j hij
  have hb : jacobiGapSensor n 0 (Y t) ≤ |Y t i-Y t j| := by
    calc
      jacobiGapSensor n 0 (Y t) ≤ (if i=j then 1 else |Y t i-Y t j|-0) :=
        Finset.inf'_le _ (Finset.mem_univ (some (i,j)))
      _ = |Y t i-Y t j| := by rw [ite_eq_right hij,sub_zero]
  exact (hk k le_rfl).le.trans ((hmin ht).trans hb)

lemma jacobi_zero_noise_terminal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P) :
    ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand (fun _ _ => 0) S ∧
      (fun _ω : Ω => (0 : ℝ))=ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  intro S
  refine ⟨0,?_,?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.prod P)] with p hp
    simpa [horizonIntegrand] using hp
  · filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    simpa only [map_zero,Pi.zero_apply] using hω.symm

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_test_noise_interval_locality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (Y J : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (I : Fin n → ℝ≥0 → Ω → ℝ)
    (hIc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => I j t ω))
    (hII : ∀ j S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => vectorPartial f j (Y t ω)*jacobiItoDiffusion (Y t ω j)) S ∧
      I j S=ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) H)
    (i : Fin n) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ T, r ≤ T →
      (∀ s ∈ Icc r T, ∀ j, vectorPartial f j (Y s ω)=if i=j then 1 else 0) →
      ∀ t ∈ Icc r T,
        finiteItoDriverSum I Finset.univ t ω-finiteItoDriverSum I Finset.univ r ω =
          J t ω i-J r ω i := by
  classical
  obtain ⟨C₁,C₂,hC₁,_⟩ := compact_vector_derivative_bounds f hf
    (Icc (0 : Fin n → ℝ) 1) isCompact_Icc
  let K := fun j t ω => vectorPartial f j (Y t ω)*jacobiItoDiffusion (Y t ω j)
  let L := fun j t ω => if i=j then jacobiItoDiffusion (Y t ω j) else 0
  let N := fun j t ω => if i=j then J t ω j else 0
  have hKa (j) : StronglyAdapted ℱ (K j) := fun t =>
    ((vectorPartial_continuous f hf j).comp_stronglyMeasurable (hYa t)).mul
      (jacobiItoDiffusion_continuous.comp_stronglyMeasurable
        ((continuous_apply j).comp_stronglyMeasurable (hYa t)))
  have hKc (j) : ∀ᵐ ω ∂P, Continuous (fun t => K j t ω) :=
    hYc.mono fun _ hc => ((vectorPartial_continuous f hf j).comp hc).mul
      (jacobiItoDiffusion_continuous.comp ((continuous_apply j).comp hc))
  have hKb (j) : ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C₁ : ℝ) := by
    filter_upwards [hY] with ω hy t
    dsimp only [K]
    rw [norm_mul]
    have hs := jacobiItoDiffusion_bound _ ⟨(hy t).1 j,(hy t).2 j⟩
    nlinarith only [hs,hC₁ _ (hy t) j,norm_nonneg (vectorPartial f j (Y t ω)),
      norm_nonneg (jacobiItoDiffusion (Y t ω j))]
  have hLa (j) : StronglyAdapted ℱ (L j) := by
    intro t
    dsimp only [L]
    split_ifs
    · exact jacobiItoDiffusion_continuous.comp_stronglyMeasurable
        ((continuous_apply j).comp_stronglyMeasurable (hYa t))
    · exact stronglyMeasurable_const
  have hLc (j) : ∀ᵐ ω ∂P, Continuous (fun t => L j t ω) := by
    by_cases hij : i=j
    · exact hYc.mono fun _ hc => by
        simpa only [L,ite_eq_left hij,Function.comp_def] using
          jacobiItoDiffusion_continuous.comp ((continuous_apply j).comp hc)
    · exact Eventually.of_forall fun _ => by simpa only [L,ite_eq_right hij] using continuous_const
  have hLb (j) : ∀ᵐ ω ∂P, ∀ t, ‖L j t ω‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    filter_upwards [hY] with ω hy t
    dsimp only [L]
    split_ifs
    · exact jacobiItoDiffusion_bound _ ⟨(hy t).1 j,(hy t).2 j⟩
    · simp
  have hNc (j) : ∀ᵐ ω ∂P, Continuous (fun t => N j t ω) := by
    by_cases hij : i=j
    · exact hJc.mono fun _ hc => by simpa only [N,ite_eq_left hij,Function.comp_def] using (continuous_apply j).comp hc
    · exact Eventually.of_forall fun _ => by simpa only [N,ite_eq_right hij] using continuous_const
  have hNI (j S) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand (L j) S ∧
      N j S=ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) H := by
    by_cases hij : i=j
    · simpa only [L,N,ite_eq_left hij] using hJI j S
    · simpa only [L,N,ite_eq_right hij] using jacobi_zero_noise_terminal (hB j) ℱ (hBa j) (hind j) S
  have hloc (j) := bounded_ito_versions_interval_locality (hB j) ℱ (hBa j) (hind j)
    (K j) (L j) (hKa j) (hLa j) (hKc j) (hLc j) C₁ 1 (hKb j) (hLb j)
    (I j) (N j) (hIc j) (hNc j) (hII j) (hNI j) r
  filter_upwards [ae_all_iff.mpr hloc] with ω hl
  intro T hrT hgrad t ht
  have he (j) : I j t ω-I j r ω=N j t ω-N j r ω := by
    apply hl j T hrT _ t ht.1 ht.2
    intro s hrs hsT
    dsimp only [K,L]
    rw [hgrad s ⟨hrs,hsT⟩ j]
    split_ifs <;> simp
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
  simpa [finiteItoDriverSum,Finset.sum_apply,Finset.sum_sub_distrib,N] using hs

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_coordinate_equation_of_cutoff_tests
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (a b θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (Y J : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hsep : ∀ᵐ ω ∂P, ∀ t, 0 < t → Function.Injective (Y t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (htest : ∀ (k : ℕ) (i : Fin n), ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ j, (∀ᵐ ω ∂P, Continuous (fun t => I j t ω)) ∧
        ∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => vectorPartial
              (jacobiCoordinateCutoffTest n (1/((k : ℝ)+1)) i) j (Y t ω)*jacobiItoDiffusion (Y t ω j)) S ∧
          I j S=ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) H) ∧
      ∀ᵐ ω ∂P, ∀ S,
        jacobiCoordinateCutoffTest n (1/((k : ℝ)+1)) i (Y S ω)-
          jacobiCoordinateCutoffTest n (1/((k : ℝ)+1)) i (Y 0 ω)=
        finiteItoDriverSum I Finset.univ S ω+
          ∫ u in Ioc (0 : ℝ) (S : ℝ),
            jacobiCoordinateCutoffGenerator n a b θ (1/((k : ℝ)+1)) i (Y u.toNNReal ω))
    (r : ℝ≥0) (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ t, r ≤ t → ∀ i,
      Y t ω i-Y r ω i=J t ω i-J r ω i+
        ∫ u in Ioc (r : ℝ) (t : ℝ), jacobiItoDrift n a b θ (Y u.toNNReal ω) i := by
  classical
  choose I hI hIF using htest
  have hloc (k : ℕ) (i : Fin n) := jacobi_test_noise_interval_locality
    n B hB ℱ hBa hind Y J hYa hYc hY hJc hJI
    (jacobiCoordinateCutoffTest n (1/((k : ℝ)+1)) i)
    (jacobiCoordinateCutoffTest_contDiff n _ i) (I k i)
    (fun j => (hI k i j).1) (fun j => (hI k i j).2) i r
  have hlocall := ae_all_iff.mpr (fun k => ae_all_iff.mpr (hloc k))
  have hFall := ae_all_iff.mpr (fun k => ae_all_iff.mpr (hIF k))
  filter_upwards [hYc,hY,hsep,hlocall,hFall] with ω hc hy hsepω hl hF
  intro t hrt i
  obtain ⟨k,hgap⟩ := jacobi_positive_path_exists_countable_gap n (fun s => Y s ω) hc hsepω r t hr hrt
  let δ : ℝ := 1/((k : ℝ)+1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hjet (s : ℝ≥0) (hs : s ∈ Icc r t) :=
    jacobiCoordinateCutoffTest_coordinate_jets n δ hδ i (Y s ω) (hgap s hs)
  have hnoise := hl k i t hrt (fun s hs j => (hjet s hs).2.1 j) t ⟨hrt,le_rfl⟩
  have ht := hF k i t
  have hr' := hF k i r
  change jacobiCoordinateCutoffTest n δ i (Y t ω)-_= _ at ht
  change jacobiCoordinateCutoffTest n δ i (Y r ω)-_= _ at hr'
  rw [(hjet t ⟨hrt,le_rfl⟩).1] at ht
  rw [(hjet r ⟨le_rfl,hrt⟩).1] at hr'
  let g := fun u : ℝ => jacobiCoordinateCutoffGenerator n a b θ δ i (Y u.toNNReal ω)
  have hgc : Continuous g := (jacobiCoordinateCutoffGenerator_continuous n a b θ δ hδ i).comp
    (hc.comp continuous_real_toNNReal)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (μ := volume) 0 (r : ℝ))
    (hgc.intervalIntegrable (μ := volume) (r : ℝ) (t : ℝ))
  rw [intervalIntegral.integral_of_le r.coe_nonneg,
    intervalIntegral.integral_of_le (show (r : ℝ) ≤ (t : ℝ) from hrt),
    intervalIntegral.integral_of_le t.coe_nonneg] at hadd
  have heq : (∫ u in Ioc (r : ℝ) (t : ℝ), g u)=
      ∫ u in Ioc (r : ℝ) (t : ℝ), jacobiItoDrift n a b θ (Y u.toNNReal ω) i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hu' : u.toNNReal ∈ Icc r t := by
      constructor
      · apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal u (r.coe_nonneg.trans hu.1.le)]
        exact hu.1.le
      · exact Real.toNNReal_le_iff_le_coe.mpr hu.2
    exact jacobiCoordinateCutoffGenerator_eq_drift_of_separated n a b θ δ hδ i
      (Y u.toNNReal ω) (hy _) (hgap _ hu')
  rw [heq] at hadd
  change (∫ u in Ioc (0 : ℝ) (r : ℝ), g u)+_=∫ u in Ioc (0 : ℝ) (t : ℝ), g u at hadd
  change _=finiteItoDriverSum (I k i) Finset.univ t ω+∫ u in Ioc (0 : ℝ) (t : ℝ), g u at ht
  change _=finiteItoDriverSum (I k i) Finset.univ r ω+∫ u in Ioc (0 : ℝ) (r : ℝ), g u at hr'
  linarith only [ht,hr',hnoise,hadd]

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_coordinate_increments_of_source_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P,Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hsep : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω))
    (ha : ∀ k i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X k r.toNNReal ω) i) volume s t)
    (hXI : ∀ k i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hYsep : ∀ᵐ ω ∂P, ∀ t, 0 < t → Function.Injective (Y t ω))
    (J : ℝ≥0 → Ω → Fin n → ℝ)
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (r : ℝ≥0) (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ t, r ≤ t → ∀ i,
      Y t ω i-Y r ω i=J t ω i-J r ω i+
        ∫ u in Ioc (r : ℝ) (t : ℝ), jacobiItoDrift n a b θ (Y u.toNNReal ω) i := by
  apply jacobi_coordinate_equation_of_cutoff_tests n a b θ B hB ℱ hBa hind
    Y J hYa hYc hY hYsep hJc hJI _ r hr
  intro k i
  let δ : ℝ := 1/((k : ℝ)+1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨I,hI,_hIm,_hIc,_hI2,hIF⟩ := jacobi_continuous_test_ito_of_source_limit
    n a b θ B hB ℱ hBa hind hcross hjoint X hXa hXc hX hsep ha hXI Y hYa hYc hY hlim
    (jacobiCoordinateCutoffTest n δ i) (jacobiCoordinateCutoffTest_contDiff n δ i)
    (jacobiCoordinateCutoffGenerator n a b θ δ i)
    (jacobiCoordinateCutoffGenerator_continuous n a b θ δ hδ i)
    (fun z _hz hzcube => (jacobiCoordinateCutoffGenerator_eq_source_rate n a b θ δ hδ i z hzcube).symm)
  exact ⟨I,fun j => ⟨(hI j).2.2.1,(hI j).2.2.2.2⟩,hIF⟩

set_option backward.isDefEq.respectTransparency false in
lemma integral_Ioc_reciprocal_left_tendsto (f : ℝ → ℝ) (t : ℝ≥0)
    (hf : IntegrableOn f (Ioc (0 : ℝ) (t : ℝ))) :
    Tendsto (fun m : ℕ => ∫ u in Ioc (1/((m : ℝ)+1)) (t : ℝ), f u) atTop
      (𝓝 (∫ u in Ioc (0 : ℝ) (t : ℝ), f u)) := by
  have hunion : (⋃ m : ℕ, Ioc (1/((m : ℝ)+1)) (t : ℝ))=Ioc (0 : ℝ) (t : ℝ) := by
    ext u
    constructor
    · intro hu
      obtain ⟨m,hm⟩ := mem_iUnion.mp hu
      exact ⟨(by positivity : 0 < 1/((m : ℝ)+1)).trans hm.1,hm.2⟩
    · intro hu
      obtain ⟨m,hm⟩ := eventually_atTop.mp
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hu.1))
      exact mem_iUnion.mpr ⟨m,hm m le_rfl,hu.2⟩
  have hmono : Monotone (fun m : ℕ => Ioc (1/((m : ℝ)+1)) (t : ℝ)) := by
    intro m k hmk
    apply Ioc_subset_Ioc_left
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hmk 1
  have hlim := tendsto_setIntegral_of_monotone (μ := volume)
    (fun _m : ℕ => measurableSet_Ioc) hmono (by rwa [hunion])
  simpa only [hunion] using hlim

set_option backward.isDefEq.respectTransparency false in
lemma continuous_equation_from_reciprocal_increments
    (Z M : ℝ≥0 → ℝ) (hZ : Continuous Z) (hM : Continuous M) (hM0 : M 0=0)
    (A : ℝ → ℝ) (hA : ∀ S : ℝ≥0, IntegrableOn A (Ioc (0 : ℝ) (S : ℝ)))
    (hinc : ∀ m : ℕ, ∀ t : ℝ≥0, (1/((m : ℝ≥0)+1)) ≤ t →
      Z t-Z (1/((m : ℝ≥0)+1))=M t-M (1/((m : ℝ≥0)+1))+
        ∫ u in Ioc (1/((m : ℝ)+1)) (t : ℝ), A u) :
    ∀ t, Z t=Z 0+M t+∫ u in Ioc (0 : ℝ) (t : ℝ), A u := by
  have hr : Tendsto (fun m : ℕ => (1/((m : ℝ≥0)+1))) atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  intro t
  by_cases ht : t=0
  · simp [ht,hM0]
  have htp : 0 < t := lt_of_le_of_ne (show 0 ≤ t from bot_le) (Ne.symm ht)
  have he : ∀ᶠ m : ℕ in atTop,
      Z t-Z (1/((m : ℝ≥0)+1))=M t-M (1/((m : ℝ≥0)+1))+
        ∫ u in Ioc (1/((m : ℝ)+1)) (t : ℝ), A u :=
    (hr.eventually (gt_mem_nhds htp)).mono (fun m hm => hinc m t hm.le)
  have hl : Tendsto (fun m : ℕ => Z t-Z (1/((m : ℝ≥0)+1))) atTop (𝓝 (Z t-Z 0)) :=
    tendsto_const_nhds.sub ((hZ.tendsto 0).comp hr)
  have hh : Tendsto (fun m : ℕ => M t-M (1/((m : ℝ≥0)+1))+
      ∫ u in Ioc (1/((m : ℝ)+1)) (t : ℝ), A u) atTop
      (𝓝 (M t-M 0+∫ u in Ioc (0 : ℝ) (t : ℝ), A u)) :=
    (tendsto_const_nhds.sub ((hM.tendsto 0).comp hr)).add
      (integral_Ioc_reciprocal_left_tendsto A t (hA t))
  have h := tendsto_nhds_unique hl (hh.congr' (Filter.EventuallyEq.symm he))
  rw [hM0,sub_zero] at h
  linarith only [h]

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_coordinate_equation_of_source_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P,Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hsep : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω))
    (ha : ∀ k i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X k r.toNNReal ω) i) volume s t)
    (hXI : ∀ k i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hYsep : ∀ᵐ ω ∂P, ∀ t, 0 < t → Function.Injective (Y t ω))
    (J : ℝ≥0 → Ω → Fin n → ℝ)
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hL1 : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, ∀ i : Fin n, IntegrableOn
      (fun u : ℝ => jacobiItoDrift n a b θ (Y u.toNNReal ω) i) (Ioc (0 : ℝ) (S : ℝ))) :
    ∀ᵐ ω ∂P, ∀ t i,
      Y t ω i=Y 0 ω i+J t ω i+
        ∫ u in Ioc (0 : ℝ) (t : ℝ), jacobiItoDrift n a b θ (Y u.toNNReal ω) i := by
  have hinc (m : ℕ) := jacobi_coordinate_increments_of_source_limit n a b θ B hB ℱ hBa hind
    hcross hjoint X hXa hXc hX hsep ha hXI Y hYa hYc hY hlim hYsep J hJc hJI
    (1/((m : ℝ≥0)+1)) (by positivity)
  have hzero (i : Fin n) : (fun ω => J 0 ω i)=ᵐ[P] (fun _ => 0) := by
    obtain ⟨H,hH,hJ⟩ := hJI i 0
    have hh := hJ.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
      (fun t ω => jacobiItoDiffusion (Y t ω i)) H hH)
    filter_upwards [hh] with ω hω
    simpa only [Pi.zero_apply] using hω
  filter_upwards [hYc,hJc,hL1,ae_all_iff.mpr hinc,ae_all_iff.mpr hzero]
    with ω hy hj hL hi hz
  intro t i
  apply continuous_equation_from_reciprocal_increments (fun s => Y s ω i) (fun s => J s ω i)
    ((continuous_apply i).comp hy) ((continuous_apply i).comp hj) (hz i)
    (fun u : ℝ => jacobiItoDrift n a b θ (Y u.toNNReal ω) i) (fun S => hL S i) _ t
  intro m s hms
  simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast] using hi m s hms i

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_limit_coordinate_equation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P,Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hsep : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω))
    (ha : ∀ k i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X k r.toNNReal ω) i) volume s t)
    (hXI : ∀ k i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hYsep : ∀ᵐ ω ∂P, ∀ t, 0 < t → Function.Injective (Y t ω))
    (J : ℝ≥0 → Ω → Fin n → ℝ)
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hθ : 0 ≤ θ) (W : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hXstrict : ∀ k, ∀ᵐ ω ∂P, ∀ t, StrictMono (X k t ω))
    (hWmart : ∀ k i, Martingale (fun t ω => W k t ω i) ℱ P)
    (hWH : ∀ k i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
      (fun ω => W k S ω i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ k, ∀ᵐ ω ∂P, ∀ t i, X k t ω i=X k 0 ω i+W k t ω i+
      ∫ u in Ioc (0 : ℝ) (t : ℝ),jacobiItoDrift n a b θ (X k u.toNNReal ω) i) :
    ∀ᵐ ω ∂P, ∀ t i,
      Y t ω i=Y 0 ω i+J t ω i+
        ∫ u in Ioc (0 : ℝ) (t : ℝ), jacobiItoDrift n a b θ (Y u.toNNReal ω) i := by
  have hL1 := (jacobi_source_limit_drift_integrable n B hB ℱ hBa hind a b θ hθ
    X W Y hXa hXc hX hXstrict hWmart hWH hEq hYc hYsep hlim).2
  exact jacobi_coordinate_equation_of_source_limit n a b θ B hB ℱ hBa hind hcross hjoint
    X hXa hXc hX hsep ha hXI Y hYa hYc hY hlim hYsep J hJc hJI hL1

end LaguerreGeneral.Internal
