module

public import LaguerreEvolution.Internal.FiniteEnergyItoIntervalLocality
public import LaguerreEvolution.Internal.JacobiCoordinateEquationAfterEntrance
public import LaguerreEvolution.Internal.GeneralLaguerreTestLimit
public import LaguerreEvolution.Internal.LaguerreTraceExit
import Mathlib.Tactic

/-! Coordinate extraction from countable trace-and-gap localized tests, on one
actual nonnegative Laguerre limit with its own unbounded-noise terminal classes. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_test_noise_interval_locality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (Y J : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (I : Fin n → ℝ≥0 → Ω → ℝ)
    (hIc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => I j t ω))
    (hII : ∀ j S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => vectorPartial f j (Y t ω)*laguerreItoDiffusion (Y t ω j)) S ∧
      I j S=ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) H)
    (i : Fin n) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ T, r ≤ T →
      (∀ s ∈ Icc r T, ∀ j, vectorPartial f j (Y s ω)=if i=j then 1 else 0) →
      ∀ t ∈ Icc r T,
        finiteItoDriverSum I Finset.univ t ω-finiteItoDriverSum I Finset.univ r ω =
          J t ω i-J r ω i := by
  classical
  let K := fun j t ω => vectorPartial f j (Y t ω)*laguerreItoDiffusion (Y t ω j)
  let L := fun j t ω => if i=j then laguerreItoDiffusion (Y t ω j) else 0
  let N := fun j t ω => if i=j then J t ω j else 0
  have hKa (j) : StronglyAdapted ℱ (K j) := fun t =>
    ((vectorPartial_continuous f hf j).comp_stronglyMeasurable (hYa t)).mul
      (laguerreItoDiffusion_continuous.comp_stronglyMeasurable
        ((continuous_apply j).comp_stronglyMeasurable (hYa t)))
  have hKc (j) : ∀ᵐ ω ∂P, Continuous (fun t => K j t ω) :=
    hYc.mono fun _ hc => ((vectorPartial_continuous f hf j).comp hc).mul
      (laguerreItoDiffusion_continuous.comp ((continuous_apply j).comp hc))
  have hLa (j) : StronglyAdapted ℱ (L j) := by
    intro t
    dsimp only [L]
    split_ifs
    · exact laguerreItoDiffusion_continuous.comp_stronglyMeasurable
        ((continuous_apply j).comp_stronglyMeasurable (hYa t))
    · exact stronglyMeasurable_const
  have hLc (j) : ∀ᵐ ω ∂P, Continuous (fun t => L j t ω) := by
    by_cases hij : i=j
    · exact hYc.mono fun _ hc => by
        simpa only [L,ite_eq_left hij,Function.comp_def] using
          laguerreItoDiffusion_continuous.comp ((continuous_apply j).comp hc)
    · exact Eventually.of_forall fun _ => by simpa only [L,ite_eq_right hij] using continuous_const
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
  have hloc (j) := own_terminal_ito_versions_interval_locality (hB j) ℱ (hBa j) (hind j)
    (K j) (L j) (hKa j) (hLa j) (hKc j) (hLc j)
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


lemma laguerre_continuous_path_exists_countable_trace (n : ℕ)
    (Y : ℝ≥0 → Fin n → ℝ) (hc : Continuous Y) (r T : ℝ≥0) :
    ∃ m : ℕ, ∀ t ∈ Icc r T, laguerreTrace n (Y t) ≤ (m : ℝ) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc r T)).exists_bound_of_continuousOn
    ((laguerreTrace_continuous n).comp hc).continuousOn
  refine ⟨⌈C⌉₊,fun t ht => ?_⟩
  have hCt : |laguerreTrace n (Y t)| ≤ C := by simpa only [Real.norm_eq_abs, Function.comp_apply] using hC t ht
  exact (le_abs_self _).trans (hCt.trans (Nat.le_ceil C))

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_coordinate_increments_of_localized_tests
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (Y J : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYn : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i)
    (hsep : ∀ᵐ ω ∂P, ∀ t, 0 < t → Function.Injective (Y t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f g : ℕ → ℕ → Fin n → (Fin n → ℝ) → ℝ)
    (hf : ∀ m k i, ContDiff ℝ 2 (f m k i)) (hg : ∀ m k i, Continuous (g m k i))
    (hjets : ∀ (m k : ℕ) i z, (∀ j, 0 ≤ z j) → laguerreTrace n z ≤ (m : ℝ) →
      (∀ a b, a ≠ b → 1/((k : ℝ)+1) ≤ |z a-z b|) →
      f m k i z=z i ∧ (∀ j, vectorPartial (f m k i) j z=if i=j then 1 else 0) ∧
        g m k i z=laguerreItoDrift n d θ z i)
    (htest : ∀ m k i, ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ j, (∀ᵐ ω ∂P, Continuous (fun t => I j t ω)) ∧
        ∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => vectorPartial (f m k i) j (Y t ω)*laguerreItoDiffusion (Y t ω j)) S ∧
          I j S=ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) H) ∧
      ∀ᵐ ω ∂P, ∀ S, f m k i (Y S ω)-f m k i (Y 0 ω)=
        finiteItoDriverSum I Finset.univ S ω+
          ∫ u in Ioc (0 : ℝ) (S : ℝ), g m k i (Y u.toNNReal ω))
    (r : ℝ≥0) (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ t, r ≤ t → ∀ i,
      Y t ω i-Y r ω i=J t ω i-J r ω i+
        ∫ u in Ioc (r : ℝ) (t : ℝ), laguerreItoDrift n d θ (Y u.toNNReal ω) i := by
  classical
  choose I hI hIF using htest
  have hloc (m k : ℕ) (i : Fin n) := laguerre_test_noise_interval_locality
    n B hB ℱ hBa hind Y J hYa hYc hJc hJI (f m k i) (hf m k i) (I m k i)
    (fun j => (hI m k i j).1) (fun j => (hI m k i j).2) i r
  have hlocall := ae_all_iff.mpr fun m => ae_all_iff.mpr fun k => ae_all_iff.mpr (hloc m k)
  have hFall := ae_all_iff.mpr fun m => ae_all_iff.mpr fun k => ae_all_iff.mpr (hIF m k)
  filter_upwards [hYc,hYn,hsep,hlocall,hFall] with ω hc hn hsepω hl hF
  intro t hrt i
  obtain ⟨k,hgap⟩ := jacobi_positive_path_exists_countable_gap n (fun s => Y s ω) hc hsepω r t hr hrt
  obtain ⟨m,htrace⟩ := laguerre_continuous_path_exists_countable_trace n (fun s => Y s ω) hc r t
  have hjet (s : ℝ≥0) (hs : s ∈ Icc r t) := hjets m k i (Y s ω) (hn s) (htrace s hs) (hgap s hs)
  have hnoise := hl m k i t hrt (fun s hs j => (hjet s hs).2.1 j) t ⟨hrt,le_rfl⟩
  have ht := hF m k i t
  have hr' := hF m k i r
  rw [(hjet t ⟨hrt,le_rfl⟩).1] at ht
  rw [(hjet r ⟨le_rfl,hrt⟩).1] at hr'
  let G := fun u : ℝ => g m k i (Y u.toNNReal ω)
  have hgc : Continuous G := (hg m k i).comp (hc.comp continuous_real_toNNReal)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (μ := volume) 0 (r : ℝ))
    (hgc.intervalIntegrable (μ := volume) (r : ℝ) (t : ℝ))
  rw [intervalIntegral.integral_of_le r.coe_nonneg,
    intervalIntegral.integral_of_le (show (r : ℝ) ≤ (t : ℝ) from hrt),
    intervalIntegral.integral_of_le t.coe_nonneg] at hadd
  have heq : (∫ u in Ioc (r : ℝ) (t : ℝ), G u)=
      ∫ u in Ioc (r : ℝ) (t : ℝ), laguerreItoDrift n d θ (Y u.toNNReal ω) i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hu' : u.toNNReal ∈ Icc r t := by
      constructor
      · apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal u (r.coe_nonneg.trans hu.1.le)]
        exact hu.1.le
      · exact Real.toNNReal_le_iff_le_coe.mpr hu.2
    exact (hjet _ hu').2.2
  rw [heq] at hadd
  change (∫ u in Ioc (0 : ℝ) (r : ℝ), G u)+_=∫ u in Ioc (0 : ℝ) (t : ℝ), G u at hadd
  change _=finiteItoDriverSum (I m k i) Finset.univ t ω+∫ u in Ioc (0 : ℝ) (t : ℝ), G u at ht
  change _=finiteItoDriverSum (I m k i) Finset.univ r ω+∫ u in Ioc (0 : ℝ) (r : ℝ), G u at hr'
  linarith only [ht,hr',hnoise,hadd]

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_coordinate_equation_of_localized_tests
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (Y J : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYn : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i)
    (hsep : ∀ᵐ ω ∂P, ∀ t, 0 < t → Function.Injective (Y t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hJI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) S ∧
      (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f g : ℕ → ℕ → Fin n → (Fin n → ℝ) → ℝ)
    (hf : ∀ m k i, ContDiff ℝ 2 (f m k i)) (hg : ∀ m k i, Continuous (g m k i))
    (hjets : ∀ (m k : ℕ) i z, (∀ j, 0 ≤ z j) → laguerreTrace n z ≤ (m : ℝ) →
      (∀ a b, a ≠ b → 1/((k : ℝ)+1) ≤ |z a-z b|) →
      f m k i z=z i ∧ (∀ j, vectorPartial (f m k i) j z=if i=j then 1 else 0) ∧
        g m k i z=laguerreItoDrift n d θ z i)
    (htest : ∀ m k i, ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ j, (∀ᵐ ω ∂P, Continuous (fun t => I j t ω)) ∧
        ∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => vectorPartial (f m k i) j (Y t ω)*laguerreItoDiffusion (Y t ω j)) S ∧
          I j S=ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) H) ∧
      ∀ᵐ ω ∂P, ∀ S, f m k i (Y S ω)-f m k i (Y 0 ω)=
        finiteItoDriverSum I Finset.univ S ω+
          ∫ u in Ioc (0 : ℝ) (S : ℝ), g m k i (Y u.toNNReal ω))
    (hL1 : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, ∀ i : Fin n, IntegrableOn
      (fun u : ℝ => laguerreItoDrift n d θ (Y u.toNNReal ω) i) (Ioc (0 : ℝ) (S : ℝ))) :
    ∀ᵐ ω ∂P, ∀ t i, Y t ω i=Y 0 ω i+J t ω i+
      ∫ u in Ioc (0 : ℝ) (t : ℝ), laguerreItoDrift n d θ (Y u.toNNReal ω) i := by
  have hinc (m : ℕ) := laguerre_coordinate_increments_of_localized_tests
    n d θ B hB ℱ hBa hind Y J hYa hYc hYn hsep hJc hJI f g hf hg hjets htest
    (1/((m : ℝ≥0)+1)) (by positivity)
  have hzero (i : Fin n) : (fun ω => J 0 ω i)=ᵐ[P] (fun _ => 0) := by
    obtain ⟨H,hH,hJ⟩ := hJI i 0
    have hh := hJ.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
      (fun t ω => laguerreItoDiffusion (Y t ω i)) H hH)
    filter_upwards [hh] with ω hω
    simpa only [Pi.zero_apply] using hω
  filter_upwards [hYc,hJc,hL1,ae_all_iff.mpr hinc,ae_all_iff.mpr hzero]
    with ω hy hj hL hi hz
  intro t i
  apply continuous_equation_from_reciprocal_increments (fun s => Y s ω i) (fun s => J s ω i)
    ((continuous_apply i).comp hy) ((continuous_apply i).comp hj) (hz i)
    (fun u : ℝ => laguerreItoDrift n d θ (Y u.toNNReal ω) i) (fun S => hL S i) _ t
  intro m u hmu
  simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast] using hi m u hmu i

end LaguerreGeneral.Internal
