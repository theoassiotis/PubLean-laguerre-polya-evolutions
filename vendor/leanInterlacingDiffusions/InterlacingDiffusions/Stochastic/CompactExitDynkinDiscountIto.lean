module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountData
import Mathlib.Tactic

/-! Actual time-dependent compact-exit Dynkin from the genuine C¹,² formula. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)

/-- The genuine C¹,² formula produces the actual martingale; no formula or
martingale property is supplied as a premise. Only the given auxiliary
integrands continue after the source compact exit. -/
theorem exit_c12_ito_representation (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z)
    {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12Jets F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ t z i, ‖J.partial i t z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ t z i j, ‖J.secondPartial i j t z‖ ≤ (C₂ : ℝ)) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ M 0 =ᵐ[P] (fun _ => 0) ∧
      ∀ᵐ ω ∂P, ∀ t, t ≤ scalarInteriorExit S.path l u T ω →
        F t (fun _ => S.path t ω) - F 0 (fun _ => x) = M t ω +
          (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarC12Generator J a b r.toNNReal (S.path r.toNNReal ω)) := by
  let Y := scalarVectorPath S.auxiliaryPath
  let A : ℝ≥0 → Ω → Unit → ℝ := fun t ω _ => S.drift t ω
  let K : ℝ≥0 → Ω → Unit → ℝ := fun t ω _ => S.noise t ω
  let Z : Unit → Ω → StieltjesFunction ℝ≥0 := fun _ _ => 0
  have hYa : StronglyAdapted ℱ Y := scalarVectorPath_adapted ℱ _ S.auxiliaryPath_adapted
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) :=
    S.auxiliaryPath_continuous.mono fun ω hc => continuous_pi fun _ => hc
  have hd (i : Unit) : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => A r.toNNReal ω i) volume s t :=
    S.drift_continuous.mono fun ω hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  have hXI (i : Unit) (t : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun s ω => K s ω i) t ∧
      (fun ω => Y t ω i-Y 0 ω i-(∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω i)-
        (Z i ω t-Z i ω t)) =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    simpa only [Y,scalarVectorPath,A,K,sub_self,sub_zero] using S.auxiliaryPath_terminal t
  obtain ⟨I,hIs,hF⟩ := timeDependent_ito_C12_bounded_finiteVariation_continuous
    (fun _ : Unit => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hind)
    (fun i j hij => False.elim (hij (Subsingleton.elim _ _)))
    (fun i j hij => False.elim (hij (Subsingleton.elim _ _)))
    Y A K hYa hYc hd (fun _ => S.noise_adapted) (fun _ => S.noise_continuous)
    (fun _ => C) (fun _ => hC) Z Z (fun _ => Eventually.of_forall fun _ => continuous_const)
    (fun _ => Eventually.of_forall fun _ => continuous_const) hXI F J C₁ C₂
    (Eventually.of_forall fun _ t i => h₁ t _ i)
    (Eventually.of_forall fun _ t i j => h₂ t _ i j)
  have hM0 : I () 0 =ᵐ[P] (fun _ => 0) := by
    filter_upwards [hF] with ω hh
    simpa [NNReal.coe_zero] using (hh 0).symm
  refine ⟨I (),(hIs ()).2.1,(hIs ()).2.2.1,hM0,?_⟩
  filter_upwards [hF,S.auxiliaryPath_prefix,S.auxiliaryPath_zero,
    S.drift_prefix,S.noise_prefix,S.auxiliaryPath_continuous,S.drift_continuous,S.noise_continuous]
    with ω hf hx h0 hbω hσ hYω hdc hnc t ht
  have hV : Continuous (fun s : ℝ≥0 => ((s : ℝ),Y s ω)) :=
    NNReal.continuous_coe.prodMk (continuous_pi fun _ => hYω)
  have hD₀ : IntegrableOn (fun r : ℝ => J.time r.toNNReal (Y r.toNNReal ω)) (Ioc 0 (t : ℝ)) volume :=
    ((J.continuous_time.comp hV).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hD₁ : IntegrableOn (fun r : ℝ => J.partial () r.toNNReal (Y r.toNNReal ω) * S.drift r.toNNReal ω)
      (Ioc 0 (t : ℝ)) volume :=
    ((((J.continuous_partial ()).comp hV).mul hdc).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hQ : IntegrableOn (fun r : ℝ => J.secondPartial () () r.toNNReal (Y r.toNNReal ω) * S.noise r.toNNReal ω^2)
      (Ioc 0 (t : ℝ)) volume :=
    ((((J.continuous_secondPartial () ()).comp hV).mul (hnc.pow 2)).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hgen : (∫ r in Ioc (0 : ℝ) (t : ℝ), scalarC12Generator J a b r.toNNReal (S.path r.toNNReal ω)) =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), J.time r.toNNReal (Y r.toNNReal ω)) +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), J.partial () r.toNNReal (Y r.toNNReal ω) * S.drift r.toNNReal ω) +
      (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ),
        J.secondPartial () () r.toNNReal (Y r.toNNReal ω) * S.noise r.toNNReal ω^2 := by
    have h01 := integral_add hD₀ hD₁
    have hsum := integral_add (hD₀.add hD₁) (hQ.const_mul (1 / 2 : ℝ))
    simp only [Pi.add_apply] at h01 hsum
    rw [← integral_const_mul,← h01,← hsum]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    have hrs : r.toNNReal ≤ scalarInteriorExit S.path l u T ω :=
      (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    have hYr : Y r.toNNReal ω = fun _ => S.path r.toNNReal ω := funext fun _ => hx _ hrs
    rw [hYr,hbω _ hrs,hσ _ hrs,Real.sq_sqrt (mul_nonneg (by norm_num) (ha _ (S.prefix_bounds hT hlx hxu ω hrs)))]
    unfold scalarC12Generator
    ring
  have hh := hf t
  have hYt : Y t ω = fun _ => S.path t ω := funext fun _ => hx t ht
  have hY0 : Y 0 ω = fun _ => x := funext fun _ => h0
  simp only [Fintype.sum_unique,c12LinearWeight,c12QuadraticWeight,c12TimeWeight,hYt,hY0,
    sub_self,add_zero] at hh
  change F t _ - F 0 _ = I () t ω + _ + _ + _ at hh
  change _ = _ + _ + _ at hgen
  dsimp only [A,K] at hh
  linarith only [hh,hgen]

/-- Time-dependent Dynkin at the actual compact exit, with all integrability
and the stopped martingale supplied by the genuine C¹,² theorem. -/
theorem exit_c12_dynkin_bounded (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (ha : ∀ z ∈ Icc l u, 0 ≤ a z)
    {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12Jets F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ t z i, ‖J.partial i t z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ t z i j, ‖J.secondPartial i j t z‖ ≤ (C₂ : ℝ)) :
    Integrable (fun ω => F (scalarInteriorExit S.path l u T ω)
      (fun _ => S.path (scalarInteriorExit S.path l u T ω) ω)) P ∧
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      scalarC12Generator J a b r.toNNReal (S.path r.toNNReal ω)) P ∧
    (∫ ω, F (scalarInteriorExit S.path l u T ω)
      (fun _ => S.path (scalarInteriorExit S.path l u T ω) ω) ∂P) - F 0 (fun _ => x) =
    ∫ ω, (∫ r in Ioc (0 : ℝ) (scalarInteriorExit S.path l u T ω : ℝ),
      scalarC12Generator J a b r.toNNReal (S.path r.toNNReal ω)) ∂P := by
  obtain ⟨M,hMm,hMc,hM0,hrep⟩ := S.exit_c12_ito_representation C hC hT hlx hxu ha J C₁ C₂ h₁ h₂
  let τ := scalarInteriorExit S.path l u T
  obtain ⟨hMi,_,hmean⟩ := continuous_martingale_bounded_stopping_mean ℱ M hMm hMc τ
    S.exit_isStoppingTime T (boundedClosedExitTime_le (scalarInteriorSensor S.path l u) T)
  have hmean0 : (∫ ω, M (τ ω) ω ∂P) = 0 := by
    rw [hmean,integral_congr_ae hM0,MeasureTheory.integral_zero]
  have hfi := S.integrable_exit_c12_test hT hlx hxu J
  change Integrable (fun ω => F (τ ω) (fun _ => S.path (τ ω) ω)) P at hfi
  have heq : (fun ω => ∫ r in Ioc (0 : ℝ) (τ ω : ℝ), scalarC12Generator J a b r.toNNReal (S.path r.toNNReal ω)) =ᵐ[P]
      (fun ω => F (τ ω) (fun _ => S.path (τ ω) ω) - F 0 (fun _ => x) - M (τ ω) ω) := by
    filter_upwards [hrep] with ω hh
    linarith only [hh (τ ω) le_rfl]
  have hi := ((hfi.sub (integrable_const (F 0 (fun _ => x)))).sub hMi).congr heq.symm
  refine ⟨hfi,hi,?_⟩
  have hs1 := integral_sub (hfi.sub (integrable_const (F 0 (fun _ => x)))) hMi
  have hs2 := integral_sub hfi (integrable_const (F 0 (fun _ => x)))
  simp only [Pi.sub_apply] at hs1 hs2
  rw [integral_congr_ae heq,hs1,hs2,hmean0]
  simp [τ]

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
