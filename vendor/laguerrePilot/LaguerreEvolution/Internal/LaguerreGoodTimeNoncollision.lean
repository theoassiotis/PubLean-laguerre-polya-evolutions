module

public import LaguerreEvolution.Internal.LaguerreWeakLogBarrier
public import LaguerreEvolution.Internal.GoodTimeJacobiNoncollision
import Mathlib.Tactic

/-! Good-time upgrade on the unbounded orthant. Continuity supplies a finite
trace cap separately on every sample path and compact time interval. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_noncollision_after_fixed_time_of_compact_tests
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P,∀ t i,0 ≤ Y t ω i)
    (hTest : ∀ ℓ R : ℝ,0 < ℓ →
      ∃ J : ℝ≥0 → Ω → ℝ,Martingale J ℱ P ∧
        (∀ᵐ ω ∂P,Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P,∀ S,laguerreCompactLogTest n ℓ R (Y S ω)-laguerreCompactLogTest n ℓ R (Y 0 ω)=J S ω+
          ∫ u in Ioc (0 : ℝ) (S : ℝ),symmetricLaguerreGeneratorExtension n d θ
            (laguerreCompactLogTest n ℓ R) (Y u.toNNReal ω))
    (r : ℝ≥0) (hθ : (1/2 : ℝ) ≤ θ)
    (hYr : ∀ᵐ ω ∂P,Function.Injective (Y r ω)) :
    ∀ᵐ ω ∂P,∀ t : ℝ≥0,Function.Injective (Y (r+t) ω) := by
  let κ := fun k : ℕ => (1 : ℝ)/((k : ℝ)+1)
  let A := fun k l : ℕ => {ω | κ k ≤ jacobiGapSensor n 0 (Y r ω)} ∩
    {ω | laguerreTrace n (Y r ω) ≤ (l : ℝ)+1}
  have hA (k l) : MeasurableSet[ℱ r] (A k l) :=
    (measurableSet_le measurable_const
      ((jacobiGapSensor_continuous n 0).comp_stronglyMeasurable (hYa r)).measurable).inter
    (measurableSet_le ((laguerreTrace_continuous n).comp_stronglyMeasurable (hYa r)).measurable measurable_const)
  have hgap (k l) : ∀ᵐ ω ∂P,ω ∈ A k l → ∀ i j,i ≠ j → κ k ≤ |Y r ω i-Y r ω j| := by
    apply Eventually.of_forall
    intro ω hω i j hij
    exact hω.1.trans (jacobiGapSensor_zero_le_gap n (Y r ω) i j hij)
  have htrace (k l) : ∀ᵐ ω ∂P,ω ∈ A k l → laguerreTrace n (Y r ω) ≤ (l : ℝ)+1 :=
    Eventually.of_forall fun _ h => h.2
  have hnull (k l m : ℕ) : P (A k l ∩
      (closedPrefixEvent (fun t ω => jacobiGapSensor n 0 (Y (r+t) ω)) (m : ℝ≥0) \
        closedPrefixEvent (fun t ω => ((l : ℝ)+1)-laguerreTrace n (Y (r+t) ω)) (m : ℝ≥0)))=0 :=
    laguerre_symmetric_shifted_event_collision_null n d θ ℱ Y hYa hYc hY hTest
      r m (A k l) (hA k l) (κ k) ((l : ℝ)+1) (by dsimp only [κ];positivity)
      (by positivity) hθ (hgap k l) (htrace k l)
  have hall : ∀ᵐ ω ∂P,∀ k l m : ℕ,ω ∉ A k l ∩
      (closedPrefixEvent (fun t ω => jacobiGapSensor n 0 (Y (r+t) ω)) (m : ℝ≥0) \
        closedPrefixEvent (fun t ω => ((l : ℝ)+1)-laguerreTrace n (Y (r+t) ω)) (m : ℝ≥0)) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ae_all_iff.mpr fun m =>
      measure_eq_zero_iff_ae_notMem.mp (hnull k l m)
  filter_upwards [hYc,hYr,hall] with ω hy hyr hn
  have hspos : 0 < jacobiGapSensor n 0 (Y r ω) :=
    (jacobiGapSensor_pos_iff n 0 _).mpr fun i j hij => abs_pos.mpr (sub_ne_zero.mpr (hyr.ne hij))
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hspos
  intro t i j he
  by_contra hij
  obtain ⟨m,hm⟩ := exists_nat_ge (t : ℝ)
  have htm : t ≤ (m : ℝ≥0) := by exact_mod_cast hm
  have hcont : Continuous (fun s : ℝ≥0 => laguerreTrace n (Y (r+s) ω)) :=
    (laguerreTrace_continuous n).comp (hy.comp (continuous_const.add continuous_id))
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (m : ℝ≥0))).exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨l,hl⟩ := exists_nat_gt C
  have hbound (s : ℝ≥0) (hs : s ≤ (m : ℝ≥0)) : laguerreTrace n (Y (r+s) ω) < (l : ℝ)+1 := by
    have hh := (le_abs_self (laguerreTrace n (Y (r+s) ω))).trans
      (show |laguerreTrace n (Y (r+s) ω)| ≤ C from hC s ⟨bot_le,hs⟩)
    linarith only [hh,hl]
  apply hn k l m
  refine ⟨⟨hk.le,?_⟩,?_,?_⟩
  · change laguerreTrace n (Y r ω) ≤ (l : ℝ)+1
    simpa only [add_zero] using (hbound 0 bot_le).le
  · apply (closedPrefixEvent_iff _ (m : ℝ≥0) ω
      ((jacobiGapSensor_continuous n 0).comp (hy.comp (continuous_const.add continuous_id)))).mpr
    refine ⟨t,htm,(jacobiGapSensor_nonpos_iff n 0 _).mpr ⟨i,j,hij,?_⟩⟩
    simp only [he,sub_self,abs_zero,le_refl]
  · intro hh
    obtain ⟨s,hs,hbad⟩ := (closedPrefixEvent_iff _ (m : ℝ≥0) ω (continuous_const.sub hcont)).mp hh
    exact (not_le_of_gt (sub_pos.mpr (hbound s hs))) hbad

lemma laguerre_positive_time_noncollision_of_good_times
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P,∀ t i,0 ≤ Y t ω i)
    (hTest : ∀ ℓ R : ℝ,0 < ℓ →
      ∃ J : ℝ≥0 → Ω → ℝ,Martingale J ℱ P ∧
        (∀ᵐ ω ∂P,Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P,∀ S,laguerreCompactLogTest n ℓ R (Y S ω)-laguerreCompactLogTest n ℓ R (Y 0 ω)=J S ω+
          ∫ u in Ioc (0 : ℝ) (S : ℝ),symmetricLaguerreGeneratorExtension n d θ
            (laguerreCompactLogTest n ℓ R) (Y u.toNNReal ω))
    (ρ : ℕ → ℝ≥0) (hρ : Tendsto ρ atTop (𝓝 0)) (hθ : (1/2 : ℝ) ≤ θ)
    (hgood : ∀ k,∀ᵐ ω ∂P,Function.Injective (Y (ρ k) ω)) :
    ∀ᵐ ω ∂P,∀ t : ℝ≥0,0 < t → Function.Injective (Y t ω) := by
  have hn (k) := laguerre_noncollision_after_fixed_time_of_compact_tests n d θ ℱ Y
    hYa hYc hY hTest (ρ k) hθ (hgood k)
  filter_upwards [ae_all_iff.mpr hn] with ω hω t ht
  obtain ⟨k,hk⟩ := (hρ.eventually (gt_mem_nhds ht)).exists
  have he : ρ k+(t-ρ k)=t := add_tsub_cancel_of_le hk.le
  simpa only [he] using hω k (t-ρ k)

lemma laguerre_positive_time_strict_order_of_collision_occupation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P,∀ t i,0 ≤ Y t ω i)
    (hTest : ∀ ℓ R : ℝ,0 < ℓ →
      ∃ J : ℝ≥0 → Ω → ℝ,Martingale J ℱ P ∧
        (∀ᵐ ω ∂P,Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P,∀ S,laguerreCompactLogTest n ℓ R (Y S ω)-laguerreCompactLogTest n ℓ R (Y 0 ω)=J S ω+
          ∫ u in Ioc (0 : ℝ) (S : ℝ),symmetricLaguerreGeneratorExtension n d θ
            (laguerreCompactLogTest n ℓ R) (Y u.toNNReal ω))
    (hθ : (1/2 : ℝ) ≤ θ)
    (hocc : ∀ᵐ ω ∂P,∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),Function.Injective (Y u.toNNReal ω))
    (hYo : ∀ᵐ ω ∂P,∀ t,Monotone (Y t ω)) :
    ∀ᵐ ω ∂P,∀ t : ℝ≥0,0 < t → StrictMono (Y t ω) := by
  obtain ⟨ρ,_hρpos,hρ,hgood⟩ := exists_good_times_of_collision_occupation_zero n ℱ Y hYa hYc hocc
  filter_upwards [laguerre_positive_time_noncollision_of_good_times n d θ ℱ Y hYa hYc hY
    hTest ρ hρ hθ hgood,hYo] with ω hn ho t ht
  exact (ho t).strictMono_of_injective (hn t ht)

lemma laguerre_positive_time_strict_order_of_source_limit_and_occupation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ : ℝ)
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
    (hX : ∀ k, ∀ᵐ ω ∂P,∀ t,∀ i,0 ≤ X k t ω i)
    (hsep : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω))
    (ha : ∀ k i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X k r.toNNReal ω) i) volume s t)
    (hXI : ∀ k i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X k t ω i)) S ∧
      (fun ω => X k S ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreItoDrift n d θ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, ∀ i,0 ≤ Y t ω i)
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hθ : (1/2 : ℝ) ≤ θ)
    (hocc : ∀ᵐ ω ∂P,∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),Function.Injective (Y u.toNNReal ω))
    (hYo : ∀ᵐ ω ∂P,∀ t,Monotone (Y t ω)) :
    ∀ᵐ ω ∂P,∀ t : ℝ≥0,0 < t → StrictMono (Y t ω) := by
  apply laguerre_positive_time_strict_order_of_collision_occupation n d θ ℱ Y hYa hYc hY
    _ hθ hocc hYo
  intro ℓ R hℓ
  exact laguerre_compact_log_test_ito_of_source_limit n d θ B hB ℱ hBa hind hcross hjoint
    X hXa hXc hX hsep ha hXI Y hYa hYc hY hlim ℓ R hℓ

end LaguerreGeneral.Internal
