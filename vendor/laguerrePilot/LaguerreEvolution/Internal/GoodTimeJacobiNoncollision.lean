module

public import LaguerreEvolution.Internal.JacobiSymmetricLogBarrier
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic

/-! Positive-time noncollision from actual symmetric-test Itô identities and
strictness at one deterministic time. No coordinate SDE for the limit is used. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal.ItoTimeShift
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_symmetric_shifted_event_collision_null
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (a b θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hTest : ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 f →
      (∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ), f (z ∘ σ) = f z) →
      ∃ J : ℝ≥0 → Ω → ℝ, Martingale J ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P, ∀ S, f (Y S ω) - f (Y 0 ω) = J S ω +
          ∫ u in Ioc (0 : ℝ) (S : ℝ), symmetricJacobiGeneratorExtension n a b θ f (Y u.toNNReal ω))
    (r T : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ r] A)
    (κ : ℝ) (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hgap : ∀ᵐ ω ∂P, ω ∈ A → ∀ i j, i ≠ j → κ ≤ |Y r ω i - Y r ω j|) :
    P (A ∩ closedPrefixEvent (fun t ω => jacobiGapSensor n 0 (Y (r+t) ω)) T) = 0 := by
  let E := fun η => closedPrefixEvent (fun t ω => jacobiGapSensor n η (Y (r+t) ω)) T
  let D := ((2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3)*(T : ℝ)-
    (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log κ) * P.real A
  let η := fun k : ℕ => Real.exp (-((k : ℝ)+1))
  have hηlim : Tendsto η atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).atTop_add tendsto_const_nhds)
  have hηκ : ∀ᶠ k in atTop, η k ≤ κ := (hηlim.eventually (gt_mem_nhds hκ)).mono fun _ h => h.le
  have hmono (q : ℝ) (hq : 0 ≤ q) : P.real (A ∩ E 0) ≤ P.real (A ∩ E q) := by
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [hYc] with ω hy
    intro hh
    have hc (u : ℝ) : Continuous (fun t : ℝ≥0 => jacobiGapSensor n u (Y (r+t) ω)) :=
      (jacobiGapSensor_continuous n u).comp
      (hy.comp (continuous_const.add continuous_id))
    obtain ⟨s,hs,hgap0⟩ := (closedPrefixEvent_iff _ T ω (hc 0)).mp hh.2
    have hgapq : jacobiGapSensor n q (Y (r+s) ω) ≤ 0 := by
      obtain ⟨i,j,hij,hg⟩ := (jacobiGapSensor_nonpos_iff n 0 _).mp hgap0
      exact (jacobiGapSensor_nonpos_iff n q _).mpr ⟨i,j,hij,hg.trans hq⟩
    exact ⟨hh.1,(closedPrefixEvent_iff _ T ω (hc q)).mpr ⟨s,hs,hgapq⟩⟩
  have hbounds : ∀ᶠ (k : ℕ) in atTop, P.real (A ∩ E 0) ≤ D / ((k : ℝ)+1) := by
    filter_upwards [hηκ] with k hk
    have hp : 0 < η k := Real.exp_pos _
    have hp1 : η k < 1 := Real.exp_lt_one_iff.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    have hbound := jacobi_symmetric_shifted_event_log_barrier n a b θ ℱ Y hYa hYc hY hTest
      r T A hA (η k) (η k) κ ha hb hθ hp le_rfl hp1 hk hgap
    have hlog : -Real.log (η k) = (k : ℝ)+1 := by simp [η]
    exact (hmono (η k) hp.le).trans (by simpa only [E,D,hlog] using hbound)
  have hlim : Tendsto (fun k : ℕ => D / ((k : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).atTop_add tendsto_const_nhds)
  have hzero : P.real (A ∩ E 0) = 0 := le_antisymm (ge_of_tendsto hlim hbounds) (measureReal_nonneg)
  exact (measureReal_eq_zero_iff (μ := P) (s := A ∩ E 0)).mp hzero


set_option backward.isDefEq.respectTransparency false in
lemma jacobiGapSensor_zero_le_gap (n : ℕ) (z : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) : jacobiGapSensor n 0 z ≤ |z i-z j| := by
  have h := Finset.inf'_le (fun p : Option (Fin n × Fin n) => match p with
      | none => (1 : ℝ)
      | some (k,l) => if k=l then 1 else |z k-z l|-(0 : ℝ))
    (Finset.mem_univ (some (i,j)))
  convert h using 1 <;> simp [jacobiGapSensor,hij]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_noncollision_after_fixed_time_of_symmetric_tests
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (a b θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hTest : ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 f →
      (∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ), f (z ∘ σ) = f z) →
      ∃ J : ℝ≥0 → Ω → ℝ, Martingale J ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P, ∀ S, f (Y S ω) - f (Y 0 ω) = J S ω +
          ∫ u in Ioc (0 : ℝ) (S : ℝ), symmetricJacobiGeneratorExtension n a b θ f (Y u.toNNReal ω))
    (r : ℝ≥0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hYr : ∀ᵐ ω ∂P, Function.Injective (Y r ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Function.Injective (Y (r+t) ω) := by
  let κ := fun k : ℕ => (1 : ℝ) / ((k : ℝ)+1)
  let A := fun k : ℕ => {ω | κ k ≤ jacobiGapSensor n 0 (Y r ω)}
  have hA (k) : MeasurableSet[ℱ r] (A k) :=
    measurableSet_le measurable_const
      ((jacobiGapSensor_continuous n 0).comp_stronglyMeasurable (hYa r)).measurable
  have hgap (k) : ∀ᵐ ω ∂P, ω ∈ A k → ∀ i j,i ≠ j → κ k ≤ |Y r ω i-Y r ω j| := by
    apply Eventually.of_forall
    intro ω hω i j hij
    exact hω.trans (jacobiGapSensor_zero_le_gap n (Y r ω) i j hij)
  have hnull (k m : ℕ) : P (A k ∩ closedPrefixEvent
      (fun t ω => jacobiGapSensor n 0 (Y (r+t) ω)) (m : ℝ≥0)) = 0 :=
    jacobi_symmetric_shifted_event_collision_null n a b θ ℱ Y hYa hYc hY hTest
      r m (A k) (hA k) (κ k) (by dsimp only [κ]; positivity) ha hb hθ (hgap k)
  have hall : ∀ᵐ ω ∂P, ∀ k m : ℕ, ω ∉ A k ∩ closedPrefixEvent
      (fun t ω => jacobiGapSensor n 0 (Y (r+t) ω)) (m : ℝ≥0) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun m => measure_eq_zero_iff_ae_notMem.mp (hnull k m)
  filter_upwards [hYc,hYr,hall] with ω hy hyr hn
  have hspos : 0 < jacobiGapSensor n 0 (Y r ω) :=
    (jacobiGapSensor_pos_iff n 0 _).mpr fun i j hij => abs_pos.mpr (sub_ne_zero.mpr (hyr.ne hij))
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hspos
  have hAk : ω ∈ A k := hk.le
  intro t i j he
  by_contra hij
  obtain ⟨m,hm⟩ := exists_nat_ge (t : ℝ)
  have htm : t ≤ (m : ℝ≥0) := by exact_mod_cast hm
  apply hn k m
  refine ⟨hAk,?_⟩
  apply (closedPrefixEvent_iff _ (m : ℝ≥0) ω
    ((jacobiGapSensor_continuous n 0).comp (hy.comp (continuous_const.add continuous_id)))).mpr
  refine ⟨t,htm,(jacobiGapSensor_nonpos_iff n 0 _).mpr ⟨i,j,hij,?_⟩⟩
  simp only [he,sub_self,abs_zero,le_refl]


set_option backward.isDefEq.respectTransparency false in
lemma jacobi_positive_time_noncollision_of_good_times
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (a b θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hTest : ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 f →
      (∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ), f (z ∘ σ) = f z) →
      ∃ J : ℝ≥0 → Ω → ℝ, Martingale J ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P, ∀ S, f (Y S ω) - f (Y 0 ω) = J S ω +
          ∫ u in Ioc (0 : ℝ) (S : ℝ), symmetricJacobiGeneratorExtension n a b θ f (Y u.toNNReal ω))
    (ρ : ℕ → ℝ≥0) (hρ : Tendsto ρ atTop (𝓝 0))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hgood : ∀ k, ∀ᵐ ω ∂P, Function.Injective (Y (ρ k) ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Function.Injective (Y t ω) := by
  have hn (k) := jacobi_noncollision_after_fixed_time_of_symmetric_tests n a b θ ℱ Y
    hYa hYc hY hTest (ρ k) ha hb hθ (hgood k)
  filter_upwards [ae_all_iff.mpr hn] with ω hω t ht
  obtain ⟨k,hk⟩ := (hρ.eventually (gt_mem_nhds ht)).exists
  have he : ρ k + (t-ρ k) = t := add_tsub_cancel_of_le hk.le
  simpa only [he] using hω k (t-ρ k)

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_positive_time_strict_order_of_good_times
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (a b θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hTest : ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 f →
      (∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ), f (z ∘ σ) = f z) →
      ∃ J : ℝ≥0 → Ω → ℝ, Martingale J ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P, ∀ S, f (Y S ω) - f (Y 0 ω) = J S ω +
          ∫ u in Ioc (0 : ℝ) (S : ℝ), symmetricJacobiGeneratorExtension n a b θ f (Y u.toNNReal ω))
    (ρ : ℕ → ℝ≥0) (hρ : Tendsto ρ atTop (𝓝 0))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hgood : ∀ k, ∀ᵐ ω ∂P, Function.Injective (Y (ρ k) ω))
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → StrictMono (Y t ω) := by
  filter_upwards [jacobi_positive_time_noncollision_of_good_times n a b θ ℱ Y hYa hYc hY
    hTest ρ hρ ha hb hθ hgood,hYo] with ω hn ho t ht
  exact (ho t).strictMono_of_injective (hn t ht)


set_option backward.isDefEq.respectTransparency false in
lemma exists_good_times_of_collision_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (ℱ : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hYa : StronglyAdapted ℱ Y) (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hocc : ∀ᵐ ω ∂P, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (Y u.toNNReal ω)) :
    ∃ ρ : ℕ → ℝ≥0, (∀ k, 0 < ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ k, ∀ᵐ ω ∂P, Function.Injective (Y (ρ k) ω) := by
  classical
  obtain ⟨N,hbadN,hNm,hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hYc)
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp hNzero
  let U := fun (u : ℝ) (ω : Ω) => if ω ∈ N then (1 : ℝ) else jacobiGapSensor n 0 (Y u.toNNReal ω)
  have hUc (ω) : Continuous (fun u => U u ω) := by
    by_cases hn : ω ∈ N
    · simpa only [U,ite_eq_left hn] using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
    · have hy : Continuous (fun t => Y t ω) := by
        by_contra hh
        exact hn (hbadN hh)
      simpa only [U,ite_eq_right hn,Function.comp_def] using
        (jacobiGapSensor_continuous n 0).comp (hy.comp continuous_real_toNNReal)
  have hUm (u : ℝ) : Measurable (U u) := Measurable.ite hNm measurable_const
    (((jacobiGapSensor_continuous n 0).comp_stronglyMeasurable
      ((hYa u.toNNReal).mono (ℱ.le u.toNNReal))).measurable)
  have hjoint : Measurable (Function.uncurry U) :=
    measurable_uncurry_of_continuous_of_measurable hUc hUm
  have hUocc : ∀ᵐ ω ∂P, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 < U u ω := by
    filter_upwards [hocc] with ω ho
    filter_upwards [ho] with u hinj
    by_cases hn : ω ∈ N
    · simp only [U,ite_eq_left hn,zero_lt_one]
    · simp only [U,ite_eq_right hn]
      exact (jacobiGapSensor_pos_iff n 0 _).mpr fun i j hij =>
        abs_pos.mpr (sub_ne_zero.mpr (hinj.ne hij))
  have hset : MeasurableSet {z : Ω × ℝ | 0 < U z.2 z.1} :=
    measurableSet_lt measurable_const (hjoint.comp measurable_swap)
  have hUg : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂P, 0 < U u ω :=
    (Measure.ae_ae_comm (μ := P) (ν := volume.restrict (Ioi (0 : ℝ))) hset).mp hUocc
  have hgood : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ ω ∂P,
      Function.Injective (Y u.toNNReal ω) := by
    filter_upwards [hUg] with u hu
    filter_upwards [hu,hNae] with ω hpos hn
    simp only [U,ite_eq_right hn] at hpos
    intro i j he
    by_contra hij
    have hg := (jacobiGapSensor_pos_iff n 0 _).mp hpos i j hij
    simp only [he,sub_self,abs_zero,lt_self_iff_false] at hg
  have hex (k : ℕ) : ∃ u : ℝ, u ∈ Ioo (0 : ℝ) (1/((k : ℝ)+1)) ∧
      ∀ᵐ ω ∂P, Function.Injective (Y u.toNNReal ω) := by
    apply Measure.exists_mem_of_measure_ne_zero_of_ae
      (show volume (Ioo (0 : ℝ) (1/((k : ℝ)+1))) ≠ 0 by
        rw [Real.volume_Ioo,sub_zero]
        exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    exact ae_restrict_of_ae_restrict_of_subset (fun _ hu => hu.1) hgood
  choose u hu hg using hex
  refine ⟨fun k => (u k).toNNReal,fun k => Real.toNNReal_pos.mpr (hu k).1,?_,hg⟩
  have hulim : Tendsto u atTop (𝓝 0) := squeeze_zero (fun k => (hu k).1.le)
    (fun k => (hu k).2.le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [Real.toNNReal_zero] using tendsto_real_toNNReal hulim


set_option backward.isDefEq.respectTransparency false in
lemma jacobi_positive_time_strict_order_of_collision_occupation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (a b θ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hTest : ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 f →
      (∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℝ), f (z ∘ σ) = f z) →
      ∃ J : ℝ≥0 → Ω → ℝ, Martingale J ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
        ∀ᵐ ω ∂P, ∀ S, f (Y S ω) - f (Y 0 ω) = J S ω +
          ∫ u in Ioc (0 : ℝ) (S : ℝ), symmetricJacobiGeneratorExtension n a b θ f (Y u.toNNReal ω))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hocc : ∀ᵐ ω ∂P, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (Y u.toNNReal ω))
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → StrictMono (Y t ω) := by
  obtain ⟨ρ,_hρpos,hρ,hgood⟩ := exists_good_times_of_collision_occupation_zero n ℱ Y hYa hYc hocc
  exact jacobi_positive_time_strict_order_of_good_times n a b θ ℱ Y hYa hYc hY hTest
    ρ hρ ha hb hθ hgood hYo


set_option backward.isDefEq.respectTransparency false in
lemma jacobi_positive_time_strict_order_of_source_limit_and_occupation {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (haphys : 0 ≤ a) (hbphys : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (hocc : ∀ᵐ ω ∂P, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (Y u.toNNReal ω))
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → StrictMono (Y t ω) := by
  apply jacobi_positive_time_strict_order_of_collision_occupation n a b θ ℱ Y hYa hYc hY
    _ haphys hbphys hθ hocc hYo
  intro f hf hsym
  obtain ⟨I,_hI,hMm,hMc,_hM2,hF⟩ := jacobi_symmetric_C2_ito_of_source_limit n a b θ
    B hB ℱ hBa hind hcross hjoint X hXa hXc hX hsep ha hXI
    Y hYa hYc hY hlim f hf hsym
  exact ⟨finiteItoDriverSum I Finset.univ,hMm,hMc,hF⟩

end LaguerreGeneral.Internal
