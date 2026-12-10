module

public import LaguerreEvolution.Internal.JacobiSquareRootCutoffWellposedness
public import LaguerreEvolution.Internal.JacobiCutoffGoodPrefix
public import LaguerreEvolution.Internal.JacobiStoppedLogBarrier
public import LaguerreEvolution.Internal.JacobiCollisionScale
import Mathlib.Tactic

/-! Actual cutoff solutions, geometric collision bounds and eventual whole-prefix identity. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_jacobi_collision_cutoff_family
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (a b θ κ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξcube : ∀ᵐ ω ∂P, ξ ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hξgap : ∀ᵐ ω ∂P,∀ i j,i ≠ j → κ ≤ |ξ ω i-ξ ω j|) :
    ∃ X J : ℕ → ℝ≥0 → Ω → Fin n → ℝ,
      (∀ k : ℕ,
      (StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => (X k) t ω)) ∧
      (∀ i t, MemLp (fun ω => (X k) t ω i) 2 P) ∧ ((X k) 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t, (X k) t ω ∈ Icc (0 : Fin n → ℝ) 1) ∧
      StronglyAdapted ℱ (J k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => (J k) t ω)) ∧
      (∀ i, Martingale (fun t ω => (J k) t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => (J k) t ω i) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
          (fun ω => (J k) S ω i)=ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => (J k) 0 ω i)=ᵐ[P] fun _ => 0) ∧
        (∀ S, (∫ ω,(J k) S ω i ∂P)=0) ∧
        ∀ S, (∫ ω,(J k) S ω i^2 ∂P) ≤ S) ∧
      (∀ᵐ ω ∂P, ∀ S i, (X k) S ω i=ξ ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ (jacobiCollisionScale κ k/2) ((X k) r.toNNReal ω) i)+(J k) S ω i) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
        (fun ω => (X k) S ω i-(X k) 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ (jacobiCollisionScale κ k/2) ((X k) r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ᵐ ω ∂P, ∀ i (S : ℝ≥0), IntegrableOn
        (fun r : ℝ => jacobiDriftRegularization n a b θ (jacobiCollisionScale κ k/2) ((X k) r.toNNReal ω) i)
        (Ioc (0 : ℝ) (S : ℝ))) ∧
      ∀ i S, (∫ ω,((X k) S ω i-ξ ω i)^2 ∂P) ≤
        2*(2 * |θ| * (|a|+|a+b|+2*n/(jacobiCollisionScale κ k/2)^2))^2*(S : ℝ)^2+2*S ) ∧
      ∀ Z : ℝ≥0 → Ω → Fin n → ℝ, StronglyAdapted ℱ Z →
        (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) → (Z 0=ᵐ[P] ξ) →
        (∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiItoDiffusion (Z t ω i)) S ∧
          (fun ω => Z S ω i-Z 0 ω i-
            ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ (jacobiCollisionScale κ k/2) (Z r.toNNReal ω) i)
            =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) →
        ∀ᵐ ω ∂P, ∀ t,(X k) t ω=Z t ω) ∧
      (∀ k (T : ℝ≥0),P.real (closedPrefixEvent
        (fun t ω => jacobiGapSensor n (jacobiCollisionScale κ k) (X k t ω)) T) ≤
        ((2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3)*(T : ℝ)-
          (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log κ)*(1/2 : ℝ)^k) ∧
      (∀ᵐ ω ∂P,∀ j k,j ≤ k → ∀ T t,
        X j (min t (boundedClosedExitTime
          (fun s ω => min (jacobiGapSensor n (jacobiCollisionScale κ j) (X j s ω))
            (jacobiGapSensor n (jacobiCollisionScale κ j) (X k s ω))) T ω)) ω=
        X k (min t (boundedClosedExitTime
          (fun s ω => min (jacobiGapSensor n (jacobiCollisionScale κ j) (X j s ω))
            (jacobiGapSensor n (jacobiCollisionScale κ j) (X k s ω))) T ω)) ω) ∧
      (∀ᵐ ω ∂P,∀ m : ℕ,∀ᶠ k in atTop,∀ t ≤ (m : ℝ≥0),∀ i j,i ≠ j →
        jacobiCollisionScale κ k < |X k t ω i-X k t ω j|) ∧
      ∀ᵐ ω ∂P,∀ m : ℕ,∃ K : ℕ,∀ j,K ≤ j → ∀ k,j ≤ k →
        ∀ t ≤ (m : ℝ≥0),X j t ω=X k t ω := by
  have hθ0 : 0 ≤ θ := by linarith only [hθ]
  let δ := fun k => jacobiCollisionScale κ k/2
  have hδ (k) : 0 < δ k := half_pos (jacobiCollisionScale_pos κ hκ k)
  have hδη (k) : δ k ≤ jacobiCollisionScale κ k := by
    have hp := jacobiCollisionScale_pos κ hκ k
    dsimp only [δ]
    linarith only [hp]
  have hηκ (k) : jacobiCollisionScale κ k ≤ κ :=
    (jacobiCollisionScale_le_half κ hκ.le k).trans (by linarith only [hκ])
  have hex (k : ℕ) := exists_jacobi_square_root_cutoff_sde_with_pathwise_uniqueness
    n B hB ℱ hBa hind a b θ (δ k) ha hb hθ0 (hδ k) ξ hξa hξcube
  choose X J hsol using hex
  have hdata (k) : StronglyAdapted ℱ (X k) ∧
      (∀ᵐ ω ∂P,Continuous (fun t => X k t ω)) ∧ (X k 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1) ∧
      (∀ i S,∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
        (fun ω => X k S ω i-X k 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ (δ k) (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) := by
    rcases (hsol k).1 with ⟨hXa,hXc,_hX2,hX0,hXcube,_hJa,_hJc,_hcoord,_hrec,hXI,_hdrift,_hcap⟩
    exact ⟨hXa,hXc,hX0,hXcube,hXI⟩
  have hprob (k : ℕ) (T : ℝ≥0) : P.real (closedPrefixEvent
      (fun t ω => jacobiGapSensor n (jacobiCollisionScale κ k) (X k t ω)) T) ≤
      ((2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3)*(T : ℝ)-
        (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log κ)*(1/2 : ℝ)^k := by
    have hg : ∀ᵐ ω ∂P,∀ i j,i ≠ j → κ ≤ |X k 0 ω i-X k 0 ω j| := by
      filter_upwards [(hdata k).2.2.1,hξgap] with ω he hg
      simpa only [he] using hg
    have hbarr := jacobi_cutoff_stopped_log_barrier n a b θ (δ k) (hδ k)
      B hB ℱ hBa hind hcross hjoint (X k) (hdata k).1 (hdata k).2.1
      (hdata k).2.2.2.1 (hdata k).2.2.2.2 (δ k) (jacobiCollisionScale κ k) κ ha hb hθ
      (hδ k) (hδη k) (hδη k) (jacobiCollisionScale_lt_one κ hκ.le hκ1 k) (hηκ k) hg T
    exact real_measure_geometric_of_log_scale P _ κ _ hκ hκ1 k hbarr
  have hcompat (j k : ℕ) : ∀ᵐ ω ∂P,j ≤ k → ∀ T t,
      X j (min t (boundedClosedExitTime
        (fun s ω => min (jacobiGapSensor n (jacobiCollisionScale κ j) (X j s ω))
          (jacobiGapSensor n (jacobiCollisionScale κ j) (X k s ω))) T ω)) ω=
      X k (min t (boundedClosedExitTime
        (fun s ω => min (jacobiGapSensor n (jacobiCollisionScale κ j) (X j s ω))
          (jacobiGapSensor n (jacobiCollisionScale κ j) (X k s ω))) T ω)) ω := by
    by_cases hjk : j ≤ k
    · have hkη : δ k ≤ jacobiCollisionScale κ j :=
        (hδη k).trans (jacobiCollisionScale_antitone κ hκ.le hjk)
      have hc := jacobi_cutoff_common_gap_exit_pathwise_unique n B hB ℱ hBa hind
        a b θ (δ j) (δ k) (jacobiCollisionScale κ j) (hδ j) (hδ k) (hδη j) hkη
        (X j) (X k) (hdata j).1 (hdata k).1 (hdata j).2.1 (hdata k).2.1
        (hdata j).2.2.2.1 (hdata k).2.2.2.1 (hdata j).2.2.2.2 (hdata k).2.2.2.2
        ((hdata j).2.2.1.trans (hdata k).2.2.1.symm)
      exact hc.mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ hh => False.elim (hjk hh)
  have hcompall := ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => hcompat j k
  have hQ (T : ℝ≥0) : 0 ≤ (2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3)*(T : ℝ)-
      (1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log κ := by
    have hc : 0 ≤ 2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3 := by positivity
    have hl : Real.log κ ≤ 0 := Real.log_nonpos hκ.le hκ1
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hl).trans (mul_nonneg hc T.coe_nonneg))
  have hgood (m : ℕ) : ∀ᵐ ω ∂P,∀ᶠ k in atTop,∀ t ≤ (m : ℝ≥0),∀ i j,i ≠ j →
      jacobiCollisionScale κ k < |X k t ω i-X k t ω j| := by
    have hbc := ae_eventually_notMem_of_half_probability
      (fun k => closedPrefixEvent (fun t ω => jacobiGapSensor n (jacobiCollisionScale κ k) (X k t ω)) (m : ℝ≥0))
      _ (hQ m) (fun k => hprob k m)
    filter_upwards [hbc,ae_all_iff.mpr (fun k => (hdata k).2.1)] with ω hb hc
    filter_upwards [hb] with k hk
    intro t ht
    apply (jacobiGapSensor_pos_iff n (jacobiCollisionScale κ k) (X k t ω)).mp
    apply lt_of_not_ge
    intro hbad
    apply hk
    exact (closedPrefixEvent_iff _ (m : ℝ≥0) ω ((jacobiGapSensor_continuous n _).comp (hc k))).mpr ⟨t,ht,hbad⟩
  refine ⟨X,J,hsol,hprob,hcompall,ae_all_iff.mpr hgood,?_⟩
  filter_upwards [ae_all_iff.mpr hgood,hcompall,ae_all_iff.mpr (fun k => (hdata k).2.1)] with ω hg hc hx
  intro m
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hg m)
  refine ⟨K,?_⟩
  intro j hj k hjk t ht
  apply jacobi_cutoff_eq_on_good_prefix_of_common_exit n (jacobiCollisionScale κ j)
    (fun s => X j s ω) (fun s => X k s ω) (hx j) (hx k) (m : ℝ≥0) (hK j hj) _ t ht
  intro s
  simpa only [boundedClosedExitTime] using hc j k hjk (m : ℝ≥0) s


end LaguerreGeneral.Internal
