module

public import LaguerreEvolution.Internal.StrictStartJacobiSourceSDE
public import LaguerreEvolution.Internal.JacobiStrictInitialApproximation
public import LaguerreEvolution.Internal.JacobiSourceNoiseEnergy
public import LaguerreEvolution.Internal.GeometricMartingaleControl
public import LaguerreEvolution.Internal.VectorPicardGlobalLimit
public import LaguerreEvolution.Internal.BoundedItoMomentBounds
import Mathlib.Tactic

/-! Actual strict source families and a weak-start original-adapted path limit. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_fast_strict_start_jacobi_family
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedUnitCube n) :
    ∃ X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ, ∀ k : ℕ,
      StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P,Continuous (fun t => (X k) t ω)) ∧ ((X k) 0=ᵐ[P] (fun _ω : Ω => jacobiStrictInitialState n x k)) ∧
      (∀ᵐ ω ∂P,∀ t,(X k) t ω ∈ Icc (0 : Fin n → ℝ) 1 ∧ StrictMono ((X k) t ω)) ∧
      StronglyAdapted ℱ (W k) ∧ (∀ᵐ ω ∂P,Continuous (fun t => (W k) t ω)) ∧
      (∀ i,Martingale (fun t ω => (W k) t ω i) ℱ P ∧ (∀ t,MemLp (fun ω => (W k) t ω i) 2 P) ∧
        ∀ S,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
          (fun ω => (W k) S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
        (fun r : ℝ => jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P,∀ S i,(X k) S ω i=(fun _ω : Ω => jacobiStrictInitialState n x k) ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i)+(W k) S ω i) ∧
      (∀ i S,∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
        (fun ω => (X k) S ω i-(X k) 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) := by
  have hex (k : ℕ) := exists_jacobi_uniformly_separated_source_sde
    n B hB ℱ hBa hind hcross hjoint a b θ (jacobiStrictInitialGap n k)
    ha hb hθ (jacobiStrictInitialGap_pos n k) (jacobiStrictInitialGap_le_one n k)
    (fun _ω : Ω => jacobiStrictInitialState n x k) stronglyMeasurable_const
    (Eventually.of_forall fun _ => (jacobiStrictInitialState_mem n x k).2)
    (Eventually.of_forall fun _ i j hij => jacobiStrictInitialState_gap n x k i j hij)
    (Eventually.of_forall fun _ => (jacobiStrictInitialState_mem n x k).1)
  choose X W hsol using hex
  exact ⟨X,W,hsol⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_weak_start_jacobi_path_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedUnitCube n) :
    ∃ X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ, (∀ k : ℕ,
      StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P,Continuous (fun t => (X k) t ω)) ∧ ((X k) 0=ᵐ[P] (fun _ω : Ω => jacobiStrictInitialState n x k)) ∧
      (∀ᵐ ω ∂P,∀ t,(X k) t ω ∈ Icc (0 : Fin n → ℝ) 1 ∧ StrictMono ((X k) t ω)) ∧
      StronglyAdapted ℱ (W k) ∧ (∀ᵐ ω ∂P,Continuous (fun t => (W k) t ω)) ∧
      (∀ i,Martingale (fun t ω => (W k) t ω i) ℱ P ∧ (∀ t,MemLp (fun ω => (W k) t ω i) 2 P) ∧
        ∀ S,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
          (fun ω => (W k) S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
        (fun r : ℝ => jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P,∀ S i,(X k) S ω i=(fun _ω : Ω => jacobiStrictInitialState n x k) ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i)+(W k) S ω i) ∧
      (∀ i S,∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
        (fun ω => (X k) S ω i-(X k) 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ) ∧
      ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
        Y = vectorPicardGlobalLimit X ∧ StronglyAdapted ℱ Y ∧
        (Y 0 =ᵐ[P] fun _ω : Ω => x.val) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t,
          Y t ω ∈ orderedUnitCube n ∧ Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
        ∀ (m : ℕ) (i : Fin n), ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
          ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
  obtain ⟨X,W,hsol⟩ := exists_fast_strict_start_jacobi_family
    n B hB ℱ hBa hind hcross hjoint a b θ ha hb hθ x
  have hdata (k : ℕ) : StronglyAdapted ℱ (X k) ∧
      (∀ᵐ ω ∂P,Continuous (fun t => X k t ω)) ∧
      (X k 0=ᵐ[P] fun _ω : Ω => jacobiStrictInitialState n x k) ∧
      (∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1) ∧
      (∀ᵐ ω ∂P,∀ t,Monotone (X k t ω)) ∧
      (∀ᵐ ω ∂P,∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),Function.Injective (X k r.toNNReal ω)) ∧
      (∀ i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
        (fun r : ℝ => jacobiItoDrift n a b θ (X k r.toNNReal ω) i) volume s t) ∧
      (∀ i S,∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) S ∧
        (fun ω => X k S ω i-X k 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) := by
    rcases hsol k with ⟨hXa,hXc,h0,hcube,_hWa,_hWc,_hWcoord,hXd,_hrec,hXI⟩
    refine ⟨hXa,hXc,h0,hcube.mono (fun _ h t => (h t).1),
      hcube.mono (fun _ h t => (h t).2.monotone),?_,hXd,hXI⟩
    filter_upwards [hcube] with ω h
    exact Eventually.of_forall fun r => (h r.toNNReal).2.injective
  have hθ0 : 0 ≤ θ := by linarith only [hθ]
  choose I hcoord hMa hMm hMc hM2 hmean hpath henergy using fun k =>
    exists_jacobi_synchronous_l1_path_control_with_energy n a b θ ha hb hθ0 B hB ℱ hBa hind
      (X (k+1)) (X k) (hdata (k+1)).1 (hdata k).1
      (hdata (k+1)).2.1 (hdata k).2.1
      (hdata (k+1)).2.2.2.1 (hdata k).2.2.2.1
      (hdata (k+1)).2.2.2.2.1 (hdata k).2.2.2.2.1
      (hdata (k+1)).2.2.2.2.2.1 (hdata k).2.2.2.2.2.1
      (hdata (k+1)).2.2.2.2.2.2.1 (hdata k).2.2.2.2.2.2.1
      (hdata (k+1)).2.2.2.2.2.2.2 (hdata k).2.2.2.2.2.2.2
  let M := fun k => finiteItoDriverSum (I k) Finset.univ
  have hD0 (k : ℕ) : (∫ ω,∑ i,|X (k+1) 0 ω i-X k 0 ω i| ∂P) ≤
      2*n*(1/16 : ℝ)^k := by
    calc
      _ = ∫ _ω : Ω,∑ i,|jacobiStrictInitialState n x (k+1) i-jacobiStrictInitialState n x k i| ∂P :=
        integral_congr_ae (by
          filter_upwards [(hdata (k+1)).2.2.1,(hdata k).2.2.1] with ω hx hy
          simp only [hx,hy])
      _ = ∑ i,|jacobiStrictInitialState n x (k+1) i-jacobiStrictInitialState n x k i| := by
        simp only [integral_const,probReal_univ,one_smul]
      _ ≤ _ := jacobiStrictInitialState_adjacent_l1 n x k
  have hnoise (m : ℕ) : ∀ᵐ ω ∂P,∀ᶠ k in atTop,∀ t ≤ (m : ℝ≥0),
      ‖M k t ω‖ ≤ (3/4 : ℝ)^k := by
    apply ae_eventually_martingale_small_on_horizon ℱ M hMm hMc hM2 (m : ℝ≥0)
      (8*(n : ℝ)^2*m) (by positivity)
    intro k t ht
    calc
      _ ≤ 4*n*t*(∫ ω,∑ i,|X (k+1) 0 ω i-X k 0 ω i| ∂P) := henergy k t
      _ ≤ 4*n*t*(2*n*(1/16 : ℝ)^k) := mul_le_mul_of_nonneg_left (hD0 k) (by positivity)
      _ = 8*(n : ℝ)^2*t*(1/16 : ℝ)^k := by ring
      _ ≤ 8*(n : ℝ)^2*m*(1/4 : ℝ)^k := by
        gcongr
        · exact ht
        · norm_num
  have hinc (m : ℕ) (i : Fin n) : ∀ᵐ ω ∂P,∀ᶠ k in atTop,∀ t ≤ (m : ℝ≥0),
      ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
    filter_upwards [hnoise m,ae_all_iff.mpr hpath,
      ae_all_iff.mpr (fun k => (hdata k).2.2.1)] with ω hn hp h0
    have hadj : ∀ᶠ k in atTop,∀ t ≤ (m : ℝ≥0),
        ‖X (k+1) t ω i-X k t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
      filter_upwards [hn,eventually_jacobi_strict_initial_rate n] with k hk hrate t ht
      rw [Real.norm_eq_abs]
      calc
        _ ≤ ∑ j,|X (k+1) t ω j-X k t ω j| := Finset.single_le_sum
          (fun j _ => abs_nonneg (X (k+1) t ω j-X k t ω j)) (Finset.mem_univ i)
        _ ≤ (∑ j,|X (k+1) 0 ω j-X k 0 ω j|)+M k t ω := hp k t
        _ = (∑ j,|jacobiStrictInitialState n x (k+1) j-jacobiStrictInitialState n x k j|)+M k t ω := by
          rw [h0 (k+1),h0 k]
        _ ≤ 2*n*(1/16 : ℝ)^k+M k t ω := add_le_add
          (jacobiStrictInitialState_adjacent_l1 n x k) le_rfl
        _ ≤ 2*n*(1/16 : ℝ)^k+‖M k t ω‖ := add_le_add le_rfl
          (by simpa only [Real.norm_eq_abs] using le_abs_self (M k t ω))
        _ ≤ _ := by linarith only [hrate,hk t ht]
    obtain ⟨K,hK⟩ := eventually_atTop.mp hadj
    apply eventually_atTop.mpr
    refine ⟨K,?_⟩
    intro k hk t ht
    have h := hK (k+1) (hk.trans (Nat.le_succ k)) t ht
    simp only [Nat.add_assoc,Nat.reduceAdd] at h
    apply h.trans
    rw [pow_succ]
    nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) k]
  let Y := vectorPicardGlobalLimit X
  have hcommon := vectorPicardGlobalLimit_common_paths n X (fun k => (hdata k).2.1) hinc
  have hYa : StronglyAdapted ℱ Y := vectorPicardGlobalLimit_stronglyAdapted ℱ n X (fun k => (hdata k).1)
  have hY0 : Y 0=ᵐ[P] fun _ω : Ω => x.val := by
    filter_upwards [hcommon,ae_all_iff.mpr (fun k => (hdata k).2.2.1)] with ω hc h0
    have ht : Tendsto (fun k => X k 0 ω) atTop (𝓝 x.val) :=
      (tendsto_jacobiStrictInitialState n x).congr' (Eventually.of_forall fun k => (h0 k).symm)
    exact tendsto_nhds_unique (hc.2 0) ht
  refine ⟨X,W,hsol,Y,rfl,hYa,hY0,?_,hinc⟩
  filter_upwards [hcommon,ae_all_iff.mpr (fun k => (hsol k).2.2.2.1)] with ω hc hcube
  refine ⟨hc.1,?_⟩
  intro t
  refine ⟨(isClosed_orderedUnitCube n).mem_of_tendsto (hc.2 t) (Eventually.of_forall fun k => ?_),hc.2 t⟩
  exact ⟨(hcube k t).2.monotone,(hcube k t).1⟩

set_option backward.isDefEq.respectTransparency false in
lemma exists_jacobi_cube_path_limit_noise
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hYa : StronglyAdapted ℱ Y) (hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω))
    (hYcube : ∀ᵐ ω ∂P,∀ t,Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXcube : ∀ k,∀ᵐ ω ∂P,∀ t,X k t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hconv : ∀ᵐ ω ∂P,∀ t,Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω)))
    (hWH : ∀ k i T,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) T ∧
      (fun ω => W k T ω i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) :
    ∃ J : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P,Continuous (fun t => J t ω)) ∧
      (∀ i,Martingale (fun t ω => J t ω i) ℱ P ∧ (∀ t,MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ T,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) T ∧
          (fun ω => J T ω i)=ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => J 0 ω i)=ᵐ[P] fun _ => 0) ∧
        (∀ T,(∫ ω,J T ω i ∂P)=0) ∧ ∀ T,(∫ ω,J T ω i^2 ∂P) ≤ T) ∧
      ∀ i T,
        Tendsto (fun k => ∫ ω,(W k T ω i-J T ω i)^2 ∂P) atTop (𝓝 0) ∧
        TendstoInMeasure P (fun k ω => W k T ω i) atTop (fun ω => J T ω i) := by
  let K := fun i t ω => jacobiItoDiffusion (Y t ω i)
  have hKa (i) : StronglyAdapted ℱ (K i) := fun t =>
    jacobiItoDiffusion_continuous.comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable (hYa t))
  have hKc (i) : ∀ᵐ ω ∂P,Continuous (fun t => K i t ω) :=
    hYc.mono fun _ hc => jacobiItoDiffusion_continuous.comp ((continuous_apply i).comp hc)
  have hKb (i) : ∀ᵐ ω ∂P,∀ t,‖K i t ω‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    hYcube.mono fun _ hc t => jacobiItoDiffusion_bound _ ⟨(hc t).1 i,(hc t).2 i⟩
  choose I hIa hIm hIc hI2 hIH using fun i =>
    exists_global_bounded_ito_terminal (hB i) ℱ (hBa i) (hind i) (K i) (hKa i) (hKc i) 1 (hKb i)
  let J := fun t ω i => I i t ω
  have hJa : StronglyAdapted ℱ J := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.stronglyMeasurable (Measurable.of_eval fun i => (hIa i t).measurable)
  have hJc : ∀ᵐ ω ∂P,Continuous (fun t => J t ω) := by
    filter_upwards [ae_all_iff.mpr hIc] with ω hc
    exact continuous_pi fun i => hc i
  have hI0 (i) : I i 0=ᵐ[P] fun _ => 0 := by
    obtain ⟨H,hH,hI⟩ := hIH i 0
    exact hI.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (K i) H hH)
  have hmean (i) := ito_terminal_characterization_zero_mean (hB i).toIsPreBrownianReal ℱ
    (hBa i) (hind i) (K i) (I i) (hIm i) (hIH i)
  have henergy (i) : ∀ T,(∫ ω,I i T ω^2 ∂P) ≤ T := by
    simpa only [NNReal.coe_one,one_pow,one_mul] using
      ito_terminal_characterization_energy_le (hB i).toIsPreBrownianReal ℱ
        (hBa i) (hind i) (K i) (I i) 1 (hKb i) (hIH i)
  refine ⟨J,hJa,hJc,fun i => ⟨hIm i,hI2 i,hIH i,hI0 i,hmean i,henergy i⟩,?_⟩
  intro i T
  choose H hH hW using fun k => hWH k i T
  obtain ⟨G,hG,hI⟩ := hIH i T
  have hb : ∀ k,∀ᵐ ω ∂P,∀ t,‖jacobiItoDiffusion (X k t ω i)‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    fun k => (hXcube k).mono fun _ hc t => jacobiItoDiffusion_bound _ ⟨(hc t).1 i,(hc t).2 i⟩
  have hlim : ∀ᵐ ω ∂P,∀ t,Tendsto (fun k => jacobiItoDiffusion (X k t ω i)) atTop (𝓝 (K i t ω)) := by
    filter_upwards [hconv] with ω hc t
    exact (jacobiItoDiffusion_continuous.tendsto _).comp (((continuous_apply i).tendsto _).comp (hc t))
  have hclass := predictable_cutoff_dominated_tendsto ℱ
    (fun k t ω => jacobiItoDiffusion (X k t ω i)) (K i) 1 T H G hH hG hb hlim
  have hterm := itoTerminalIsometry_tendsto (hB i).toIsPreBrownianReal ℱ
    (hBa i) (hind i) atTop H G hclass
  have hinmeasure := tendstoInMeasure_of_tendsto_Lp hterm
  refine ⟨?_,hinmeasure.congr (fun k => (hW k).symm) hI.symm⟩
  have hs := (tendsto_iff_norm_sub_tendsto_zero.mp hterm).pow 2
  have heq (k) : (∫ ω,(W k T ω i-J T ω i)^2 ∂P) =
      ‖itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H k)-
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) G‖^2 := by
    rw [realL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hW k,hI,Lp.coeFn_sub
      (itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H k))
      (itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) G)] with ω hw hi hsub
    simp only [Pi.sub_apply] at hsub
    change (W k T ω i-I i T ω)^2 = _
    rw [hsub,hw,hi]
  simpa only [heq,zero_pow (by decide : 2 ≠ 0)] using hs

set_option backward.isDefEq.respectTransparency false in
theorem exists_weak_start_jacobi_path_limit_with_noise
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ)
    (x : orderedUnitCube n) :
    ∃ X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ, (∀ k : ℕ,
      StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P,Continuous (fun t => (X k) t ω)) ∧ ((X k) 0=ᵐ[P] (fun _ω : Ω => jacobiStrictInitialState n x k)) ∧
      (∀ᵐ ω ∂P,∀ t,(X k) t ω ∈ Icc (0 : Fin n → ℝ) 1 ∧ StrictMono ((X k) t ω)) ∧
      StronglyAdapted ℱ (W k) ∧ (∀ᵐ ω ∂P,Continuous (fun t => (W k) t ω)) ∧
      (∀ i,Martingale (fun t ω => (W k) t ω i) ℱ P ∧ (∀ t,MemLp (fun ω => (W k) t ω i) 2 P) ∧
        ∀ S,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
          (fun ω => (W k) S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
        (fun r : ℝ => jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P,∀ S i,(X k) S ω i=(fun _ω : Ω => jacobiStrictInitialState n x k) ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i)+(W k) S ω i) ∧
      (∀ i S,∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion ((X k) t ω i)) S ∧
        (fun ω => (X k) S ω i-(X k) 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ ((X k) r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ) ∧
      ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
        Y = vectorPicardGlobalLimit X ∧ StronglyAdapted ℱ Y ∧
        (Y 0 =ᵐ[P] fun _ω : Ω => x.val) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t,
          Y t ω ∈ orderedUnitCube n ∧ Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
        (∀ (m : ℕ) (i : Fin n), ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
          ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k) ∧
    ∃ J : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P,Continuous (fun t => J t ω)) ∧
      (∀ i,Martingale (fun t ω => J t ω i) ℱ P ∧ (∀ t,MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ T,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) T ∧
          (fun ω => J T ω i)=ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => J 0 ω i)=ᵐ[P] fun _ => 0) ∧
        (∀ T,(∫ ω,J T ω i ∂P)=0) ∧ ∀ T,(∫ ω,J T ω i^2 ∂P) ≤ T) ∧
      ∀ i T,
        Tendsto (fun k => ∫ ω,(W k T ω i-J T ω i)^2 ∂P) atTop (𝓝 0) ∧
        TendstoInMeasure P (fun k ω => W k T ω i) atTop (fun ω => J T ω i) := by
  obtain ⟨X,W,hsol,Y,hYdef,hYa,hY0,hcommon,hinc⟩ := exists_weak_start_jacobi_path_limit
    n B hB ℱ hBa hind hcross hjoint a b θ ha hb hθ x
  have hWH (k i T) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X k t ω i)) T ∧
      (fun ω => W k T ω i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    rcases hsol k with ⟨_hXa,_hXc,_h0,_hcube,_hWa,_hWc,hWcoord,_hXd,_hrec,_hXI⟩
    exact (hWcoord i).2.2 T
  obtain ⟨J,hJa,hJc,hJcoord,hJlim⟩ := exists_jacobi_cube_path_limit_noise
    n B hB ℱ hBa hind X W Y hYa (hcommon.mono fun _ h => h.1)
    (hcommon.mono fun _ h t => (h.2 t).1.2)
    (fun k => (hsol k).2.2.2.1.mono fun _ h t => (h t).1)
    (hcommon.mono fun _ h t => (h.2 t).2) hWH
  exact ⟨X,W,hsol,Y,hYdef,hYa,hY0,hcommon,hinc,J,hJa,hJc,hJcoord,hJlim⟩

end LaguerreGeneral.Internal
