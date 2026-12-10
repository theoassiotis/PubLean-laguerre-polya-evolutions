module

public import LaguerreEvolution.Internal.JacobiCollisionOccupation
public import LaguerreEvolution.Internal.JacobiWeakSourceAssembly
public import LaguerreEvolution.Internal.GoodTimeJacobiNoncollision
public import LaguerreEvolution.Internal.WeakStartJacobiPathLimit
import Mathlib.Tactic

/-! Actual weak-start singular Jacobi construction on the original Brownian basis.
The chosen path limit is fixed once before occupation, order and source reconstruction.
This is an internal construction theorem, not a newly frozen paper-facing anchor. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_weak_start_jacobi_source_sde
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
    ∃ Y J : ℝ≥0 → Ω → Fin n → ℝ, (Y 0 =ᵐ[P] fun _ω : Ω => x.val) ∧
    StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t, Y t ω ∈ orderedUnitCube n) ∧
    (∀ᵐ ω ∂P, ∀ t, 0 < t → StrictMono (Y t ω)) ∧
    StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
    (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
      (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
      ∀ S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
        (fun ω => J S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
    (∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t) ∧
    (∀ᵐ ω ∂P, ∀ t i, Y t ω i=Y 0 ω i+J t ω i+
      ∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i) ∧
    (∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i)=ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
    (∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω)) := by
  obtain ⟨X,W,hsol,Y,_hYdef,hYa,hY0,hcommon,_hinc,J,hJa,hJc,hJcoord,_hJlim⟩ :=
    exists_weak_start_jacobi_path_limit_with_noise
      n B hB ℱ hBa hind hcross hjoint a b θ ha hb hθ x
  have hXa (k) := (hsol k).1
  have hXc (k) := (hsol k).2.1
  have hX (k) : ∀ᵐ ω ∂P, ∀ t, X k t ω ∈ Icc (0 : Fin n → ℝ) 1 :=
    (hsol k).2.2.2.1.mono fun _ h t => (h t).1
  have hXstrict (k) : ∀ᵐ ω ∂P, ∀ t, StrictMono (X k t ω) :=
    (hsol k).2.2.2.1.mono fun _ h t => (h t).2
  have hsep (k) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (X k r.toNNReal ω) :=
    (hXstrict k).mono fun _ h => Eventually.of_forall fun r => (h r.toNNReal).injective
  have hXd (k i) := (hsol k).2.2.2.2.2.2.2.1 i
  have hXI (k i S) := (hsol k).2.2.2.2.2.2.2.2.2 i S
  have hWmart (k i) := ((hsol k).2.2.2.2.2.2.1 i).1
  have hWH (k i T) := ((hsol k).2.2.2.2.2.2.1 i).2.2 T
  have hEq (k) : ∀ᵐ ω ∂P,∀ t i,X k t ω i=X k 0 ω i+W k t ω i+
      ∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiItoDrift n a b θ (X k r.toNNReal ω) i := by
    rcases hsol k with ⟨_hXa,_hXc,h0,_hcube,_hWa,_hWc,_hWcoord,_hXd,hrec,_hXI⟩
    filter_upwards [h0,hrec] with ω hz hr t i
    have hi := hr t i
    rw [hz]
    linarith only [hi]
  have hYc := hcommon.mono fun _ h => h.1
  have hYordered := hcommon.mono fun _ h t => (h.2 t).1
  have hYcube := hYordered.mono fun _ h t => (h t).2
  have hYo := hYordered.mono fun _ h t => (h t).1
  have hlim := hcommon.mono fun _ h t => (h.2 t).2
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) hθ
  have hocc := jacobi_source_limit_collision_occupation_zero
    n B hB ℱ hBa hind hcross hjoint a b θ ha hb hθ X W Y
    hXa hXc hX hXstrict hWmart hWH hEq
    (fun t => ((hYa t).mono (ℱ.le t)).aestronglyMeasurable) hYc hYcube hYo hlim
  have horder := jacobi_positive_time_strict_order_of_source_limit_and_occupation
    n a b θ B hB ℱ hBa hind hcross hjoint X hXa hXc hX hsep hXd hXI
    Y hYa hYc hYcube hlim ha hb hθ hocc hYo
  have hc := jacobi_weak_source_contract_of_positive_order
    n a b θ B hB ℱ hBa hind hcross hjoint X hXa hXc hX hsep hXd hXI
    Y hYa hYc hYordered hlim horder J hJc (fun i => (hJcoord i).2.2.1)
    hθ0 W hXstrict hWmart hWH hEq hJa
    (fun i => (hJcoord i).1) (fun i => (hJcoord i).2.1)
  exact ⟨Y,J,hY0,hc⟩

end LaguerreGeneral.Internal
