module

public import LaguerreEvolution.Internal.JacobiAbsoluteDifferenceIto
public import LaguerreEvolution.Internal.JacobiSignedDriftIntegral
import Mathlib.Tactic

/-! Synchronous L¹ contraction and indistinguishability for GIVEN ordered-cube
Jacobi SDE representations with original positive-time a.e. separation. No
existence, invariant chamber, or separation producer is asserted. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma unitCube_l1_distance_bound (n : ℕ) (x y : Fin n → ℝ)
    (hx : x ∈ Icc (0 : Fin n → ℝ) 1) (hy : y ∈ Icc (0 : Fin n → ℝ) 1) :
    0 ≤ (∑ i, |x i - y i|) ∧ (∑ i, |x i - y i|) ≤ n := by
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have h : ∀ i, |x i - y i| ≤ 1 := by
    intro i
    have hx0 : (0 : ℝ) ≤ x i := hx.1 i
    have hx1 : x i ≤ (1 : ℝ) := hx.2 i
    have hy0 : (0 : ℝ) ≤ y i := hy.1 i
    have hy1 : y i ≤ (1 : ℝ) := hy.2 i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma unitCube_l1_distance_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) (x y : Ω → Fin n → ℝ)
    (hxm : StronglyMeasurable x) (hym : StronglyMeasurable y)
    (hx : ∀ᵐ ω ∂P, x ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hy : ∀ᵐ ω ∂P, y ω ∈ Icc (0 : Fin n → ℝ) 1) :
    Integrable (fun ω => ∑ i, |x ω i - y ω i|) P := by
  have hm : StronglyMeasurable (fun ω => ∑ i, |x ω i - y ω i|) :=
    Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
      continuous_abs.comp_stronglyMeasurable
        (((continuous_apply i).comp_stronglyMeasurable hxm).sub
          ((continuous_apply i).comp_stronglyMeasurable hym)))
  apply (integrable_const (n : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [hx, hy] with ω hxω hyω
  have hb := unitCube_l1_distance_bound n _ _ hxω hyω
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_synchronous_l1_contraction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXo : ∀ᵐ ω ∂P, ∀ t, Monotone (X t ω))
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hXs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (hYs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω))
    (hXd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) volume s t)
    (hYd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i - Y 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (Y r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) (T : ℝ≥0) :
    Integrable (fun ω => ∑ i, |X T ω i - Y T ω i|) P ∧
      (∫ ω, ∑ i, |X T ω i - Y T ω i| ∂P) ≤ ∫ ω, ∑ i, |X 0 ω i - Y 0 ω i| ∂P := by
  have hxi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hyi (i) : StronglyAdapted ℱ (fun t ω => Y t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hYa t)
  have hxc (i) : ∀ᵐ ω ∂P, Continuous (fun t => X t ω i) :=
    hXc.mono fun _ h => (continuous_apply i).comp h
  have hyc (i) : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω i) :=
    hYc.mono fun _ h => (continuous_apply i).comp h
  choose I hIa hIm hIc hI2 hIH hmean hIto using fun i =>
    jacobi_absolute_difference_ito (hB i) ℱ (hBa i) (hind i)
      (fun t ω => X t ω i) (fun t ω => Y t ω i)
      (fun t ω => jacobiItoDrift n a b θ (X t ω) i)
      (fun t ω => jacobiItoDrift n a b θ (Y t ω) i)
      (hxi i) (hyi i) (hxc i) (hyc i) (hXd i) (hYd i)
      (hX.mono fun _ h t => ⟨(h t).1 i, (h t).2 i⟩)
      (hY.mono fun _ h t => ⟨(h t).1 i, (h t).2 i⟩) (hXI i) (hYI i)
  let D := fun t ω => ∑ i, |X t ω i - Y t ω i|
  have hD (t : ℝ≥0) : Integrable (D t) P := unitCube_l1_distance_integrable P n (X t) (Y t)
    ((hXa t).mono (ℱ.le t)) ((hYa t).mono (ℱ.le t))
    (hX.mono fun _ h => h t) (hY.mono fun _ h => h t)
  have hIM (i) : Integrable (fun ω => I i T ω) P := (hIm i).integrable T
  have hsum : Integrable (fun ω => ∑ i, I i T ω) P := integrable_finsetSum _ (fun i _ => hIM i)
  have hmeanSum : (∫ ω, ∑ i, I i T ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hIM i)]
    simp only [hmean, Finset.sum_const_zero]
  have hdrift := jacobi_signed_drift_integral_nonpos_ae P n a b θ ha hb hθ X Y
    hXc hYc hX hY hXo hYo hXs hYs hXd hYd
  have hle : ∀ᵐ ω ∂P, D T ω ≤ D 0 ω + ∑ i, I i T ω := by
    filter_upwards [ae_all_iff.mpr hIto, hdrift] with ω hi hd
    have hs : D T ω - D 0 ω = (∑ i, I i T ω) +
        ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (X r.toNNReal ω i - Y r.toNNReal ω i) *
          (jacobiItoDrift n a b θ (X r.toNNReal ω) i - jacobiItoDrift n a b θ (Y r.toNNReal ω) i) := by
      change (∑ i, |X T ω i-Y T ω i|) - (∑ i, |X 0 ω i-Y 0 ω i|) = _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hi i T
    linarith only [hs, hd T]
  refine ⟨hD T, ?_⟩
  have h := integral_mono_ae (hD T) ((hD 0).add hsum) hle
  change (∫ ω, D T ω ∂P) ≤ ∫ ω, D 0 ω + ∑ i, I i T ω ∂P at h
  rw [integral_add (hD 0) hsum, hmeanSum, add_zero] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_synchronous_pathwise_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXo : ∀ᵐ ω ∂P, ∀ t, Monotone (X t ω))
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hXs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (hYs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω))
    (hXd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) volume s t)
    (hYd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i - Y 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (Y r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) (h0 : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Y t ω := by
  let D := fun t ω => ∑ i, |X t ω i - Y t ω i|
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact continuous_finsetSum _ fun i _ => (((continuous_apply i).comp hx).sub ((continuous_apply i).comp hy)).abs
  have hD0 : (∫ ω, D 0 ω ∂P) = 0 := by
    calc
      _ = ∫ _ω : Ω, (0 : ℝ) ∂P := integral_congr_ae (h0.mono fun ω h => by simp [D, h])
      _ = 0 := integral_zero Ω ℝ
  have hDt (t : ℝ≥0) : D t =ᵐ[P] (fun _ => (0 : ℝ)) := by
    have hc := jacobi_synchronous_l1_contraction n a b θ ha hb hθ B hB ℱ hBa hind
      X Y hXa hYa hXc hYc hX hY hXo hYo hXs hYs hXd hYd hXI hYI t
    have hn : ∀ ω, 0 ≤ D t ω := fun ω => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hz : (∫ ω, D t ω ∂P) = 0 := le_antisymm (hc.2.trans_eq hD0) (integral_nonneg hn)
    exact (integral_eq_zero_iff_of_nonneg hn hc.1).mp hz
  have hcommon := continuous_process_indistinguishable D (fun _ _ => (0 : ℝ)) hDc
    (Eventually.of_forall fun _ => continuous_const) hDt
  filter_upwards [hcommon] with ω hω
  intro t
  funext i
  have hz : ∑ j, |X t ω j - Y t ω j| = 0 := hω t
  have hi : |X t ω i - Y t ω i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (X t ω j - Y t ω j))).mp hz i (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp hi)

end LaguerreGeneral.Internal
