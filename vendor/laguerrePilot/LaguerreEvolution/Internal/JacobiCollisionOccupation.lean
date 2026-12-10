module

public import LaguerreEvolution.Internal.EndpointClusterClassification
public import LaguerreEvolution.Internal.JacobiInteriorCollisionOccupation
public import LaguerreEvolution.Internal.JacobiEndpointCollisionOccupation
import Mathlib.Tactic

/-! Combining endpoint-cluster occupation exclusion and the actual interior
Fatou estimate on one fixed weak-limit process. Dimension transports are
explicit and all common-event intersections are countable. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma endpointOccupationZeroWeight_measurable (r k : ℕ) (δ : ℝ) :
    Measurable (endpointOccupationZeroWeight r k δ) := by
  unfold endpointOccupationZeroWeight
  apply Finset.measurable_sum
  intro σ _
  have hS : Measurable (fun z : Fin (r + k) → ℝ => endpointClusterSum r (z ∘ σ)) :=
    ((endpointClusterSum_contDiff (r + k) r).continuous.comp
      (continuous_pi fun i => continuous_apply (σ i))).measurable
  exact (Measurable.ite (measurableSet_eq_fun hS measurable_const) measurable_const measurable_const).mul
    (((endpointOccupationExternal_contDiff r k δ).continuous.comp
      (continuous_pi fun i => continuous_apply (σ i))).measurable)

lemma endpointOccupationZeroWeight_bounds (r k : ℕ) (δ : ℝ) (z : Fin (r + k) → ℝ) :
    0 ≤ endpointOccupationZeroWeight r k δ z ∧ endpointOccupationZeroWeight r k δ z ≤
      (Fintype.card (Equiv.Perm (Fin (r + k))) : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun σ _ => mul_nonneg (by split_ifs <;> norm_num)
      (endpointOccupationExternal_bounds r k δ _).1
  · calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin (r + k)), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro σ _
        split_ifs
        · simpa only [one_mul] using (endpointOccupationExternal_bounds r k δ (z ∘ σ)).2
        · norm_num
      _ = _ := by simp

lemma continuous_vector_horizon_state_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (T : ℝ≥0) :
    AEMeasurable (fun z : ℝ × Ω => fun i : Fin n =>
      horizonIntegrand (fun t ω => Y t ω i) T z) (volume.prod P) := by
  apply aemeasurable_pi_iff.mpr
  intro i
  exact (continuous_process_horizon_aestronglyMeasurable P (fun t ω => Y t ω i)
    (fun t => (continuous_apply i).comp_aestronglyMeasurable (hYm t))
    (hYc.mono fun _ hc => (continuous_apply i).comp hc) T).aemeasurable

lemma measurable_bounded_state_horizon_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (g : (Fin n → ℝ) → ℝ) (hgm : Measurable g) (C : ℝ) (_hC : 0 ≤ C)
    (hg : ∀ z, |g z| ≤ C) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (T : ℝ≥0) :
    Integrable (horizonIntegrand (fun t ω => g (Y t ω)) T) (volume.prod P) ∧
      (∫ z, horizonIntegrand (fun t ω => g (Y t ω)) T z ∂volume.prod P) =
        ∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), g (Y t.toNNReal ω)) ∂P := by
  have hm : AEStronglyMeasurable (horizonIntegrand (fun t ω => g (Y t ω)) T) (volume.prod P) := by
    have hh := ((hgm.comp_aemeasurable (continuous_vector_horizon_state_aemeasurable P n Y hYm hYc T)).aestronglyMeasurable).indicator
      (itoTimeWindow_measurable T)
    convert hh using 1
    funext z
    by_cases hw : z ∈ itoTimeWindow T
    · simp only [Function.comp_apply, horizonIntegrand, indicator_of_mem hw]
    · simp only [horizonIntegrand, indicator_of_notMem hw]
  have hboundi : Integrable ((itoTimeWindow (Ω := Ω) T).indicator (fun _ => C)) (volume.prod P) :=
    (integrable_indicator_iff (itoTimeWindow_measurable T)).mpr
      (integrableOn_const (itoTimeWindow_measure_ne_top T))
  have hi : Integrable (horizonIntegrand (fun t ω => g (Y t ω)) T) (volume.prod P) := by
    apply hboundi.mono' hm
    exact Eventually.of_forall fun z => by
      by_cases hw : z ∈ itoTimeWindow T
      · simpa only [horizonIntegrand, indicator_of_mem hw, Real.norm_eq_abs] using hg (Y z.1.toNNReal z.2)
      · simp only [horizonIntegrand, indicator_of_notMem hw, norm_zero, le_refl]
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    change (∫ t : ℝ, (Ioc (0 : ℝ) (T : ℝ)).indicator (fun t => g (Y t.toNNReal ω)) t) = _
    exact integral_indicator measurableSet_Ioc

lemma endpoint_zero_weight_ae_of_expected_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r k : ℕ) (δ : ℝ)
    (Y : ℝ≥0 → Ω → Fin (r + k) → ℝ) (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hmean : ∀ T : ℝ≥0,
      (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationZeroWeight r k δ (Y t.toNNReal ω)) ∂P) = 0) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), endpointOccupationZeroWeight r k δ (Y t.toNNReal ω) = 0 := by
  let H := fun t ω => endpointOccupationZeroWeight r k δ (Y t ω)
  have hno (m : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ t : ℝ, horizonIntegrand H (m : ℝ≥0) (t, ω) = 0 := by
    have hi := measurable_bounded_state_horizon_integrable P (r + k) (endpointOccupationZeroWeight r k δ)
      (endpointOccupationZeroWeight_measurable r k δ) (Fintype.card (Equiv.Perm (Fin (r + k)))) (by positivity)
      (fun z => by rw [abs_of_nonneg (endpointOccupationZeroWeight_bounds r k δ z).1]; exact
        (endpointOccupationZeroWeight_bounds r k δ z).2) Y hYm hYc (m : ℝ≥0)
    have hn : ∀ z, 0 ≤ horizonIntegrand H (m : ℝ≥0) z := by
      intro z
      by_cases hw : z ∈ itoTimeWindow (m : ℝ≥0)
      · simpa only [horizonIntegrand, indicator_of_mem hw, H] using
          (endpointOccupationZeroWeight_bounds r k δ (Y z.1.toNNReal z.2)).1
      · simp only [horizonIntegrand, indicator_of_notMem hw, le_refl]
    have hz := (integral_eq_zero_iff_of_nonneg hn hi.1).mp (hi.2.trans (hmean m))
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := P) (ν := volume)).quasiMeasurePreserving.ae hz)
  filter_upwards [ae_all_iff.mpr hno] with ω hω
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hω), ae_restrict_mem measurableSet_Ioi] with t ht htpos
  obtain ⟨m, hm⟩ := exists_nat_gt t.toNNReal
  have htm : t ≤ (m : ℝ) := (Real.le_coe_toNNReal t).trans (by exact_mod_cast hm.le)
  have hw : (t, ω) ∈ itoTimeWindow (m : ℝ≥0) := ⟨htpos, by simpa only [NNReal.coe_natCast] using htm⟩
  simpa only [horizonIntegrand, indicator_of_mem hw, H] using ht m

lemma positive_finite_coordinates_small_cutoff (k : ℕ) (f : Fin k → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ m : ℕ, ∀ j : Fin k, 2 * (1 / ((m : ℝ) + 1)) ≤ f j := by
  have ht : Tendsto (fun m : ℕ => (2 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have he : ∀ᶠ m : ℕ in atTop, ∀ j : Fin k, (2 : ℝ) / ((m : ℝ) + 1) < f j :=
    Filter.eventually_all.mpr fun j => ht.eventually (gt_mem_nhds (hf j))
  obtain ⟨m, hm⟩ := he.exists
  refine ⟨m, fun j => ?_⟩
  simpa only [mul_one_div] using (hm j).le

lemma endpoint_zero_weights_exclude_clusters (r k : ℕ) (z : Fin (r + k) → ℝ)
    (hzero : ∀ m : ℕ, endpointOccupationZeroWeight r k (1 / ((m : ℝ) + 1)) z = 0) :
    ∀ σ : Equiv.Perm (Fin (r + k)),
      ¬(endpointClusterSum r (z ∘ σ) = 0 ∧ ∀ j : Fin k, 0 < (z ∘ σ) (Fin.natAdd r j)) := by
  intro σ hbad
  obtain ⟨m, hm⟩ := positive_finite_coordinates_small_cutoff k
    (fun j => (z ∘ σ) (Fin.natAdd r j)) hbad.2
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hext : endpointOccupationExternal r k δ (z ∘ σ) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    exact endpointOccupationPhi_one δ hδ _ (hm j)
  have hsingle : 1 ≤ endpointOccupationZeroWeight r k δ z := by
    calc
      (1 : ℝ) = (if endpointClusterSum r (z ∘ σ) = 0 then (1 : ℝ) else 0) *
          endpointOccupationExternal r k δ (z ∘ σ) := by rw [ite_eq_left hbad.1, hext, one_mul]
      _ ≤ _ := by
        unfold endpointOccupationZeroWeight
        exact Finset.single_le_sum
          (f := fun τ : Equiv.Perm (Fin (r + k)) =>
            (if endpointClusterSum r (z ∘ τ) = 0 then (1 : ℝ) else 0) *
              endpointOccupationExternal r k δ (z ∘ τ))
          (fun (τ : Equiv.Perm (Fin (r + k))) _ =>
          mul_nonneg (by split_ifs <;> norm_num)
            (endpointOccupationExternal_bounds r k δ (z ∘ τ)).1) (Finset.mem_univ σ)
  rw [hzero m] at hsingle
  norm_num at hsingle

lemma endpoint_cluster_occupation_zero_of_expected_weights
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r k : ℕ)
    (Y : ℝ≥0 → Ω → Fin (r + k) → ℝ) (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hmean : ∀ δ : ℝ, 0 < δ → ∀ T : ℝ≥0,
      (∫ ω, (∫ t in Ioc (0 : ℝ) (T : ℝ), endpointOccupationZeroWeight r k δ (Y t.toNNReal ω)) ∂P) = 0) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ σ : Equiv.Perm (Fin (r + k)),
      ¬(endpointClusterSum r (Y t.toNNReal ω ∘ σ) = 0 ∧
        ∀ j : Fin k, 0 < (Y t.toNNReal ω ∘ σ) (Fin.natAdd r j)) := by
  have hno (m : ℕ) := endpoint_zero_weight_ae_of_expected_zero P r k (1 / ((m : ℝ) + 1))
    Y hYm hYc (hmean _ (by positivity))
  filter_upwards [ae_all_iff.mpr hno] with ω hω
  filter_upwards [ae_all_iff.mpr hω] with t ht
  exact endpoint_zero_weights_exclude_clusters r k (Y t.toNNReal ω) ht

lemma jacobi_collision_occupation_zero_of_endpoint_and_interior
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hYcube : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hYorder : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hinterior : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ i j : Fin n, i ≠ j → ¬(Y t.toNNReal ω i = Y t.toNNReal ω j ∧
        0 < Y t.toNNReal ω i ∧ Y t.toNNReal ω i < 1))
    (hzero : ∀ (r k : ℕ) (h : r + k = n), 2 ≤ r →
      ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ¬(endpointClusterSum r (fun i => Y t.toNNReal ω (Fin.cast h i)) = 0 ∧
          ∀ j : Fin k, 0 < Y t.toNNReal ω (Fin.cast h (Fin.natAdd r j))))
    (hone : ∀ (r k : ℕ) (h : r + k = n), 2 ≤ r →
      ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ¬(endpointClusterSum r (jacobiCubeComplement (r + k) (fun i => Y t.toNNReal ω (Fin.cast h i)) ∘ Fin.revPerm) = 0 ∧
          ∀ j : Fin k,
            0 < (jacobiCubeComplement (r + k) (fun i => Y t.toNNReal ω (Fin.cast h i)) ∘ Fin.revPerm) (Fin.natAdd r j))) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y t.toNNReal ω) := by
  have hzeroall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => ae_all_iff.mpr fun h =>
    ae_all_iff.mpr fun hr => hzero r k h hr
  have honeall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => ae_all_iff.mpr fun h =>
    ae_all_iff.mpr fun hr => hone r k h hr
  filter_upwards [hYcube, hYorder, hinterior, hzeroall, honeall] with ω hcube horder hi hz ho
  have hzall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => ae_all_iff.mpr fun h =>
    ae_all_iff.mpr fun hr => hz r k h hr
  have hoall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => ae_all_iff.mpr fun h =>
    ae_all_iff.mpr fun hr => ho r k h hr
  filter_upwards [hi, hzall, hoall] with t hit hzt hot
  apply ordered_cube_injective_of_cluster_and_interior_exclusion n (Y t.toNNReal ω)
    (horder _) (hcube _) hzt hot
  intro i j hij hi0 hi1 heq
  exact hit i j hij.ne ⟨heq, hi0, hi1⟩

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_limit_collision_occupation_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1 / 2 : ℝ) ≤ θ)
    (X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ m, StronglyAdapted ℱ (X m))
    (hXc : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t => X m t ω))
    (hXcube : ∀ m, ∀ᵐ ω ∂P, ∀ t, X m t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXstrict : ∀ m, ∀ᵐ ω ∂P, ∀ t, StrictMono (X m t ω))
    (hWmart : ∀ m i, Martingale (fun t ω => W m t ω i) ℱ P)
    (hWH : ∀ m i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X m t ω i)) T ∧
      (fun ω => W m T ω i) =ᵐ[P]
        itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ m, ∀ᵐ ω ∂P, ∀ t i, X m t ω i = X m 0 ω i + W m t ω i +
      ∫ u in Ioc (0 : ℝ) (t : ℝ), jacobiItoDrift n a b θ (X m u.toNNReal ω) i)
    (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hYcube : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hYorder : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun m => X m t ω) atTop (𝓝 (Y t ω))) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y t.toNNReal ω) := by
  have hinterior := jacobi_source_limit_interior_collision_occupation_zero n B hB ℱ hBa hind a b θ hθ
    X W Y hXa hXc hXcube hXstrict hWmart hWH hEq hconv
  have hends (r k : ℕ) (h : r + k = n) (hr : 2 ≤ r) :
      (∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ¬(endpointClusterSum r (fun i => Y t.toNNReal ω (Fin.cast h i)) = 0 ∧
          ∀ j : Fin k, 0 < Y t.toNNReal ω (Fin.cast h (Fin.natAdd r j)))) ∧
      (∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ¬(endpointClusterSum r (jacobiCubeComplement (r + k) (fun i => Y t.toNNReal ω (Fin.cast h i)) ∘ Fin.revPerm) = 0 ∧
          ∀ j : Fin k,
            0 < (jacobiCubeComplement (r + k) (fun i => Y t.toNNReal ω (Fin.cast h i)) ∘ Fin.revPerm) (Fin.natAdd r j))) := by
    subst n
    have hmean := jacobi_source_limit_endpoint_weighted_occupation_zero r k hr a b θ ha hb hθ
      B hB ℱ hBa hind hcross hjoint X W Y hXa hXc hXcube hXstrict hWmart hWH hEq hYm hYc hYcube hconv
    constructor
    · have hz := endpoint_cluster_occupation_zero_of_expected_weights P r k Y hYm hYc
        (fun δ hδ T => (hmean δ hδ T).1)
      filter_upwards [hz] with ω hω
      filter_upwards [hω] with t ht
      simpa only [Fin.cast_refl, Equiv.coe_refl, Function.comp_id, id_eq] using ht (Equiv.refl _)
    · have hz := endpoint_cluster_occupation_zero_of_expected_weights P r k
        (fun t ω => jacobiCubeComplement (r + k) (Y t ω))
        (fun t => (jacobiCubeComplement_contDiff (r + k)).continuous.comp_aestronglyMeasurable (hYm t))
        (hYc.mono fun _ hc => (jacobiCubeComplement_contDiff (r + k)).continuous.comp hc)
        (fun δ hδ T => (hmean δ hδ T).2)
      filter_upwards [hz] with ω hω
      filter_upwards [hω] with t ht
      simpa only [Fin.cast_refl, id_eq] using ht Fin.revPerm
  exact jacobi_collision_occupation_zero_of_endpoint_and_interior P n Y hYcube hYorder hinterior
    (fun r k h hr => (hends r k h hr).1) (fun r k h hr => (hends r k h hr).2)

end LaguerreGeneral.Internal
