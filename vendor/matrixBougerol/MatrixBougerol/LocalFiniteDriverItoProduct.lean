module

public import MatrixBougerol.LocalFiniteDriverItoSums
public import MatrixBougerol.FiniteDriverItoProduct










@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

namespace MatrixBougerol.LocalFiniteDriverItoProduct

open LaguerreGeneral.Internal LocalFiniteDriverItoSums FiniteDriverStateCovariation
open MatrixBougerol.FiniteDriverItoProduct

/-- Shared-driver Itô product rule for arbitrary continuous adapted states,
with actual canonical local integrals and one all-time probability-one event. -/
theorem local_finite_driver_product_ito
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X Y a b : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (K H : ι → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ j, StronglyAdapted ℱ (K j)) (hHa : ∀ j, StronglyAdapted ℱ (H j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hHc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => H j t ω))
    (CK CH : ι → ℝ≥0)
    (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (CK j : ℝ))
    (hHb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖H j t ω‖ ≤ (CH j : ℝ))
    (I J : ι → ℝ≥0 → Ω → ℝ)
    (hI : ∀ j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K j) S ∧
        I j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (hJ : ∀ j S, ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (H j) S ∧
        J j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, I j S ω)
    (hYJ : ∀ S, (fun ω => Y S ω - Y 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, J j S ω) :
    ∀ᵐ ω ∂P, ∀ T, X T ω * Y T ω - X 0 ω * Y 0 ω =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), X r.toNNReal ω * b r.toNNReal ω +
        Y r.toNNReal ω * a r.toNNReal ω + ∑ j, K j r.toNNReal ω * H j r.toNNReal ω) +
        (∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) X (H j) hXa (hHa j) hXc (hHc j) T ω) +
        ∑ j, weightedLocalIto (hB j) ℱ (hBa j) (hind j) Y (K j) hYa (hKa j) hYc (hKc j) T ω := by
  classical
  let P₁ := fun j => weightedLocalIto (hB j) ℱ (hBa j) (hind j) X (H j) hXa (hHa j) hXc (hHc j)
  let Q₁ := fun j => weightedLocalIto (hB j) ℱ (hBa j) (hind j) Y (K j) hYa (hKa j) hYc (hKc j)
  have hP₁c (j) : ∀ᵐ ω ∂P, Continuous (fun t => P₁ j t ω) :=
    weightedLocalIto_continuous (hB j) ℱ (hBa j) (hind j) X (H j) hXa (hHa j) hXc (hHc j)
  have hQ₁c (j) : ∀ᵐ ω ∂P, Continuous (fun t => Q₁ j t ω) :=
    weightedLocalIto_continuous (hB j) ℱ (hBa j) (hind j) Y (K j) hYa (hKa j) hYc (hKc j)
  let D : ℝ≥0 → Ω → ℝ := fun t ω => ∫ r in Ioc (0 : ℝ) (t : ℝ),
    X r.toNNReal ω * b r.toNNReal ω + Y r.toNNReal ω * a r.toNNReal ω +
      ∑ j, K j r.toNNReal ω * H j r.toNNReal ω
  let F : ℝ≥0 → Ω → ℝ := fun t ω => X t ω * Y t ω - X 0 ω * Y 0 ω
  let G : ℝ≥0 → Ω → ℝ := fun t ω => D t ω + (∑ j, P₁ j t ω) + ∑ j, Q₁ j t ω
  have hDcont : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [ha, hb, hXc, hYc, ae_all_iff.mpr hKc, ae_all_iff.mpr hHc]
      with ω haω hbω hx hy hk hh
    apply timeIntegralPrimitive_continuous
    intro u v
    have h₁ := (hbω u v).continuousOn_mul (hx.comp continuous_real_toNNReal).continuousOn
    have h₂ := (haω u v).continuousOn_mul (hy.comp continuous_real_toNNReal).continuousOn
    have hc : Continuous (fun r : ℝ => ∑ j, K j r.toNNReal ω * H j r.toNNReal ω) :=
      continuous_finsetSum _ fun j _ =>
        ((hk j).comp continuous_real_toNNReal).mul ((hh j).comp continuous_real_toNNReal)
    exact (h₁.add h₂).add (hc.intervalIntegrable u v)
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact (hx.mul hy).sub continuous_const
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    filter_upwards [hDcont, ae_all_iff.mpr hP₁c, ae_all_iff.mpr hQ₁c] with ω hd hp hq
    exact (hd.add (continuous_finsetSum _ fun j _ => hp j)).add
      (continuous_finsetSum _ fun j _ => hq j)
  have hfixed (T : ℝ≥0) : F T =ᵐ[P] G T := by
    let S₁ := fun n ω => ∑ k ∈ Finset.range (n + 1), X (uniformItoTime T n k) ω *
      (Y (uniformItoTime T n (k + 1)) ω - Y (uniformItoTime T n k) ω)
    let S₂ := fun n ω => ∑ k ∈ Finset.range (n + 1), Y (uniformItoTime T n k) ω *
      (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)
    let Q := fun n ω => ∑ k ∈ Finset.range (n + 1),
      (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω) *
        (Y (uniformItoTime T n (k + 1)) ω - Y (uniformItoTime T n k) ω)
    have hS₁ := local_finite_driver_weighted_state_sum_tendstoInMeasure B hB ℱ hBa hind
      Y b X hYa hb hXa hXc H hHa hHc CH hHb J hJ hYJ T
    have hS₂ := local_finite_driver_weighted_state_sum_tendstoInMeasure B hB ℱ hBa hind
      X a Y hXa ha hYa hYc K hKa hKc CK hKb I hI hXI T
    have hQ := bounded_finite_driver_state_covariation_tendstoInMeasure hB ℱ hBa hind
      hcross hjoint K H hKa hHa hKc hHc CK CH hKb hHb I J hI hJ X Y a b
      hXa hYa ha hb hXI hYJ T
    obtain ⟨φ, hφ, hS₁a⟩ := hS₁.exists_seq_tendsto_ae
    obtain ⟨ψ, hψ, hS₂a⟩ := (hS₂.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨χ, hχ, hQa⟩ := (hQ.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
    let ns := (φ ∘ ψ) ∘ χ
    filter_upwards [hS₁a, hS₂a, hQa, ha, hb, hXc, hYc,
      ae_all_iff.mpr hKc, ae_all_iff.mpr hHc] with ω hs₁ hs₂ hq haω hbω hx hy hk hh
    have hs₁' := hs₁.comp (hψ.comp hχ).tendsto_atTop
    have hs₂' := hs₂.comp hχ.tendsto_atTop
    have hlim := (hs₁'.add hs₂').add hq
    have heq (n) : F T ω = S₁ n ω + S₂ n ω + Q n ω := by
      have he := finite_product_mesh_identity (fun k => X (uniformItoTime T n k) ω)
        (fun k => Y (uniformItoTime T n k) ω) (n + 1)
      simpa only [uniformItoTime_last, uniformItoTime_zero] using he
    have hconst := hlim.congr' (Filter.Eventually.of_forall fun n => (heq (ns n)).symm)
    have hid := tendsto_nhds_unique tendsto_const_nhds hconst
    have hi₁ : IntegrableOn (fun r : ℝ => X r.toNNReal ω * b r.toNNReal ω)
        (Ioc (0 : ℝ) (T : ℝ)) :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg |>.mp
        ((hbω 0 T).continuousOn_mul (hx.comp continuous_real_toNNReal).continuousOn)
    have hi₂ : IntegrableOn (fun r : ℝ => Y r.toNNReal ω * a r.toNNReal ω)
        (Ioc (0 : ℝ) (T : ℝ)) :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg |>.mp
        ((haω 0 T).continuousOn_mul (hy.comp continuous_real_toNNReal).continuousOn)
    have hc : Continuous (fun r : ℝ => ∑ j, K j r.toNNReal ω * H j r.toNNReal ω) :=
      continuous_finsetSum _ fun j _ =>
        ((hk j).comp continuous_real_toNNReal).mul ((hh j).comp continuous_real_toNNReal)
    have hi₃ : IntegrableOn (fun r : ℝ => ∑ j, K j r.toNNReal ω * H j r.toNNReal ω)
        (Ioc (0 : ℝ) (T : ℝ)) :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg |>.mp (hc.intervalIntegrable 0 T)
    change F T ω = D T ω + (∑ j, P₁ j T ω) + ∑ j, Q₁ j T ω
    dsimp only [D]
    have hsplit₁ := integral_add (hi₁.add hi₂) hi₃
    have hsplit₂ := integral_add hi₁ hi₂
    simp only [Pi.add_apply] at hsplit₁ hsplit₂
    rw [hsplit₁, hsplit₂]
    linarith only [hid]
  have hall := continuous_process_indistinguishable F G hFc hGc hfixed
  exact hall

end MatrixBougerol.LocalFiniteDriverItoProduct
