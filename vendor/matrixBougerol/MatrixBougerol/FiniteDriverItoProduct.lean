module

public import MatrixBougerol.FiniteDriverItoSums
public import MatrixBougerol.FiniteDriverStateCovariation
public import LaguerreEvolution.Internal.ContinuousBoundedBrownianItoFormula
import Mathlib.Tactic.Ring












@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

namespace MatrixBougerol.FiniteDriverItoProduct

open LaguerreGeneral.Internal FiniteDriverItoSums FiniteDriverStateCovariation

theorem finite_product_mesh_identity {R : Type*} [CommRing R]
    (x y : ℕ → R) (N : ℕ) :
    x N * y N - x 0 * y 0 =
      (∑ k ∈ Finset.range N, x k * (y (k + 1) - y k)) +
        (∑ k ∈ Finset.range N, y k * (x (k + 1) - x k)) +
          ∑ k ∈ Finset.range N, (x (k + 1) - x k) * (y (k + 1) - y k) := by
  rw [← Finset.sum_range_sub (fun k => x k * y k),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- A genuine shared-driver product rule for bounded scalar states and
coefficients, with the two transformed martingale families constructed. -/
theorem bounded_finite_driver_product_ito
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
    (CX CY : ℝ≥0) (CK CH : ι → ℝ≥0)
    (hXb : ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ≤ (CX : ℝ))
    (hYb : ∀ᵐ ω ∂P, ∀ t, ‖Y t ω‖ ≤ (CY : ℝ))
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
    ∃ P₁ Q₁ : ι → ℝ≥0 → Ω → ℝ,
      (∀ j, StronglyAdapted ℱ (P₁ j) ∧ Martingale (P₁ j) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => P₁ j t ω)) ∧ (∀ t, MemLp (P₁ j t) 2 P) ∧
          ∀ T, ∃ G : predictableL2Closure ℱ P,
            (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (fun t ω => X t ω * H j t ω) T ∧
                P₁ j T =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G) ∧
      (∀ j, StronglyAdapted ℱ (Q₁ j) ∧ Martingale (Q₁ j) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => Q₁ j t ω)) ∧ (∀ t, MemLp (Q₁ j t) 2 P) ∧
          ∀ T, ∃ G : predictableL2Closure ℱ P,
            (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (fun t ω => Y t ω * K j t ω) T ∧
                Q₁ j T =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G) ∧
      ∀ᵐ ω ∂P, ∀ T, X T ω * Y T ω - X 0 ω * Y 0 ω =
        (∫ r in Ioc (0 : ℝ) (T : ℝ), X r.toNNReal ω * b r.toNNReal ω +
          Y r.toNNReal ω * a r.toNNReal ω + ∑ j, K j r.toNNReal ω * H j r.toNNReal ω) +
          (∑ j, P₁ j T ω) + ∑ j, Q₁ j T ω := by
  classical
  have hPa (j) : StronglyAdapted ℱ (fun t ω => X t ω * H j t ω) :=
    fun t => (hXa t).mul (hHa j t)
  have hQa (j) : StronglyAdapted ℱ (fun t ω => Y t ω * K j t ω) :=
    fun t => (hYa t).mul (hKa j t)
  have hPc (j) : ∀ᵐ ω ∂P, Continuous (fun t => X t ω * H j t ω) := by
    filter_upwards [hXc, hHc j] with ω hx hh
    exact hx.mul hh
  have hQc (j) : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω * K j t ω) := by
    filter_upwards [hYc, hKc j] with ω hy hk
    exact hy.mul hk
  have hPb (j) : ∀ᵐ ω ∂P, ∀ t, ‖X t ω * H j t ω‖ ≤ ((CX * CH j : ℝ≥0) : ℝ) := by
    filter_upwards [hXb, hHb j] with ω hx hh
    intro t
    simpa only [norm_mul, NNReal.coe_mul] using
      mul_le_mul (hx t) (hh t) (norm_nonneg _) CX.coe_nonneg
  have hQb (j) : ∀ᵐ ω ∂P, ∀ t, ‖Y t ω * K j t ω‖ ≤ ((CY * CK j : ℝ≥0) : ℝ) := by
    filter_upwards [hYb, hKb j] with ω hy hk
    intro t
    simpa only [norm_mul, NNReal.coe_mul] using
      mul_le_mul (hy t) (hk t) (norm_nonneg _) CY.coe_nonneg
  have hexP (j) := exists_global_bounded_ito_terminal (hB j) ℱ (hBa j) (hind j)
    (fun t ω => X t ω * H j t ω) (hPa j) (hPc j) (CX * CH j) (hPb j)
  have hexQ (j) := exists_global_bounded_ito_terminal (hB j) ℱ (hBa j) (hind j)
    (fun t ω => Y t ω * K j t ω) (hQa j) (hQc j) (CY * CK j) (hQb j)
  choose P₁ hP₁a hP₁m hP₁c hP₁2 hP₁I using hexP
  choose Q₁ hQ₁a hQ₁m hQ₁c hQ₁2 hQ₁I using hexQ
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
    have hS₁ := bounded_finite_driver_weighted_state_sum_tendstoInMeasure B
      (fun j => (hB j).toIsPreBrownianReal) ℱ hBa hind Y b X hYa hb hXa hXc
      H hHa hHc CX CH hXb hHb J P₁ hJ hP₁I hYJ T
    have hS₂ := bounded_finite_driver_weighted_state_sum_tendstoInMeasure B
      (fun j => (hB j).toIsPreBrownianReal) ℱ hBa hind X a Y hXa ha hYa hYc
      K hKa hKc CY CK hYb hKb I Q₁ hI hQ₁I hXI T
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
  exact ⟨P₁, Q₁, fun j => ⟨hP₁a j, hP₁m j, hP₁c j, hP₁2 j, hP₁I j⟩,
    fun j => ⟨hQ₁a j, hQ₁m j, hQ₁c j, hQ₁2 j, hQ₁I j⟩, hall⟩

end MatrixBougerol.FiniteDriverItoProduct
