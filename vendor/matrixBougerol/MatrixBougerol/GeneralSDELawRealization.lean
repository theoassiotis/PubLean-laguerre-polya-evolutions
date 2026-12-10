module

public import MatrixBougerol.GeneralL2PicardSDE
public import MatrixBougerol.PicardLawTransportCanonical

/-! A closed deterministic-start SDE producer retaining its actual Picard
sequence, its canonical recursion, and the literal global-limit solution.
This supplies the missing producer/consumer link for cross-model law proofs;
no solution, law, or convergence premise is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.GeneralL2PicardSequence
open MatrixBougerol.GeneralL2PicardLimit MatrixBougerol.GeneralL2PicardCoefficientLimit

namespace MatrixBougerol.GeneralSDELawRealization

/-- Construct the actual deterministic-start Picard realization and its
canonical SDE solution, retaining their common probability model and driver. -/
theorem exists_general_sde_picard_realization
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun z => b z i))
    (hσL : ∀ i u, LipschitzWith Lσ (fun z => σ z i u))
    (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ) * (1 + ‖z‖))
    (hσ : ∀ z i u, ‖σ z i u‖ ≤ (Cσ : ℝ) * (1 + ‖z‖))
    (x₀ : Fin n → ℝ) :
    ∃ Xk : ℕ → ℝ≥0 → Ω → Fin n → ℝ,
    ∃ hXka : ∀ k, StronglyAdapted ℱ (Xk k),
    ∃ hXkc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => Xk k t ω),
      Xk 0 = (fun _ _ => x₀) ∧
      (∀ᵐ ω ∂P, ∀ k T i, Xk (k + 1) T ω i = x₀ i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Xk k r.toNNReal ω) i) +
          ∑ u, continuousLocalIto (hB u) ℱ (hBa u) (hind u)
            (fun t ω => σ (Xk k t ω) i u)
            (fun t => (hσL i u).continuous.comp_stronglyMeasurable (hXka k t))
            ((hXkc k).mono fun _ h => (hσL i u).continuous.comp h) T ω) ∧
      let X := vectorPicardGlobalLimit Xk
      ∃ hXa : StronglyAdapted ℱ X,
      ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
        (X 0 =ᵐ[P] fun _ => x₀) ∧
        (∀ᵐ ω ∂P, ∀ T i, X T ω i - X 0 ω i -
          (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) =
          ∑ u, continuousLocalIto (hB u) ℱ (hBa u) (hind u)
            (fun t ω => σ (X t ω) i u)
            (fun t => (hσL i u).continuous.comp_stronglyMeasurable (hXa t))
            (hXc.mono fun _ h => (hσL i u).continuous.comp h) T ω) := by
  classical
  let ξ : Ω → Fin n → ℝ := fun _ => x₀
  have hξa : StronglyMeasurable[ℱ 0] ξ := stronglyMeasurable_const
  have hξ2 : MemLp ξ 2 P := memLp_const x₀
  obtain ⟨Xk, Ik, hXk0, hstate, hnoise, hrec, hgeo⟩ :=
    exists_general_picard_sequence_geometric n m B hB ℱ hBa hind
      b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ hξa hξ2
  let X := vectorPicardGlobalLimit Xk
  obtain ⟨hXa, hXc, hX2, hX0, _, hL2⟩ := general_picard_global_limit_spec n m B
    (fun u => (hB u).toIsPreBrownianReal) ℱ hBa hind b σ Lb Lσ hbL hσL ξ hξ2 Xk Ik hXk0
    (fun k => (hstate k).1) (fun k => (hstate k).2.1) (fun k t => (hstate k).2.2.1 t)
    (fun k => (hstate k).2.2.2) (fun k i u => (hnoise k i u).2.1)
    (fun k i u => (hnoise k i u).2.2.1) (fun k i u t => (hnoise k i u).2.2.2.1 t)
    (fun k i u t => (hnoise k i u).2.2.2.2 t) hrec hgeo
  have hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C := by
    intro T
    obtain ⟨C, hC, _, hc⟩ := hL2 T
    refine ⟨2 * (∑ i : Fin n, ∫ ω, ξ ω i ^ 2 ∂P) + 2 * n * C, ?_, hc⟩
    exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
      (by positivity)
  have htail : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ k i t, t ≤ T →
      (∫ ω, (Xk k t ω i - X t ω i) ^ 2 ∂P) ≤ C * (1 / 4 : ℝ) ^ k := by
    intro T
    obtain ⟨C, hC, hc, _⟩ := hL2 T
    exact ⟨C, hC, fun k i t ht => (hc i t ht).2 k⟩
  have hconv (i T) : Tendsto (fun k => ∫ ω, (Xk k T ω i - X T ω i) ^ 2 ∂P) atTop (𝓝 0) := by
    obtain ⟨_, _, hc, _⟩ := hL2 T
    exact (hc i T le_rfl).1
  obtain ⟨J, hJ, hJcan, hIconv⟩ := exists_canonical_coefficient_limit n m B hB ℱ hBa hind
    σ Lσ Cσ hσL hσ Xk X (fun k => (hstate k).1) (fun k => (hstate k).2.1)
    (fun k t => (hstate k).2.2.1 t) hXa hXc hX2 hcap htail Ik
    (fun k i u T => (hnoise k i u).2.2.2.2 T)
  let D := fun i => adaptedTimePrimitive (fun t ω => b (X t ω) i)
  have hDc i : ∀ᵐ ω ∂P, Continuous (fun t => D i t ω) :=
    (adaptedTimePrimitive_spec P _ (hXc.mono fun _ h => (hbL i).continuous.comp h)).2
  have hDi i : ∀ᵐ ω ∂P, ∀ T, D i T ω = ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i :=
    (adaptedTimePrimitive_spec P _ (hXc.mono fun _ h => (hbL i).continuous.comp h)).1
  have hD2 i T : MemLp (D i T) 2 P := drift_primitive_memLp n ℱ (fun z => b z i)
    (hbL i).continuous Cb (fun z => hb z i) X hXa hXc hX2 hcap T
  let R := fun i T ω => ξ ω i + D i T ω + ∑ u, J i u T ω
  have hR2 i T : MemLp (R i T) 2 P :=
    ((hξ2.eval i).add (hD2 i T)).add (memLp_finsetSum _ fun u _ => (hJ i u).2.2.2.1 T)
  have hRc i : ∀ᵐ ω ∂P, Continuous (fun T => R i T ω) := by
    filter_upwards [hDc i, ae_all_iff.mpr fun u => (hJ i u).2.2.1] with ω hd hj
    exact (continuous_const.add hd).add (continuous_finsetSum _ fun u _ => hj u)
  have heq (i : Fin n) (T : ℝ≥0) : (fun ω => X T ω i) =ᵐ[P] R i T := by
    let F := fun k ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      b (Xk k r.toNNReal ω) i - b (X r.toNNReal ω) i
    have hF := drift_difference_L2_tendsto n ℱ (fun z => b z i) Lb (hbL i) Xk X
      (fun k => (hstate k).1) (fun k => (hstate k).2.1) (fun k t => (hstate k).2.2.1 t)
      hXa hXc hX2 htail T
    have hD2' k u : MemLp (fun ω => Ik k i u T ω - J i u T ω) 2 P :=
      ((hnoise k i u).2.2.2.1 T).sub ((hJ i u).2.2.2.1 T)
    have hp k : ∀ᵐ ω ∂P, Xk (k + 1) T ω i - R i T ω =
        F k ω + ∑ u, (Ik k i u T ω - J i u T ω) := by
      filter_upwards [hrec, hDi i, (hstate k).2.1, hXc] with ω hr hd hxk hx
      have hiK : IntegrableOn (fun r : ℝ => b (Xk k r.toNNReal ω) i) (Ioc (0 : ℝ) (T : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
          ((((hbL i).continuous.comp hxk).comp continuous_real_toNNReal).intervalIntegrable 0 T)
      have hiX : IntegrableOn (fun r : ℝ => b (X r.toNNReal ω) i) (Ioc (0 : ℝ) (T : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
          ((((hbL i).continuous.comp hx).comp continuous_real_toNNReal).intervalIntegrable 0 T)
      rw [hr k T i]
      dsimp only [R, F]
      rw [hd T, integral_sub hiK hiX, Finset.sum_sub_distrib]
      ring
    have hbound k : (∫ ω, (Xk (k + 1) T ω i - R i T ω) ^ 2 ∂P) ≤
        2 * (∫ ω, F k ω ^ 2 ∂P) +
          2 * (m : ℝ) * ∑ u, ∫ ω, (Ik k i u T ω - J i u T ω) ^ 2 ∂P := by
      calc
        _ = ∫ ω, (F k ω + ∑ u, (Ik k i u T ω - J i u T ω)) ^ 2 ∂P :=
          integral_congr_ae ((hp k).mono fun _ h => congrArg (fun z : ℝ => z ^ 2) h)
        _ ≤ ∫ ω, 2 * F k ω ^ 2 + 2 * (m : ℝ) * ∑ u, (Ik k i u T ω - J i u T ω) ^ 2 ∂P := by
          apply integral_mono ((hF.1 k).add (memLp_finsetSum _ fun u _ => hD2' k u)).integrable_sq
            (((hF.1 k).integrable_sq.const_mul 2).add
              ((integrable_finsetSum _ fun u _ => (hD2' k u).integrable_sq).const_mul _))
          intro ω
          change (F k ω + ∑ u, (Ik k i u T ω - J i u T ω)) ^ 2 ≤
            2 * F k ω ^ 2 + 2 * (m : ℝ) * ∑ u, (Ik k i u T ω - J i u T ω) ^ 2
          have hcs : (∑ u, (Ik k i u T ω - J i u T ω)) ^ 2 ≤
              (m : ℝ) * ∑ u, (Ik k i u T ω - J i u T ω) ^ 2 := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
              (fun _ => (1 : ℝ)) (fun u => Ik k i u T ω - J i u T ω)
          nlinarith only [hcs, sq_nonneg (F k ω - ∑ u, (Ik k i u T ω - J i u T ω))]
        _ = _ := by
          rw [integral_add ((hF.1 k).integrable_sq.const_mul 2)
            ((integrable_finsetSum _ fun u _ => (hD2' k u).integrable_sq).const_mul _),
            integral_const_mul, integral_const_mul, integral_finsetSum _ (fun u _ => (hD2' k u).integrable_sq)]
    have hrhs : Tendsto (fun k => 2 * (∫ ω, F k ω ^ 2 ∂P) +
        2 * (m : ℝ) * ∑ u, ∫ ω, (Ik k i u T ω - J i u T ω) ^ 2 ∂P) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero, mul_zero, add_zero] using (hF.2.const_mul 2).add
        ((tendsto_finsetSum Finset.univ fun u _ => hIconv i u T).const_mul (2 * (m : ℝ)))
    have hRlim := squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) hbound hrhs
    have hpR := real_tendstoInMeasure_of_mean_square_tendsto
      (fun k ω => Xk (k + 1) T ω i) (R i T)
      (fun k => (((hstate (k + 1)).2.2.1 T).eval i).sub (hR2 i T)) hRlim
    have hpX := (real_tendstoInMeasure_of_mean_square_tendsto
      (fun k ω => Xk k T ω i) (fun ω => X T ω i)
      (fun k => (((hstate k).2.2.1 T).eval i).sub ((hX2 T).eval i)) (hconv i T)).comp
        (Filter.tendsto_add_atTop_nat 1)
    exact tendstoInMeasure_ae_unique hpX hpR
  have hcommon i := continuous_process_indistinguishable (fun t ω => X t ω i) (R i)
    (hXc.mono fun _ h => (continuous_apply i).comp h) (hRc i) (heq i)
  have hXka k : StronglyAdapted ℱ (Xk k) := (hstate k).1
  have hXkc k : ∀ᵐ ω ∂P, Continuous (fun t => Xk k t ω) := (hstate k).2.1
  have hcanonical := PicardLawTransportCanonical.picard_recursion_canonical n m B hB ℱ hBa hind
    b σ (fun i u => (hσL i u).continuous) x₀ Xk Ik hXka hXkc
    (fun k i u => (hnoise k i u).2.2.1)
    (fun k i u T => (hnoise k i u).2.2.2.2 T) hrec
  refine ⟨Xk, hXka, hXkc, hXk0, hcanonical, hXa, hXc, hX0, ?_⟩
  filter_upwards [ae_all_iff.mpr hcommon, hX0, ae_all_iff.mpr hDi] with ω hr hzero hd
  intro T i
  change X T ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) = _
  have hz : X 0 ω i = ξ ω i := congrFun hzero i
  calc
    _ = ∑ u, J i u T ω := by
      rw [hr i T, hz]
      dsimp only [R]
      rw [hd i T]
      ring
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [hJcan i u]


end MatrixBougerol.GeneralSDELawRealization
