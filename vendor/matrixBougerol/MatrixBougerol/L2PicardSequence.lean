module

public import MatrixBougerol.L2PicardMomentProfile

/-!
Actual global-in-time Picard iterates for finite-driver continuous linear-growth
coefficients. Each successor and each own-driver integral is constructed.
The explicit moment envelope depends on the iteration number; convergence of
the iterates and existence of an SDE solution are not asserted here.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.L2FiniteDriverPicardStep
open MatrixBougerol.L2PicardMomentProfile

namespace MatrixBougerol.L2PicardSequence

/-- A deterministic finite-horizon moment envelope for actual Picard iterates. -/
noncomputable def picardMomentEnvelope (E : ℝ≥0) (n m : ℕ) (Cb Cσ : ℝ≥0) :
    ℕ → ℝ≥0 → ℝ≥0
  | 0, _ => E
  | k + 1, T => 2 * E + 8 * n * (Cb ^ 2 * T ^ 2 + (m : ℝ≥0) ^ 2 * Cσ ^ 2 * T) *
      (1 + picardMomentEnvelope E n m Cb Cσ k T)

lemma picardMomentEnvelope_monotone (E : ℝ≥0) (n m : ℕ) (Cb Cσ : ℝ≥0) (k : ℕ) :
    Monotone (picardMomentEnvelope E n m Cb Cσ k) := by
  induction k with
  | zero => exact fun _ _ _ => le_rfl
  | succ k ih =>
      intro s t hst
      simp only [picardMomentEnvelope]
      gcongr
      exact ih hst

/-- Every Picard iterate and its continuous square-integrable Brownian integral
family exists. All moment and integral properties below are produced. -/
theorem exists_linearGrowth_finite_driver_picard_sequence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hbc : ∀ i, Continuous (fun z => b z i))
    (hσc : ∀ i u, Continuous (fun z => σ z i u)) (Cb Cσ : ℝ≥0)
    (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ) * (1 + ‖z‖))
    (hσ : ∀ z i u, ‖σ z i u‖ ≤ (Cσ : ℝ) * (1 + ‖z‖))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P) :
    let E := Real.toNNReal (∑ i : Fin n, ∫ ω, ξ ω i ^ 2 ∂P)
    ∃ X : ℕ → ℝ≥0 → Ω → Fin n → ℝ,
    ∃ I : ℕ → Fin n → Fin m → ℝ≥0 → Ω → ℝ,
      X 0 = (fun _ => ξ) ∧
      (∀ k, StronglyAdapted ℱ (X k) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧
        (∀ t, MemLp (X k t) 2 P) ∧ (X k 0 =ᵐ[P] ξ) ∧
        ∀ T s, s ≤ T → (∫ ω, ‖X k s ω‖ ^ 2 ∂P) ≤
          (picardMomentEnvelope E n m Cb Cσ k T : ℝ)) ∧
      (∀ k i u, StronglyAdapted ℱ (I k i u) ∧ Martingale (I k i u) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I k i u t ω)) ∧
        (∀ t, MemLp (I k i u t) 2 P) ∧
        (∀ T, ∃ G : predictableL2Closure ℱ P,
          (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => σ (X k t ω) i u) T ∧
          I k i u T =ᵐ[P] itoTerminalIsometry (hB u).toIsPreBrownianReal ℱ (hBa u) (hind u) G) ∧
        ∀ T, (∫ ω, I k i u T ω ^ 2 ∂P) ≤ 2 * (Cσ : ℝ) ^ 2 *
          (1 + (picardMomentEnvelope E n m Cb Cσ k T : ℝ)) * T) ∧
      (∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) +
          ∑ u : Fin m, I k i u T ω) ∧
      ∀ k i T, (∫ ω, (X (k + 1) T ω i - ξ ω i) ^ 2 ∂P) ≤
        4 * (Cb : ℝ) ^ 2 * (1 + (picardMomentEnvelope E n m Cb Cσ k T : ℝ)) * (T : ℝ) ^ 2 +
        4 * (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2 *
          (1 + (picardMomentEnvelope E n m Cb Cσ k T : ℝ)) * T := by
  classical
  dsimp only
  let E : ℝ≥0 := Real.toNNReal (∑ i : Fin n, ∫ ω, ξ ω i ^ 2 ∂P)
  have hE : (E : ℝ) = ∑ i : Fin n, ∫ ω, ξ ω i ^ 2 ∂P := by
    exact Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _)
  have hξcap : (∫ ω, ‖ξ ω‖ ^ 2 ∂P) ≤ (E : ℝ) := by
    rw [hE, ← integral_finsetSum _ (fun i _ => (hξ2.eval i).integrable_sq)]
    exact integral_mono hξ2.norm.integrable_sq
      (integrable_finsetSum _ fun i _ => (hξ2.eval i).integrable_sq)
      (fun ω => finite_pi_norm_sq_le_sum_sq n (ξ ω))
  let A := picardMomentEnvelope E n m Cb Cσ
  let S := fun k => {Y : ℝ≥0 → Ω → Fin n → ℝ //
    StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ t, MemLp (Y t) 2 P) ∧ (Y 0 =ᵐ[P] ξ) ∧
      ∀ T s, s ≤ T → (∫ ω, ‖Y s ω‖ ^ 2 ∂P) ≤ (A k T : ℝ)}
  let y0 : S 0 := ⟨fun _ => ξ,
    (fun t => hξa.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le))),
    Eventually.of_forall fun _ => continuous_const, (fun _ => hξ2),
    Filter.EventuallyEq.rfl, fun _ _ _ => hξcap⟩
  have hex (k : ℕ) (Y : S k) : ∃ Z : S (k + 1),
      ∃ J : Fin n → Fin m → ℝ≥0 → Ω → ℝ,
        (∀ i u, StronglyAdapted ℱ (J i u) ∧ Martingale (J i u) ℱ P ∧
          (∀ᵐ ω ∂P, Continuous (fun t => J i u t ω)) ∧
          (∀ t, MemLp (J i u t) 2 P) ∧
          (∀ T, ∃ G : predictableL2Closure ℱ P,
            (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
              horizonIntegrand (fun t ω => σ (Y.val t ω) i u) T ∧
            J i u T =ᵐ[P] itoTerminalIsometry (hB u).toIsPreBrownianReal ℱ (hBa u) (hind u) G) ∧
          ∀ T, (∫ ω, J i u T ω ^ 2 ∂P) ≤
            2 * (Cσ : ℝ) ^ 2 * (1 + (A k T : ℝ)) * T) ∧
        (∀ᵐ ω ∂P, ∀ T i, Z.val T ω i = ξ ω i +
          (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y.val r.toNNReal ω) i) +
            ∑ u : Fin m, J i u T ω) ∧
        ∀ i T, (∫ ω, (Z.val T ω i - ξ ω i) ^ 2 ∂P) ≤
          4 * (Cb : ℝ) ^ 2 * (1 + (A k T : ℝ)) * (T : ℝ) ^ 2 +
          4 * (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2 * (1 + (A k T : ℝ)) * T := by
    obtain ⟨Z, J, hZa, hZc, hZ2, hZ0, hJ, hrec, hcap⟩ :=
      exists_linearGrowth_finite_driver_picard_step n m B hB ℱ hBa hind
        b σ hbc hσc Cb Cσ hb hσ ξ hξa hξ2 Y.val
        Y.property.1 Y.property.2.1 Y.property.2.2.1 (A k) Y.property.2.2.2.2
    have hZcap (T s : ℝ≥0) (hs : s ≤ T) : (∫ ω, ‖Z s ω‖ ^ 2 ∂P) ≤ (A (k + 1) T : ℝ) := by
      have hbound := norm_moment_le_of_centered_cap n ξ (Z s) hξ2 (hZ2 s) _ (fun i => hcap i s)
      have hA : (A k s : ℝ) ≤ A k T := picardMomentEnvelope_monotone E n m Cb Cσ k hs
      have hs' : (s : ℝ) ≤ T := hs
      calc
        _ ≤ 2 * (∑ i : Fin n, ∫ ω, ξ ω i ^ 2 ∂P) + 2 * (n : ℝ) *
            (4 * (Cb : ℝ) ^ 2 * (1 + (A k s : ℝ)) * (s : ℝ) ^ 2 +
              4 * (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2 * (1 + (A k s : ℝ)) * s) := hbound
        _ = 2 * (E : ℝ) + 8 * (n : ℝ) *
            ((Cb : ℝ) ^ 2 * (s : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2 * s) *
              (1 + (A k s : ℝ)) := by rw [hE]; ring
        _ ≤ 2 * (E : ℝ) + 8 * (n : ℝ) *
            ((Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2 * T) *
              (1 + (A k T : ℝ)) := by gcongr
        _ = (A (k + 1) T : ℝ) := by
          simp only [A, picardMomentEnvelope, NNReal.coe_add, NNReal.coe_mul,
            NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_one]
    exact ⟨⟨Z, hZa, hZc, hZ2, hZ0, hZcap⟩, J, hJ, hrec, hcap⟩
  choose next J hJ hrec hcap using hex
  let seq : (k : ℕ) → S k := Nat.rec y0 (fun k Y => next k Y)
  let X := fun k => (seq k).val
  let I := fun k => J k (seq k)
  have hnext (k : ℕ) : X (k + 1) = (next k (seq k)).val := rfl
  have hstep (k) : ∀ᵐ ω ∂P, ∀ T i, X (k + 1) T ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) +
        ∑ u : Fin m, I k i u T ω := by
    simpa only [hnext, X, I] using hrec k (seq k)
  refine ⟨X, I, rfl, (fun k => (seq k).property), ?_, ae_all_iff.mpr hstep, ?_⟩
  · exact fun k => hJ k (seq k)
  · intro k i T
    simpa only [hnext, X] using hcap k (seq k) i T

end MatrixBougerol.L2PicardSequence
