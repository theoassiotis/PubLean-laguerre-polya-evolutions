module

public import LaguerreEvolution.Internal.PositiveThresholdSequence
public import LaguerreEvolution.Internal.RegularizedLaguerreNonnegativeSDE
public import LaguerreEvolution.Internal.RegularizedLaguerreUniformNoiseEnergy
public import LaguerreEvolution.Internal.SDEPairExpectationEnvelope
import Mathlib.Tactic

/-! A fast family of actual regularized Laguerre SDEs. All expectation and
time-interchange conditions used in the stability estimates are produced from
the original common-initial SDEs and their actual martingales. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_fast_regularized_laguerre_family
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (d θ R δ : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hR : 0 ≤ R) (hδ : 0 < δ)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ2 : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (hξnonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ ξ ω i) :
    ∃ (ε : ℕ → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ),
      (∀ k, 0 < ε k ∧ ε k ≤ (1/4 : ℝ)^k ∧ ε (k+1) ≤ ε k/2) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ k, StronglyAdapted ℱ (X k) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧ (X k 0 =ᵐ[P] ξ) ∧
        (∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i) ∧
        ∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => laguerreNoiseRegularization R (ε k) (X k t ω i)) S ∧
          (fun ω => X k S ω i-X k 0 ω i-
            ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ R δ (X k r.toNNReal ω) i)
            =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ (k : ℕ) (t : ℝ≥0), t ≤ ((k+1 : ℕ) : ℝ≥0) →
        (∫ ω, ∑ i, |X (k+1) t ω i-X k t ω i| ∂P) < (1/4 : ℝ)^k) ∧
      (∀ (k : ℕ) (T : ℝ≥0),
        Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X (k+1) r.toNNReal ω i-X k r.toNNReal ω i|) P ∧
        (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X (k+1) r.toNNReal ω i-X k r.toNNReal ω i|) ∂P) =
          ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, ∑ i, |X (k+1) r.toNNReal ω i-X k r.toNNReal ω i| ∂P)) ∧
      ∀ (k : ℕ) (i : Fin n),
        ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ N ∧ Martingale N ℱ P ∧
          (∀ᵐ ω ∂P, Continuous (fun t => N t ω)) ∧ (∀ t, MemLp (N t) 2 P) ∧
          (∀ S, ∃ H : predictableL2Closure ℱ P,
            (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
              (fun t ω => laguerreNoiseRegularization R (ε (k+1)) (X (k+1) t ω i)-
                laguerreNoiseRegularization R (ε k) (X k t ω i)) S ∧
            N S =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
          (N 0 =ᵐ[P] fun _ => 0) ∧ (∀ S, (∫ ω, N S ω ∂P) = 0) ∧
          (∀ᵐ ω ∂P, ∀ S, X (k+1) S ω i-X k S ω i =
            (∫ r in Ioc (0 : ℝ) (S : ℝ),
              laguerreDriftRegularization n d θ R δ (X (k+1) r.toNNReal ω) i-
              laguerreDriftRegularization n d θ R δ (X k r.toNNReal ω) i)+N S ω) ∧
          ∀ t : ℝ≥0, t ≤ ((k+1 : ℕ) : ℝ≥0) → (∫ ω, N t ω^2 ∂P) < (1/4 : ℝ)^k := by
  choose τL hτL hcmp using fun k : ℕ => regularized_laguerre_vector_uniform_l1_cauchy
    n B hB ℱ hBa hind d θ R δ hR hδ ((k+1 : ℕ) : ℝ≥0) ((1/4 : ℝ)^k) (by positivity)
  choose τN hτN hnoise using fun k : ℕ => regularized_laguerre_uniform_noise_energy
    n B hB ℱ hBa hind d θ R δ hR hδ ((k+1 : ℕ) : ℝ≥0) ((1/4 : ℝ)^k) (by positivity)
  let τ := fun k : ℕ => min (τL k) (τN k)
  have hτ (k : ℕ) : 0 < τ k := lt_min (hτL k) (hτN k)
  let ε := positiveThresholdSequence τ
  have hε (k : ℕ) : 0 < ε k := positiveThresholdSequence_pos τ hτ k
  have hgeo (k : ℕ) : ε k ≤ (1/4 : ℝ)^k := positiveThresholdSequence_le_geometric τ k
  have hhalf (k : ℕ) : ε (k+1) ≤ ε k/2 := positiveThresholdSequence_half_decay τ k
  have hmono : Antitone ε := positiveThresholdSequence_antitone τ hτ
  have hετ (k : ℕ) : ε k ≤ τ k := positiveThresholdSequence_le_threshold τ hτ k
  have hnext (k : ℕ) : ε (k+1) ≤ τ k := (hmono (Nat.le_succ k)).trans (hετ k)
  choose X J hsol using fun k : ℕ => exists_regularized_laguerre_nonnegative_sde_with_pathwise_uniqueness
    n B hB ℱ hBa hind d θ R δ (ε k) hd hθ hR hδ (hε k) ξ hξa hξ2 hξnonneg
  have hdata (k : ℕ) : StronglyAdapted ℱ (X k) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧ (X k 0 =ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i) ∧
      ∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreNoiseRegularization R (ε k) (X k t ω i)) S ∧
        (fun ω => X k S ω i-X k 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ R δ (X k r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    rcases hsol k with ⟨⟨hs,_hu⟩,hn⟩
    rcases hs with ⟨hXa,hXc,_hX2,hX0,_hJa,_hJc,_hJcoord,_hrec,hXI,_hcap⟩
    exact ⟨hXa,hXc,hX0,hn,hXI⟩
  let C : ℝ≥0 := ⟨2 * |θ| * (|d| / 2 + 2 * n * R ^ 2 / δ ^ 2), by positivity⟩
  have hpair (k : ℕ) := by
    have hx := (hsol (k+1)).1.1
    have hy := (hsol k).1.1
    rcases hx with ⟨hXa,hXc,_hX2,_hX0,_hJa,hJc,hJcoord,hXeq,_hXI,_hcap⟩
    rcases hy with ⟨hYa,hYc,_hY2,_hY0,_hKa,hKc,hKcoord,hYeq,_hYI,_hcap⟩
    exact bounded_drift_sde_pair_expectation_and_time_integral ℱ n
      (laguerreDriftRegularization n d θ R δ) (laguerreDriftRegularization n d θ R δ) C C
      (fun z i => laguerreDriftRegularization_bound n d θ R δ hR hδ z i)
      (fun z i => laguerreDriftRegularization_bound n d θ R δ hR hδ z i)
      ξ (X (k+1)) (X k) (J (k+1)) (J k) hXa hYa hXc hYc hJc hKc
      (fun i => (hJcoord i).1) (fun i => (hKcoord i).1)
      (fun i => (hJcoord i).2.1) (fun i => (hKcoord i).2.1) hXeq hYeq
  refine ⟨ε,X,(fun k => ⟨hε k,hgeo k,hhalf k⟩),positiveThresholdSequence_tendsto_zero τ hτ,
    hdata,?_,?_,?_⟩
  · intro k
    rcases hdata (k+1) with ⟨hXa,hXc,hX0,_hX,hXI⟩
    rcases hdata k with ⟨hYa,hYc,hY0,_hY,hYI⟩
    exact hcmp k (ε (k+1)) (ε k) (hε (k+1)).le (hε k).le
      ((hnext k).trans (min_le_left _ _)) ((hετ k).trans (min_le_left _ _))
      (X (k+1)) (X k) hXa hYa hXc hYc hXI hYI (hpair k).2.1 (hpair k).2.2 (hX0.trans hY0.symm)
  · intro k
    exact (hpair k).2.2.2
  · intro k
    rcases hdata (k+1) with ⟨hXa,hXc,hX0,_hX,hXI⟩
    rcases hdata k with ⟨hYa,hYc,hY0,_hY,hYI⟩
    exact hnoise k (ε (k+1)) (ε k) (hε (k+1)).le (hε k).le
      ((hnext k).trans (min_le_right _ _)) ((hετ k).trans (min_le_right _ _))
      (X (k+1)) (X k) hXa hYa hXc hYc hXI hYI (hpair k).2.1 (hpair k).2.2 (hX0.trans hY0.symm)

end LaguerreGeneral.Internal
