module

public import LaguerreEvolution.Internal.PositiveThresholdSequence
public import LaguerreEvolution.Internal.RegularizedJacobiCubeSDE
public import LaguerreEvolution.Internal.RegularizedJacobiUniformNoiseEnergy
import Mathlib.Tactic

/-! Actual fast regularized Jacobi approximation families from original initial
data. Positive scales, solutions, state rates and noise energies are all produced. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_fast_regularized_jacobi_family
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hδ : 0 < δ)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξcube : ∀ᵐ ω ∂P, ξ ω ∈ Icc (0 : Fin n → ℝ) 1) :
    ∃ ε : ℕ → ℝ,
      (∀ k, 0 < ε k ∧ ε k ≤ (1/4 : ℝ)^k ∧ ε (k+1) ≤ ε k/2) ∧
      Tendsto ε atTop (𝓝 0) ∧
      ∃ X J : ℕ → ℝ≥0 → Ω → Fin n → ℝ,
      (∀ k : ℕ,
      ((StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => (X k) t ω)) ∧
      (∀ i t, MemLp (fun ω => (X k) t ω i) 2 P) ∧ ((X k) 0 =ᵐ[P] ξ) ∧
      StronglyAdapted ℱ (J k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => (J k) t ω)) ∧
      (∀ i, Martingale (fun t ω => (J k) t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => (J k) t ω i) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => jacobiNoiseRegularization (ε k) ((X k) t ω i)) S ∧
            (fun ω => (J k) S ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ S, (∫ ω, (J k) S ω i ∂P) = 0) ∧
        ∀ S, (∫ ω, (J k) S ω i ^ 2 ∂P) ≤ S) ∧
      (∀ᵐ ω ∂P, ∀ S, ∀ i, (X k) S ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiDriftRegularization n a b θ δ ((X k) r.toNNReal ω) i) + (J k) S ω i) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => jacobiNoiseRegularization (ε k) ((X k) t ω i)) S ∧
          (fun ω => (X k) S ω i - (X k) 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiDriftRegularization n a b θ δ ((X k) r.toNNReal ω) i) =ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ i S, (∫ ω, ((X k) S ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (2 * |θ| * (|a| + |a + b| + 2 * n / δ ^ 2)) ^ 2 * (S : ℝ) ^ 2 + 2 * S) ∧
      ∀ Z : ℝ≥0 → Ω → Fin n → ℝ, StronglyAdapted ℱ Z →
        (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) → (∀ i t, MemLp (fun ω => Z t ω i) 2 P) →
        (Z 0 =ᵐ[P] ξ) →
        (∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => jacobiNoiseRegularization (ε k) (Z t ω i)) S ∧
            (fun ω => Z S ω i - Z 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiDriftRegularization n a b θ δ (Z r.toNNReal ω) i) =ᵐ[P]
              itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) →
        ∀ᵐ ω ∂P, ∀ t, (X k) t ω = Z t ω) ∧
      (∀ᵐ ω ∂P, ∀ T, (X k) T ω ∈ Icc (0 : Fin n → ℝ) 1)) ∧
      (∀ (k : ℕ) (t : ℝ≥0), t ≤ ((k+1 : ℕ) : ℝ≥0) →
        (∫ ω,∑ i,|X (k+1) t ω i-X k t ω i| ∂P)<(1/4 : ℝ)^k) ∧
      ∀ (k : ℕ) (i : Fin n),
      ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ N ∧ Martingale N ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => N t ω)) ∧ (∀ t, MemLp (N t) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiNoiseRegularization (ε (k+1)) ((X (k+1)) t ω i)-jacobiNoiseRegularization (ε k) ((X k) t ω i)) S ∧
          N S=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (N 0=ᵐ[P] fun _ => 0) ∧ (∀ S, (∫ ω,N S ω ∂P)=0) ∧
        (∀ᵐ ω ∂P, ∀ S, (X (k+1)) S ω i-(X k) S ω i=
          (∫ r in Ioc (0 : ℝ) (S : ℝ),
            jacobiDriftRegularization n a b θ δ ((X (k+1)) r.toNNReal ω) i-
            jacobiDriftRegularization n a b θ δ ((X k) r.toNNReal ω) i)+N S ω) ∧
        ∀ t : ℝ≥0, t ≤ ((k+1 : ℕ) : ℝ≥0) → (∫ ω,N t ω^2 ∂P)<((1/4 : ℝ)^k) := by
  choose τL hτL hcmp using fun k : ℕ => regularized_jacobi_vector_uniform_l1_cauchy
    n B hB ℱ hBa hind a b θ δ hδ ((k+1 : ℕ) : ℝ≥0) ((1/4 : ℝ)^k) (by positivity)
  choose τN hτN hnoise using fun k : ℕ => regularized_jacobi_uniform_noise_energy
    n B hB ℱ hBa hind a b θ δ hδ ((k+1 : ℕ) : ℝ≥0) ((1/4 : ℝ)^k) (by positivity)
  let τ := fun k : ℕ => min (τL k) (τN k)
  have hτ (k : ℕ) : 0 < τ k := lt_min (hτL k) (hτN k)
  let ε := positiveThresholdSequence τ
  have hε (k : ℕ) : 0 < ε k := positiveThresholdSequence_pos τ hτ k
  have hgeo (k : ℕ) : ε k ≤ (1/4 : ℝ)^k := positiveThresholdSequence_le_geometric τ k
  have hhalf (k : ℕ) : ε (k+1) ≤ ε k/2 := positiveThresholdSequence_half_decay τ k
  have hmono : Antitone ε := positiveThresholdSequence_antitone τ hτ
  have hετ (k : ℕ) : ε k ≤ τ k := positiveThresholdSequence_le_threshold τ hτ k
  have hnext (k : ℕ) : ε (k+1) ≤ τ k := (hmono (Nat.le_succ k)).trans (hετ k)
  choose X J hsol using fun k : ℕ => exists_regularized_jacobi_cube_sde_with_pathwise_uniqueness
    n B hB ℱ hBa hind a b θ δ (ε k) ha hb hθ hδ (hε k) ξ hξa hξcube
  have hdata (k : ℕ) : StronglyAdapted ℱ (X k) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧ (X k 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ T, X k T ω ∈ Icc (0 : Fin n → ℝ) 1) ∧
      ∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiNoiseRegularization (ε k) (X k t ω i)) S ∧
        (fun ω => X k S ω i-X k 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (X k r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    rcases hsol k with ⟨⟨hs,_hu⟩,hc⟩
    rcases hs with ⟨hXa,hXc,_hX2,hX0,_hJa,_hJc,_hJcoord,_hrec,hXI,_hcap⟩
    exact ⟨hXa,hXc,hX0,hc,hXI⟩
  refine ⟨ε,(fun k => ⟨hε k,hgeo k,hhalf k⟩),positiveThresholdSequence_tendsto_zero τ hτ,
    X,J,hsol,?_,?_⟩
  · intro k
    rcases hdata (k+1) with ⟨hXa,hXc,hX0,hX,hXI⟩
    rcases hdata k with ⟨hYa,hYc,hY0,hY,hYI⟩
    exact hcmp k (ε (k+1)) (ε k) (hε (k+1)).le (hε k).le
      ((hnext k).trans (min_le_left _ _)) ((hετ k).trans (min_le_left _ _))
      (X (k+1)) (X k) hXa hYa hXc hYc hX hY hXI hYI (hX0.trans hY0.symm)
  · intro k
    rcases hdata (k+1) with ⟨hXa,hXc,hX0,hX,hXI⟩
    rcases hdata k with ⟨hYa,hYc,hY0,hY,hYI⟩
    exact hnoise k (ε (k+1)) (ε k) (hε (k+1)).le (hε k).le
      ((hnext k).trans (min_le_right _ _)) ((hετ k).trans (min_le_right _ _))
      (X (k+1)) (X k) hXa hYa hXc hYc hX hY hXI hYI (hX0.trans hY0.symm)

end LaguerreGeneral.Internal
