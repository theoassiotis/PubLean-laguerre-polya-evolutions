module

public import LaguerreEvolution.Internal.FastRegularizedJacobiFamily
public import LaguerreEvolution.Internal.JacobiGeometricIncrements
public import LaguerreEvolution.Internal.VectorPicardGlobalLimit
import Mathlib.Tactic

/-! Actual common continuous original-adapted vector limits of regularized
Jacobi approximations, from original initial data and produced geometric rates.
The zero-scale stochastic equation is a subsequent identification obligation. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_regularized_jacobi_continuous_limit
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
      (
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
        ∀ t : ℝ≥0, t ≤ ((k+1 : ℕ) : ℝ≥0) → (∫ ω,N t ω^2 ∂P)<((1/4 : ℝ)^k)) ∧
      ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
        Y=vectorPicardGlobalLimit X ∧ StronglyAdapted ℱ Y ∧ (Y 0=ᵐ[P] ξ) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => Y t ω) ∧ ∀ t,
          Y t ω ∈ Icc (0 : Fin n → ℝ) 1 ∧
          Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) ∧
        ∀ (m : ℕ) (i : Fin n), ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
          ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
  obtain ⟨ε,hspec,hlim,X,J,hsol,hL1,hNoise⟩ := exists_fast_regularized_jacobi_family
    n B hB ℱ hBa hind a b θ δ ha hb hθ hδ ξ hξa hξcube
  have hNoiseKeep := hNoise
  choose N _hNa hNm hNc hN2 hNH _hN0 _hmean hEq hNe using hNoise
  have hdata (k : ℕ) : StronglyAdapted ℱ (X k) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧ (X k 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ T, X k T ω ∈ Icc (0 : Fin n → ℝ) 1) := by
    rcases hsol k with ⟨⟨hs,_hu⟩,hc⟩
    rcases hs with ⟨hXa,hXc,_hX2,hX0,_hJa,_hJc,_hJcoord,_hrec,_hXI,_hcap⟩
    exact ⟨hXa,hXc,hX0,hc⟩
  have hinc := jacobi_fast_family_uniform_increments n B hB ℱ hBa hind a b θ δ hδ
    ε (fun k => (hspec k).1.le) X (fun k => (hdata k).1) (fun k => (hdata k).2.1)
    (fun k => (hdata k).2.2.2) hL1 N hNm hNc hN2 hNH hEq hNe
  let Y := vectorPicardGlobalLimit X
  have hYa : StronglyAdapted ℱ Y := vectorPicardGlobalLimit_stronglyAdapted ℱ n X (fun k => (hdata k).1)
  have hcommon := vectorPicardGlobalLimit_common_paths n X (fun k => (hdata k).2.1) hinc
  have hY0 : Y 0=ᵐ[P] ξ := vectorPicardGlobalLimit_initial n X ξ (fun k => (hdata k).2.2.1)
    (hcommon.mono fun _ h => h.2)
  refine ⟨ε,hspec,hlim,X,J,⟨hsol,hL1,hNoiseKeep⟩,Y,rfl,hYa,hY0,?_,hinc⟩
  filter_upwards [hcommon,ae_all_iff.mpr (fun k => (hdata k).2.2.2)] with ω hω hc
  refine ⟨hω.1,?_⟩
  intro t
  exact ⟨isClosed_Icc.mem_of_tendsto (hω.2 t) (Eventually.of_forall fun k => hc k t),hω.2 t⟩

end LaguerreGeneral.Internal
