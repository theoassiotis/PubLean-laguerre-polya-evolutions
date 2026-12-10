module

public import MatrixBougerol.L2PicardSequence
public import MatrixBougerol.L2PicardContraction

/-!
Actual zero-drift Picard martingales for globally Lipschitz, linear-growth
finite-driver coefficients. Adjacent terminal errors decrease geometrically
on every finite horizon. No SDE solution or limit process is assumed here.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.L2PicardSequence
open MatrixBougerol.L2PicardContraction MatrixBougerol.L2PicardMomentProfile

namespace MatrixBougerol.ZeroDriftPicardConvergence

theorem exists_zeroDrift_picard_sequence_geometric
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (L C : ℝ≥0)
    (hσL : ∀ i u, LipschitzWith L (fun z => σ z i u))
    (hσ : ∀ z i u, ‖σ z i u‖ ≤ (C : ℝ) * (1 + ‖z‖))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ X : ℕ → ℝ≥0 → Ω → Fin n → ℝ,
    ∃ I : ℕ → Fin n → Fin m → ℝ≥0 → Ω → ℝ,
      X 0 = (fun _ => ξ) ∧
      (∀ k, StronglyAdapted ℱ (X k) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧
        (∀ t, MemLp (X k t) 2 P) ∧ (X k 0 =ᵐ[P] ξ) ∧
        ∀ i, Martingale (fun t ω => X k t ω i) ℱ P) ∧
      (∀ k i u, StronglyAdapted ℱ (I k i u) ∧ Martingale (I k i u) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I k i u t ω)) ∧
        (∀ t, MemLp (I k i u t) 2 P) ∧
        ∀ T, ∃ G : predictableL2Closure ℱ P,
          (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => σ (X k t ω) i u) T ∧
          I k i u T =ᵐ[P] itoTerminalIsometry (hB u).toIsPreBrownianReal ℱ (hBa u) (hind u) G) ∧
      (∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = ξ ω i + ∑ u : Fin m, I k i u T ω) ∧
      ∀ T, ∃ A : ℝ, 0 ≤ A ∧ ∀ k i,
        (∫ ω, (X (k + 1) T ω i - X k T ω i) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k := by
  classical
  obtain ⟨X, I, hX0, hstate, hnoise, hrec, hcap⟩ :=
    exists_linearGrowth_finite_driver_picard_sequence n m B hB ℱ hBa hind
      (fun _ _ => 0) σ (fun _ => continuous_const) (fun i u => (hσL i u).continuous)
      0 C (fun _ _ => by simp) hσ ξ hξa hξ2
  let E : ℝ≥0 := Real.toNNReal (∑ i : Fin n, ∫ ω, ξ ω i ^ 2 ∂P)
  have hrec0 : ∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = ξ ω i + ∑ u : Fin m, I k i u T ω := by
    simpa only [integral_zero, add_zero] using hrec
  have hXa (k) := (hstate k).1
  have hXc (k) := (hstate k).2.1
  have hX2 (k t) := (hstate k).2.2.1 t
  have hXi (k i) : StronglyAdapted ℱ (fun t ω => X k t ω i) :=
    fun t => (continuous_apply i).comp_stronglyMeasurable (hXa k t)
  have hterm (k i u T) := (hnoise k i u).2.2.2.2.1 T
  have hξmart (i) : Martingale (fun _ : ℝ≥0 => fun ω => ξ ω i) ℱ P :=
    martingale_const_fun ℱ P ((continuous_apply i).comp_stronglyMeasurable hξa)
      ((hξ2.eval i).integrable (by norm_num))
  have hsum (k i) : Martingale (fun t ω => ∑ u : Fin m, I k i u t ω) ℱ P := by
    have hs (s : Finset (Fin m)) : Martingale (fun t ω => ∑ u ∈ s, I k i u t ω) ℱ P := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using martingale_const ℱ P (0 : ℝ)
      | @insert u s hu ih =>
          have h := ((hnoise k i u).2.1).add ih
          change Martingale (fun t ω => I k i u t ω + ∑ v ∈ s, I k i v t ω) ℱ P at h
          simpa only [Finset.sum_insert hu] using h
    exact hs Finset.univ
  have hXmart (k i) : Martingale (fun t ω => X k t ω i) ℱ P := by
    cases k with
    | zero => simpa only [hX0] using hξmart i
    | succ k =>
        apply ((hξmart i).add (hsum k i)).congr (hXi (k + 1) i)
        intro T
        exact hrec0.mono fun ω h => (h k T i).symm
  refine ⟨X, I, hX0, (fun k => ⟨hXa k, hXc k, hX2 k, (hstate k).2.2.2.1, hXmart k⟩),
    (fun k i u => ⟨(hnoise k i u).1, (hnoise k i u).2.1,
      (hnoise k i u).2.2.1, (hnoise k i u).2.2.2.1, hterm k i u⟩), hrec0, ?_⟩
  intro T
  let A : ℝ := 4 * (m : ℝ) ^ 2 * (C : ℝ) ^ 2 * (1 + (E : ℝ)) * T
  let ρ := finiteDriverPicardRate n m 0 C 0 L T
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hρ : 0 < ρ := finiteDriverPicardRate_pos n m 0 C 0 L T
  have hgeo : ∀ k i t, t ≤ T →
      (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤
        A * Real.exp (ρ * t) * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        intro i t ht
        have hbase := hcap 0 i t
        simp only [hX0, picardMomentEnvelope, NNReal.coe_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
          mul_zero, zero_mul, zero_add] at hbase ⊢
        have he : 1 ≤ Real.exp (ρ * t) := Real.one_le_exp (by positivity)
        have hb : (∫ ω, (X 1 t ω i - ξ ω i) ^ 2 ∂P) ≤ A := hbase.trans (by dsimp only [A, E]; gcongr)
        simpa only [pow_zero, mul_one] using hb.trans (le_mul_of_one_le_right hA he)
    | succ k ih =>
        intro i t ht
        choose H hH hIH using fun u => hterm (k + 1) i u t
        choose G hG hIG using fun u => hterm k i u t
        let w := fun s : ℝ≥0 => A * Real.exp (ρ * s) * (1 / 4 : ℝ) ^ k
        have hw : Continuous w := by fun_prop
        have hr : ∀ j s, s ≤ t →
            (∫ ω, (X (k + 1) s ω j - X k s ω j) ^ 2 ∂P) ≤ w s :=
          fun j s hs => ih j s (hs.trans ht)
        have hU : (fun ω => X ((k + 1) + 1) t ω i) =ᵐ[P]
            fun ω => ξ ω i + (∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) +
              ∑ u : Fin m, I (k + 1) i u t ω := by
          filter_upwards [hrec0] with ω h
          simpa only [integral_zero, add_zero] using h (k + 1) t i
        have hV : (fun ω => X (k + 1) t ω i) =ᵐ[P]
            fun ω => ξ ω i + (∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) +
              ∑ u : Fin m, I k i u t ω := by
          filter_upwards [hrec0] with ω h
          simpa only [integral_zero, add_zero] using h k t i
        have hbound := finite_driver_successor_profile_bound n m B
          (fun u => (hB u).toIsPreBrownianReal) ℱ hBa hind
          (fun _ => 0) (fun z u => σ z i u) 0 L (LipschitzWith.const 0) (hσL i)
          (X (k + 1)) (X k) (hXa _) (hXa _) (hXc _) (hXc _)
          (fun j s => (hX2 _ s).eval j) (fun j s => (hX2 _ s).eval j) w hw t hr
          (fun ω => ξ ω i) (fun ω => X ((k + 1) + 1) t ω i) (fun ω => X (k + 1) t ω i)
          ((hX2 _ t).eval i) ((hX2 _ t).eval i)
          (fun u ω => I (k + 1) i u t ω) (fun u ω => I k i u t ω) H G hH hG hIH hIG hU hV
        exact hbound.trans (finite_driver_exponential_profile_step n m 0 C 0 L T A hA k t ht)
  refine ⟨A * Real.exp (ρ * T), by positivity, ?_⟩
  intro k i
  exact hgeo k i T le_rfl

end MatrixBougerol.ZeroDriftPicardConvergence
