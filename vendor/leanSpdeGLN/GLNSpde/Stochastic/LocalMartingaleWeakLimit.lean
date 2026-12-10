module

public import GLNSpde.Stochastic.AmplitudeExit
public import GLNSpde.Stochastic.GoodAmplitudeExit
public import GLNSpde.Stochastic.PathMartingaleTest
public import GLNSpde.Stochastic.BoundedLocalMartingale
public import GLNSpde.Stochastic.WeakContinuousMapping

/-! Stability of canonical local martingales under weak convergence of
continuous path laws, for a fixed continuous nonanticipating functional. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology BoundedContinuousFunction

namespace GLNSpde

open Draft

variable {S : Type} [TopologicalSpace S]

private theorem stoppedProcess_boundedLevelExit (Y : Path S → Path ℝ) (a : ℝ) (T u : Time)
    (p : Path S) :
    stoppedProcess (fun t p => Y p t) (fun p => (boundedLevelExit a T (Y p) : WithTop Time)) u p =
      Y p (min u (boundedLevelExit a T (Y p))) := by
  let e := boundedLevelExit a T (Y p)
  by_cases hu : u ≤ e
  · rw [min_eq_left hu]
    exact stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr hu)
  · have hle : e ≤ u := le_of_not_ge hu
    rw [min_eq_right hle, stoppedProcess_eq_of_ge
      (τ := fun q : Path S => (boundedLevelExit a T (Y q) : WithTop Time))
      (ω := p) (WithTop.coe_le_coe.mpr hle)]
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [PseudoMetrizableSpace S]

/-- Let a fixed continuous functional of the whole canonical path give a
continuous real process. If it starts at zero and is nonanticipating, its
local martingale property passes through weak convergence of path laws. -/
theorem isLocalMartingale_of_weakLimit {μ : PathLaw S} {μN : ℕ → PathLaw S}
    (hμ : Tendsto μN atTop (𝓝 μ)) (Y : Path S → Path ℝ) (hY : Continuous Y)
    (hYa : ∀ t, Measurable[pathFiltration t] (fun p => Y p t)) (hY0 : ∀ p, Y p 0 = 0)
    (hN : ∀ n, isLocalMartingale (μN n : Measure (Path S)) pathFiltration (fun t p => Y p t)) :
    isLocalMartingale (μ : Measure (Path S)) pathFiltration (fun t p => Y p t) := by
  classical
  have hgood (k : ℕ) : ∃ a ∈ Ioo (k : ℝ) (k + 1 : ℝ),
      ∀ᵐ p ∂(μ : Measure (Path S)), ∀ r : ℚ, prefixNorm (r : ℝ).toNNReal (Y p) ≠ a :=
    exists_ae_goodLevel Y hY.measurable (by linarith)
  choose a ha hgood using hgood
  let τ (k : ℕ) (p : Path S) : WithTop Time := boundedLevelExit (a k) ((k : Time) + 1) (Y p)
  have ha0 (k : ℕ) : 0 ≤ a k := (Nat.cast_nonneg k).trans (ha k).1.le
  have hτ (k : ℕ) : IsStoppingTime pathFiltration (τ k) :=
    isStoppingTime_boundedLevelExit Y hYa (a k) _
  refine ⟨τ, hτ, ae_of_all _ fun p => ⟨?_, ?_⟩, ?_⟩
  · apply monotone_nat_of_le_succ
    intro k
    apply WithTop.coe_le_coe.mpr
    apply boundedLevelExit_mono
    · have h := (ha k).2.trans (show (k : ℝ) + 1 < a (k + 1) by exact_mod_cast (ha (k + 1)).1)
      exact h.le
    · have h : (k : Time) ≤ ((k + 1 : ℕ) : Time) := Nat.cast_le.mpr (Nat.le_succ k)
      exact add_le_add_left h 1
  · intro r
    filter_upwards [amplitudeExit_eventually_ge (Y p) (r : Time)] with k hk
    apply WithTop.coe_le_coe.mpr
    refine hk.trans (boundedLevelExit_mono (Y p) (ha k).1.le ?_)
    exact le_add_of_nonneg_right zero_le_one
  · intro k
    let X : Process (Path S) ℝ := fun t p => Y p t
    let Z := stoppedProcess X (τ k)
    have hXa : StronglyAdapted pathFiltration X := fun t => (hYa t).stronglyMeasurable
    have hXc (p : Path S) : Continuous (fun t => X t p) := (Y p).continuous
    have hZ : StronglyAdapted pathFiltration Z := hXa.stoppedProcess hXc (hτ k)
    have hbound (p : Path S) (t : Time) (ht : (t : WithTop Time) ≤ τ k p) :
        ‖X t p‖ ≤ a k := boundedLevelExit_through (by simpa [hY0] using ha0 k)
          (WithTop.coe_le_coe.mp ht)
    have hZbound (u : Time) (p : Path S) : ‖Z u p‖ ≤ a k := by
      change ‖stoppedProcess (fun t p => Y p t) (fun p =>
        (boundedLevelExit (a k) ((k : Time) + 1) (Y p) : WithTop Time)) u p‖ ≤ a k
      rw [stoppedProcess_boundedLevelExit]
      exact boundedLevelExit_through (by simpa [hY0] using ha0 k) (min_le_right _ _)
    have hM (n : ℕ) : Martingale Z pathFiltration (μN n : Measure (Path S)) :=
      martingale_stoppedLocal_of_uniformBound hXa hXc (hN n) (hτ k) (a k) hbound
    apply martingale_of_continuous_pathPrefix_tests hZ (a k) hZbound
    intro s t hst g
    have hCont (u : Time) : ∀ᵐ p ∂(μ : Measure (Path S)), ContinuousAt (Z u) p := by
      filter_upwards [hgood k] with p hp
      have hτc := (continuousAt_boundedLevelExit (a k) ((k : Time) + 1) (Y p) hp).comp hY.continuousAt
      have he : Z u = fun p => Y p (min u (boundedLevelExit (a k) ((k : Time) + 1) (Y p))) :=
        funext (stoppedProcess_boundedLevelExit Y (a k) ((k : Time) + 1) u)
      rw [he]
      exact continuous_eval.continuousAt.comp (hY.continuousAt.prodMk (continuousAt_const.min hτc))
    have hTest (u : Time) :
        Tendsto (fun n => ∫ p, g (pathPrefix s p) * Z u p ∂(μN n : Measure (Path S)))
          atTop (𝓝 (∫ p, g (pathPrefix s p) * Z u p ∂(μ : Measure (Path S)))) := by
      have hg := g.continuous.comp (continuous_pathPrefix s)
      apply tendsto_integral_of_weak_of_ae_continuousAt hμ
        (hg.measurable.mul ((hZ u).mono (pathFiltration.le u)).measurable)
        ((hCont u).mono fun _ h => hg.continuousAt.mul h)
        (‖g‖ * a k) (mul_nonneg (norm_nonneg _) (ha0 k))
      intro p
      change ‖g (pathPrefix s p) * Z u p‖ ≤ ‖g‖ * a k
      rw [norm_mul]
      exact mul_le_mul (g.norm_coe_le_norm (pathPrefix s p)) (hZbound u p)
        (norm_nonneg _) (norm_nonneg _)
    have he : (fun n => ∫ p, g (pathPrefix s p) * Z s p ∂(μN n : Measure (Path S))) =
        fun n => ∫ p, g (pathPrefix s p) * Z t p ∂(μN n : Measure (Path S)) :=
      funext fun n => Martingale.integral_mul_pathPrefix_eq (hM n) hst g
    have hs := hTest s
    rw [he] at hs
    exact tendsto_nhds_unique hs (hTest t)

end GLNSpde
