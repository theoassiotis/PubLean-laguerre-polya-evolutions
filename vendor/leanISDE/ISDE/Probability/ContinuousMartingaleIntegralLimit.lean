import ISDE.Probability.ContinuousMartingaleIntegrator
import MatrixBougerol.L2MartingaleLimit

/-! Existence of the square-integrable integral on a fixed horizon and
convergence of the whole dyadic sequence at deterministic observations. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal (l2Martingale_increment_energy)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable (ℱ : Filtration ℝ≥0 mΩ)

private theorem dyadic_diff_sq_le_terminal (X H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hM : ∀ n, Martingale (martingaleDyadicIntegral X H T n) ℱ P)
    (h₂ : ∀ n t, MemLp (martingaleDyadicIntegral X H T n t) 2 P) (n m : ℕ) (t : ℝ≥0) :
    (∫ w, (martingaleDyadicIntegral X H T n t w - martingaleDyadicIntegral X H T m t w)^2 ∂P) ≤
      ∫ w, (martingaleDyadicIntegral X H T n T w - martingaleDyadicIntegral X H T m T w)^2 ∂P := by
  let D := martingaleDyadicIntegral X H T n - martingaleDyadicIntegral X H T m
  have hD : Martingale D ℱ P := (hM n).sub (hM m)
  have hD₂ (s : ℝ≥0) : MemLp (D s) 2 P := (h₂ n s).sub (h₂ m s)
  have he := l2Martingale_increment_energy ℱ D hD hD₂ (min t T) T (min_le_right _ _)
  have hnonneg : 0 ≤ ∫ w, (D T w - D (min t T) w)^2 ∂P :=
    integral_nonneg (fun w => sq_nonneg (D T w - D (min t T) w))
  have hle : (∫ w, D (min t T) w ^ 2 ∂P) ≤ ∫ w, D T w ^ 2 ∂P := by linarith only [he,hnonneg]
  simpa only [D, Pi.sub_apply, martingaleDyadicIntegral_min] using hle

omit [IsProbabilityMeasure P] in
private theorem integral_sq_sub_le_two (f g h : Ω → ℝ)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    (∫ w, (f w - h w)^2 ∂P) ≤
      2 * ((∫ w, (f w - g w)^2 ∂P) + ∫ w, (g w - h w)^2 ∂P) := by
  have hfg : Integrable (fun w => (f w - g w)^2) P := (hf.sub hg).integrable_sq
  have hgh : Integrable (fun w => (g w - h w)^2) P := (hg.sub hh).integrable_sq
  have hbound : (∫ w, (f w - h w)^2 ∂P) ≤
      ∫ w, 2 * ((f w - g w)^2 + (g w - h w)^2) ∂P := by
    apply integral_mono ((hf.sub hh).integrable_sq) ((hfg.add hgh).const_mul 2)
    intro w
    change (f w - h w)^2 ≤ 2 * ((f w - g w)^2 + (g w - h w)^2)
    nlinarith only [sq_nonneg (f w - g w - (g w - h w))]
  rwa [integral_const_mul, integral_add hfg hgh] at hbound

/-- The bounded continuous predictable integral exists as a continuous
square-integrable martingale on a fixed horizon. A deterministic subsequence
converges uniformly on compact times almost surely, and the full sequence
converges in mean square at every fixed time. -/
theorem exists_martingaleDyadicIntegral_limit
    (X A H : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hComp : Martingale (fun t w => X t w * X t w - A t w) ℱ P)
    (hA : ∀ᵐ w ∂P, Monotone (fun t => A t w))
    (hH : StronglyAdapted ℱ H) (hHc : ∀ᵐ w ∂P, Continuous (fun t => H t w))
    (C T : ℝ≥0) (hHb : ∀ᵐ w ∂P, ∀ t, ‖H t w‖ ≤ (C : ℝ)) :
    ∃ (L : ℝ≥0 → Ω → ℝ) (K : ℕ → ℕ), StrictMono K ∧ Martingale L ℱ P ∧
      (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧
        ∀ S, TendstoUniformlyOn (fun k t => martingaleDyadicIntegral X H T (K k) t w)
          (fun t => L t w) atTop (Icc 0 S)) ∧
      L 0 =ᵐ[P] 0 ∧
      (∀ t, MemLp (L t) 2 P ∧ Tendsto (fun n => ∫ w,
        (martingaleDyadicIntegral X H T n t w - L t w)^2 ∂P) atTop (𝓝 0)) := by
  let I := martingaleDyadicIntegral X H T
  let E (n m : ℕ) (t : ℝ≥0) := ∫ w, (I n t w - I m t w)^2 ∂P
  have hI (n : ℕ) : Martingale (I n) ℱ P :=
    martingale_martingaleDyadicIntegral ℱ X H hX hX₂ hH C T hHb n
  have hI₂ (n : ℕ) (t : ℝ≥0) : MemLp (I n t) 2 P :=
    memLp_martingaleDyadicIntegral ℱ X H hX₂ hH C T hHb n t
  have hIc (n : ℕ) : ∀ᵐ w ∂P, Continuous (fun t => I n t w) :=
    hXc.mono (continuous_martingaleDyadicIntegral X H T n)
  have hE : Tendsto (fun p : ℕ × ℕ => E p.1 p.2 T) atTop (𝓝 0) :=
    tendsto_integral_sq_martingaleDyadicIntegral_diff ℱ X A H hX hX₂ hComp hA hH hHc C T hHb
  have hle (n m : ℕ) (t : ℝ≥0) : E n m t ≤ E n m T :=
    dyadic_diff_sq_le_terminal ℱ X H T hI hI₂ n m t
  have hCauchy (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, E n m T ≤ ε := by
    obtain ⟨p,hp⟩ := eventually_atTop.mp (hE.eventually (gt_mem_nhds hε))
    exact ⟨max p.1 p.2, fun n hn m hm =>
      (hp (n,m) ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hm⟩).le⟩
  have hselect (k : ℕ) : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, E j i T ≤ (1 / 4 : ℝ)^k := by
    obtain ⟨N,hN⟩ := hCauchy ((1 / 4 : ℝ)^k) (by positivity)
    exact ⟨N, fun i hi j hj => hN j (hi.trans hj) i hi⟩
  obtain ⟨K,hK,hKbound⟩ := extraction_forall_of_eventually' hselect
  have hGeo (t : ℝ≥0) : ∃ d : ℝ, 0 ≤ d ∧ ∀ k, E (K (k + 1)) (K k) t ≤ d * (1 / 4 : ℝ)^k := by
    refine ⟨1, zero_le_one, fun k => ?_⟩
    rw [one_mul]
    exact (hle _ _ t).trans (hKbound k _ (hK (Nat.lt_succ_self _)).le)
  obtain ⟨L, _, hL, hLc, hL₂⟩ := MatrixBougerol.L2MartingaleLimit.exists_continuous_l2_martingale_limit
    ℱ (I ∘ K) (fun k => hI _) (fun k => hIc _) (fun k => hI₂ _) hGeo
  refine ⟨L,K,hK,hL,hLc,?_,fun t => ⟨(hL₂ t).1,?_⟩⟩
  · filter_upwards [hLc] with w hw
    have hh := (hw.2 0).tendsto_at (show (0 : ℝ≥0) ∈ Icc 0 0 from ⟨le_rfl, le_rfl⟩)
    have hz (n : ℕ) : I (K n) 0 w = 0 := by
      simp [I, martingaleDyadicIntegral, martingaleMeshIntegralProcess, martingaleIntervalIntegral,
        LaguerreGeneral.Internal.brownianIntervalIntegral]
    simp only [Function.comp_apply, hz] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := hCauchy (ε / 8) (by positivity)
    have hk₁ : ∀ᶠ k in atTop, N ≤ K k := hK.tendsto_atTop.eventually (eventually_ge_atTop N)
    have hk₂ := (hL₂ t).2.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity))
    obtain ⟨k,hk,hk'⟩ := (hk₁.and hk₂).exists
    have hlim : (∫ w, (I (K k) t w - L t w)^2 ∂P) < ε / 8 := hk'
    refine ⟨N, fun n hn => ?_⟩
    have hcomp := integral_sq_sub_le_two (I n t) (I (K k) t) (L t) (hI₂ n t) (hI₂ (K k) t) (hL₂ t).1
    have hsmall := (hle n (K k) t).trans (hN n hn (K k) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    dsimp only [E] at hsmall
    linarith only [hcomp,hsmall,hlim,hε]

end ISDE
