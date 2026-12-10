import GLNSpde.Stochastic.ContinuousMartingaleQuadraticMesh
import ISDE.Probability.ContinuousMartingaleIntegralLimit
import LaguerreEvolution.Internal.VectorItoTaylorRemainder

/-! Passing from martingale increments to bounded-drift semimartingale
increments on the same dyadic meshes. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

namespace GLNSpde

open ISDE LaguerreGeneral.Internal

local notation "Time" => ℝ≥0

/-- A predictable weighted cell product with one Lipschitz path and one
continuous path has vanishing quadratic-mesh sum. This is a pathwise
finite-variation estimate. -/
theorem tendsto_dyadic_weighted_lipschitz_mul_continuous (X A H : Time → ℝ)
    (hX : Continuous X) (L D : ℝ≥0) (hH : ∀ t, ‖H t‖ ≤ (L : ℝ))
    (hA : ∀ s t : Time, s ≤ t → ‖A t - A s‖ ≤ (D : ℝ) * ((t : ℝ) - (s : ℝ)))
    (T : Time) :
    Tendsto (fun n => ∑ j ∈ Finset.range (2^n), H (martingaleDyadicTime T n j) *
      ((A (martingaleDyadicTime T n (j+1)) - A (martingaleDyadicTime T n j)) *
        (X (martingaleDyadicTime T n (j+1)) - X (martingaleDyadicTime T n j))))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := (L : ℝ) * (D : ℝ) * (T : ℝ)
  let δ : ℝ := ε / (C + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDen : 0 < C + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hDen
  have hδC : δ * C < ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hDen]
    nlinarith only [hε]
  filter_upwards [dyadic_path_increments_eventually_small X hX T hδ] with n hn
  let g := martingaleDyadicTime T n
  let a (j : ℕ) := A (g (j+1)) - A (g j)
  let x (j : ℕ) := X (g (j+1)) - X (g j)
  have hg (j : ℕ) : (g j : ℝ) ≤ (g (j+1) : ℝ) :=
    NNReal.coe_le_coe.mpr (monotone_martingaleDyadicTime T n (Nat.le_succ j))
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  change ‖∑ j ∈ Finset.range (2^n), H (g j) * (a j * x j)‖ < ε
  have hSum : ∑ j ∈ Finset.range (2^n), ((g (j+1) : ℝ) - (g j : ℝ)) = (T : ℝ) := by
    simpa only [g, martingaleDyadicTime_end, martingaleDyadicTime_zero, NNReal.coe_zero,
      sub_zero] using Finset.sum_range_sub (fun j => (g j : ℝ)) (2^n)
  calc
    _ ≤ ∑ j ∈ Finset.range (2^n), ‖H (g j) * (a j * x j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (2^n),
        (δ * ((L : ℝ) * (D : ℝ))) * ((g (j+1) : ℝ) - (g j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hja := hA (g j) (g (j+1)) ((monotone_martingaleDyadicTime T n) (Nat.le_succ j))
      have hjx : ‖x j‖ ≤ δ := by
        simpa only [dist_eq_norm] using (hn j (Finset.mem_range.mp hj)).le
      rw [norm_mul, norm_mul]
      calc
        _ ≤ (L : ℝ) * (((D : ℝ) * ((g (j+1) : ℝ) - (g j : ℝ))) * δ) :=
          mul_le_mul (hH _) (mul_le_mul hja hjx (norm_nonneg _)
            (mul_nonneg D.coe_nonneg (sub_nonneg.mpr (hg j))))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) L.coe_nonneg
        _ = _ := by ring
    _ = δ * C := by rw [← Finset.mul_sum, hSum]; simp only [C, mul_assoc]
    _ < ε := hδC

private theorem continuous_of_bound_sub (A : Time → ℝ) (D : ℝ≥0)
    (hA : ∀ s t : Time, s ≤ t → ‖A t - A s‖ ≤ (D : ℝ) * ((t : ℝ) - (s : ℝ))) :
    Continuous A := by
  apply (LipschitzWith.of_dist_le_mul (K := D) ?_).continuous
  intro s t
  rcases le_total t s with h | h
  · rw [Real.dist_eq, ← Real.norm_eq_abs, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact hA t s h
  · rw [dist_comm s t, dist_comm (A s) (A t), Real.dist_eq, ← Real.norm_eq_abs, NNReal.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact hA s t h

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable (F : Filtration Time mΩ)

private def weightedMixedMesh (X Y H : Time → Ω → ℝ) (T : Time) (n : ℕ) (p : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2^n), H (martingaleDyadicTime T n j) p *
    (martingaleMeshIncrement X (martingaleDyadicTime T n) j p *
      martingaleMeshIncrement Y (martingaleDyadicTime T n) j p)

omit [IsProbabilityMeasure P] in
private theorem aestronglyMeasurable_weightedMixedMesh (X Y H : Time → Ω → ℝ)
    (hX : StronglyAdapted F X) (hY : StronglyAdapted F Y) (hH : StronglyAdapted F H)
    (T : Time) (n : ℕ) : AEStronglyMeasurable (weightedMixedMesh X Y H T n) P := by
  apply Finset.aestronglyMeasurable_fun_sum
  intro j _
  let g := martingaleDyadicTime T n
  have ha (t : Time) : StronglyMeasurable (X t) := (hX t).mono (F.le t)
  have hb (t : Time) : StronglyMeasurable (Y t) := (hY t).mono (F.le t)
  have hx : StronglyMeasurable (martingaleMeshIncrement X g j) :=
    (ha (g (j+1))).sub (ha (g j))
  have hy : StronglyMeasurable (martingaleMeshIncrement Y g j) :=
    (hb (g (j+1))).sub (hb (g j))
  exact (((hH (g j)).mono (F.le _)).mul (hx.mul hy)).aestronglyMeasurable

/-- Adding any two Lipschitz drift paths to the two continuous coordinates
preserves their weighted mixed covariation limit. -/
theorem tendstoInMeasure_weightedMixedSemimartingaleMesh_of_martingales
    (X Y U V H : Time → Ω → ℝ) (T : Time) (J : Ω → ℝ)
    (hUV : TendstoInMeasure P (fun n p => ∑ j ∈ Finset.range (2^n),
      H (martingaleDyadicTime T n j) p *
        (martingaleMeshIncrement X (martingaleDyadicTime T n) j p *
          martingaleMeshIncrement Y (martingaleDyadicTime T n) j p)) atTop J)
    (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (hYc : ∀ᵐ p ∂P, Continuous (fun t => Y t p))
    (hU : StronglyAdapted F U) (hV : StronglyAdapted F V) (hH : StronglyAdapted F H)
    (L D E : ℝ≥0) (hL : ∀ t p, ‖H t p‖ ≤ (L : ℝ))
    (hD : ∀ᵐ p ∂P, ∀ s t : Time, s ≤ t →
      ‖(U t p - X t p) - (U s p - X s p)‖ ≤ (D : ℝ) * ((t : ℝ) - (s : ℝ)))
    (hE : ∀ᵐ p ∂P, ∀ s t : Time, s ≤ t →
      ‖(V t p - Y t p) - (V s p - Y s p)‖ ≤ (E : ℝ) * ((t : ℝ) - (s : ℝ))) :
    TendstoInMeasure P (fun n p => ∑ j ∈ Finset.range (2^n), H (martingaleDyadicTime T n j) p *
      (martingaleMeshIncrement U (martingaleDyadicTime T n) j p *
        martingaleMeshIncrement V (martingaleDyadicTime T n) j p)) atTop J := by
  let A : Time → Ω → ℝ := fun t p => U t p - X t p
  let B : Time → Ω → ℝ := fun t p => V t p - Y t p
  have hCross (n : ℕ) (p : Ω) : weightedMixedMesh U V H T n p =
      weightedMixedMesh X Y H T n p + weightedMixedMesh A Y H T n p +
        weightedMixedMesh B X H T n p + weightedMixedMesh A B H T n p := by
    simp only [weightedMixedMesh, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [martingaleMeshIncrement, A, B]
    ring
  change TendstoInMeasure P (weightedMixedMesh U V H T) atTop J
  change TendstoInMeasure P (weightedMixedMesh X Y H T) atTop J at hUV
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (aestronglyMeasurable_weightedMixedMesh F U V H hU hV hH T)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hp⟩ := (hUV.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hp, hXc, hYc, hD, hE] with p hp hXcp hYcp hDp hEp
  have hBp := continuous_of_bound_sub (fun t => B t p) E hEp
  have hAY : Tendsto (fun n => weightedMixedMesh A Y H T n p) atTop (𝓝 0) :=
    tendsto_dyadic_weighted_lipschitz_mul_continuous (fun t => Y t p) (fun t => A t p)
      (fun t => H t p) hYcp L D (fun t => hL t p) hDp T
  have hBX : Tendsto (fun n => weightedMixedMesh B X H T n p) atTop (𝓝 0) :=
    tendsto_dyadic_weighted_lipschitz_mul_continuous (fun t => X t p) (fun t => B t p)
      (fun t => H t p) hXcp L E (fun t => hL t p) hEp T
  have hAB : Tendsto (fun n => weightedMixedMesh A B H T n p) atTop (𝓝 0) :=
    tendsto_dyadic_weighted_lipschitz_mul_continuous (fun t => B t p) (fun t => A t p)
      (fun t => H t p) hBp L D (fun t => hL t p) hDp T
  have hψ := (hns.comp hφ).tendsto_atTop
  simp only [hCross]
  simpa only [Function.comp_def, add_zero] using
    (((hp.add (hAY.comp hψ)).add (hBX.comp hψ)).add (hAB.comp hψ))

section Remainder

variable {ι : Type} [Fintype ι]

private theorem vectorTaylorSum_dyadic_eventually_bound (X : Time → (ι → ℝ))
    (hX : Continuous X) (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : Time)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ‖vectorTaylorSum f (fun k => X (martingaleDyadicTime T n k)) (2^n)‖ ≤
        ε * ∑ k ∈ Finset.range (2^n), ∑ i,
          (X (martingaleDyadicTime T n (k+1)) i - X (martingaleDyadicTime T n k) i)^2 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) T)).exists_bound_of_continuousOn
    hX.continuousOn
  obtain ⟨δ, hδ, h⟩ := finite_vector_taylor_uniform_bound f hf (Metric.closedBall 0 C)
    (isCompact_closedBall _ _) (convex_closedBall _ _) ε hε
  filter_upwards [dyadic_path_increments_eventually_small X hX T hδ] with n hn
  apply h (fun k => X (martingaleDyadicTime T n k))
  · intro k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hC _ ⟨bot_le, ((monotone_martingaleDyadicTime T n) hk).trans_eq
      (martingaleDyadicTime_end T n)⟩
  · intro k hk
    rw [dist_comm]
    exact hn k hk

private theorem vectorTaylorSum_dyadic_tendsto_of_quadratic_tendsto (X : Time → (ι → ℝ))
    (hX : Continuous X) (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : Time)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (q : ℝ)
    (hq : Tendsto (fun n => ∑ k ∈ Finset.range (2^(φ n)), ∑ i,
      (X (martingaleDyadicTime T (φ n) (k+1)) i - X (martingaleDyadicTime T (φ n) k) i)^2)
      atTop (𝓝 q)) :
    Tendsto (fun n => vectorTaylorSum f (fun k => X (martingaleDyadicTime T (φ n) k))
      (2^(φ n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M : ℝ := |q| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hqM : q < M := by dsimp [M]; linarith only [le_abs_self q]
  have hr := hφ.eventually
    (vectorTaylorSum_dyadic_eventually_bound X hX f hf T (show 0 < ε / (2 * M) by positivity))
  filter_upwards [hr, hq.eventually (gt_mem_nhds hqM)] with n hn hqn
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  calc
    _ ≤ ε / (2 * M) * _ := hn
    _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hqn.le (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith only [hε]

/-- The second-order vector Taylor remainders vanish in probability along
the dyadic stochastic mesh once the sum of coordinate quadratic variations
has a limit in probability. -/
theorem tendstoInMeasure_vectorTaylorSum_dyadic (X : Time → Ω → ι → ℝ)
    (hXa : ∀ t, StronglyMeasurable (X t))
    (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : Time) (q : Ω → ℝ)
    (hQ : TendstoInMeasure P (fun n p => ∑ k ∈ Finset.range (2^n), ∑ i,
      (X (martingaleDyadicTime T n (k+1)) p i - X (martingaleDyadicTime T n k) p i)^2)
      atTop q) :
    TendstoInMeasure P (fun n p => vectorTaylorSum f (fun k => X (martingaleDyadicTime T n k) p)
      (2^n)) atTop (fun _ => 0) := by
  have hm (n : ℕ) : StronglyMeasurable (fun p => vectorTaylorSum f
      (fun k => X (martingaleDyadicTime T n k) p) (2^n)) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact (vectorTaylorRemainder_continuous f hf).comp_stronglyMeasurable
      ((hXa _).prodMk (hXa _))
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hQa⟩ := (hQ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hQa, hXc] with p hp hc
  exact vectorTaylorSum_dyadic_tendsto_of_quadratic_tendsto (fun t => X t p) hc f hf T
    (ns ∘ φ) (hns.comp hφ).tendsto_atTop (q p) hp

end Remainder

end GLNSpde
