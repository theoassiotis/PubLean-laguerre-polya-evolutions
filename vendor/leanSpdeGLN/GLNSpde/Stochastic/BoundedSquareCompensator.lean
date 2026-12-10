import GLNSpde.Stochastic.ContinuousMartingaleQuadraticMesh
import MatrixBougerol.CanonicalItoTimeShiftBase

/-! Monotonicity of a Lipschitz square compensator derived from the
martingale identities and the nonnegative dyadic quadratic sums. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde

open ISDE LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift

local notation "Time" => ℝ≥0

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration Time mΩ}

/-- A bounded continuous martingale's dyadic quadratic sums identify
its square compensator increment under a Lipschitz bound. -/
theorem tendstoInMeasure_squareMesh_of_lipschitz_compensator
    (X A : Time → Ω → ℝ) (hX : Martingale X F P)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (C K : ℝ≥0) (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ))
    (hA : ∀ p (s t : Time), s ≤ t → ‖A t p - A s p‖ ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ)))
    (T : Time) :
    TendstoInMeasure P (fun n p => ∑ j ∈ Finset.range (2^n),
      (martingaleMeshIncrement X (martingaleDyadicTime T n) j p)^2)
      atTop (fun p => A T p - A 0 p) := by
  let R (n : ℕ) (p : Ω) := ∑ j ∈ Finset.range (2^n),
    (martingaleMeshIncrement X (martingaleDyadicTime T n) j p)^2
  have hEq (n : ℕ) (p : Ω) :
      R n p - (A T p - A 0 p) = weightedMixedMartingaleMeshError X X A (fun _ _ => 1) T n p := by
    simp only [weightedMixedMartingaleMeshError, one_mul, ← pow_two, Finset.sum_sub_distrib, R]
    have hTel := Finset.sum_range_sub (fun j => A (martingaleDyadicTime T n j) p) (2^n)
    change _ = _ - ∑ j ∈ Finset.range (2^n),
      (A (martingaleDyadicTime T n (j+1)) p - A (martingaleDyadicTime T n j) p)
    rw [hTel, martingaleDyadicTime_end, martingaleDyadicTime_zero]
  obtain ⟨hMem, hLim⟩ := squareMartingaleMeshError_spec_of_lipschitz F X A hX hXA hXc
    C K hXb hA T
  apply real_tendstoInMeasure_of_mean_square_tendsto
  · intro n
    exact (memLp_congr_ae (ae_of_all _ (hEq n))).mpr (hMem n)
  · change Tendsto (fun n => ∫ p, (R n p - (A T p - A 0 p))^2 ∂P) atTop (𝓝 0)
    simp only [hEq]
    exact hLim

private theorem ae_squareCompensator_increment_nonnegative
    (X A : Time → Ω → ℝ) (hX : Martingale X F P)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (C K : ℝ≥0) (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ))
    (hA : ∀ p (s t : Time), s ≤ t → ‖A t p - A s p‖ ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ)))
    {s t : Time} (hst : s ≤ t) :
    ∀ᵐ p ∂P, A s p ≤ A t p := by
  let Y (u : Time) := X (s+u)
  let B (u : Time) := A (s+u)
  have hY : Martingale Y (shiftedFiltration F s) P :=
    ⟨fun t => hX.1 (s+t), fun u v huv => hX.2 (s+u) (s+v) (add_le_add le_rfl huv)⟩
  have hYB : Martingale (fun u p => Y u p * Y u p - B u p) (shiftedFiltration F s) P :=
    ⟨fun t => hXA.1 (s+t), fun u v huv => hXA.2 (s+u) (s+v) (add_le_add le_rfl huv)⟩
  have hYc : ∀ᵐ p ∂P, Continuous (fun u => Y u p) :=
    hXc.mono fun _ hp => hp.comp (continuous_const.add continuous_id)
  have hB (p : Ω) (u v : Time) (huv : u ≤ v) :
      ‖B v p - B u p‖ ≤ (K : ℝ) * ((v : ℝ) - (u : ℝ)) := by
    have h := hA p (s+u) (s+v) (add_le_add le_rfl huv)
    have he : ((s+v : Time) : ℝ) - ((s+u : Time) : ℝ) = (v : ℝ) - (u : ℝ) := by
      simp only [NNReal.coe_add]
      ring
    rw [he] at h
    exact h
  obtain ⟨φ, _, hlim⟩ :=
    (tendstoInMeasure_squareMesh_of_lipschitz_compensator Y B hY hYB hYc C K
      (fun u p => hXb (s+u) p) hB (t-s)).exists_seq_tendsto_ae
  filter_upwards [hlim] with p hp
  have hn : 0 ≤ B (t-s) p - B 0 p :=
    ge_of_tendsto' hp fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : s+(t-s) = t := by rw [add_comm, tsub_add_cancel_of_le hst]
  exact sub_nonneg.mp (by simpa only [B, hT, add_zero] using hn)

private theorem continuous_of_squareCompensator_bound (A : Time → ℝ) (K : ℝ≥0)
    (hA : ∀ s t : Time, s ≤ t → ‖A t - A s‖ ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ))) :
    Continuous A := by
  apply (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
  intro s t
  rcases le_total t s with h | h
  · rw [Real.dist_eq, ← Real.norm_eq_abs, NNReal.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact hA t s h
  · rw [dist_comm s t, dist_comm (A s) (A t), Real.dist_eq, ← Real.norm_eq_abs, NNReal.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact hA s t h

/-- The square compensator of a bounded continuous martingale is
almost surely increasing when its primitive has a uniform Lipschitz
bound. The conclusion holds simultaneously for every pair of times. -/
theorem ae_monotone_squareCompensator_of_lipschitz
    (X A : Time → Ω → ℝ) (hX : Martingale X F P)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (C K : ℝ≥0) (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ))
    (hA : ∀ p (s t : Time), s ≤ t → ‖A t p - A s p‖ ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ))) :
    ∀ᵐ p ∂P, Monotone (fun t => A t p) := by
  let d := TopologicalSpace.denseSeq Time
  have hGrid (i j : ℕ) : ∀ᵐ p ∂P, d i ≤ d j → A (d i) p ≤ A (d j) p := by
    by_cases hd : d i ≤ d j
    · exact (ae_squareCompensator_increment_nonnegative X A hX hXA hXc C K hXb hA hd).mono
        fun _ hp _ => hp
    · exact ae_of_all _ fun _ h => (hd h).elim
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hGrid i))] with p hp
  have hAc : Continuous (fun t => A t p) :=
    continuous_of_squareCompensator_bound _ K (hA p)
  intro s t hst
  by_contra! hA'
  have hst' : s < t := lt_of_le_of_ne hst (fun h => (h ▸ hA').false)
  let U : Set (Time × Time) := {q | q.1 < q.2 ∧ A q.2 p < A q.1 p}
  have hU : IsOpen U := (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt (hAc.comp continuous_snd) (hAc.comp continuous_fst))
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Time
  obtain ⟨⟨i,j⟩, hij⟩ := (hd.prodMap hd).exists_mem_open hU ⟨(s,t), hst', hA'⟩
  exact hij.2.not_ge (hp i j hij.1.le)

end GLNSpde
