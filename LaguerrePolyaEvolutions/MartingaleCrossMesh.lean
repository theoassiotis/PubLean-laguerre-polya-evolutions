module

public import LaguerrePolyaEvolutions.MartingaleMeshConvergence

/-! Mixed quadratic variations for the actual compensated-product tests.
Polarisation keeps the full cross term in the reciprocal Itô formula. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft LaguerreGeneral.Internal

/-- The predictable weighted cross errors converge to zero in measure. The
compensator for `M * N` is specified independently of the two diagonal ones. -/
theorem weighted_compensated_cross_mesh_tendstoInMeasure
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M N B C A : Process Ω ℝ}
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hB : Martingale (fun t => M t * M t - B t) F P)
    (hC : Martingale (fun t => N t * N t - C t) F P)
    (hA : Martingale (fun t => M t * N t - A t) F P) (T : Time)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    {U V L K : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hMb : ∀ t, ∀ᵐ ω ∂P, |M t ω| ≤ U) (hNb : ∀ t, ∀ᵐ ω ∂P, |N t ω| ≤ U)
    (hBb : ∀ t, ∀ᵐ ω ∂P, |B t ω| ≤ V) (hCb : ∀ t, ∀ᵐ ω ∂P, |C t ω| ≤ V)
    (hAb : ∀ t, ∀ᵐ ω ∂P, |A t ω| ≤ V)
    (hBL : ∀ s t : Time, ∀ᵐ ω ∂P, |B t ω - B s ω| ≤ L * |(t : ℝ) - (s : ℝ)|)
    (hCL : ∀ s t : Time, ∀ᵐ ω ∂P, |C t ω - C s ω| ≤ L * |(t : ℝ) - (s : ℝ)|)
    (hAL : ∀ s t : Time, ∀ᵐ ω ∂P, |A t ω - A s ω| ≤ L * |(t : ℝ) - (s : ℝ)|)
    (W : ℕ → ℕ → Ω → ℝ) (hW : ∀ n j, StronglyMeasurable[F (uniformItoTime T n j)] (W n j))
    (hWb : ∀ n j, ∀ᵐ ω ∂P, |W n j ω| ≤ K) :
    TendstoInMeasure P (fun n ω => ∑ j ∈ Finset.range (n + 1), W n j ω *
      ((M (uniformItoTime T n (j + 1)) ω - M (uniformItoTime T n j) ω) *
       (N (uniformItoTime T n (j + 1)) ω - N (uniformItoTime T n j) ω) -
       (A (uniformItoTime T n (j + 1)) ω - A (uniformItoTime T n j) ω))) atTop (fun _ => 0) := by
  let Δ (X : Process Ω ℝ) (n j : ℕ) (ω : Ω) :=
    X (uniformItoTime T n (j + 1)) ω - X (uniformItoTime T n j) ω
  let Q (X Y D : Process Ω ℝ) (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (n + 1),
    W n j ω * (Δ X n j ω * Δ Y n j ω - Δ D n j ω)
  let S := M + N
  let Z := B + C + (2 : ℝ) • A
  have hS : Martingale S F P := hM.add hN
  have hZ : Martingale (fun t => S t * S t - Z t) F P := by
    convert ((hB.add hC).add (hA.smul (2 : ℝ))) using 1
    funext t ω
    simp only [S, Z, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω) := by
    filter_upwards [hMc, hNc] with ω hm hn
    exact hm.add hn
  have hSb (t : Time) : ∀ᵐ ω ∂P, |S t ω| ≤ 2 * U := by
    filter_upwards [hMb t, hNb t] with ω hm hn
    change |M t ω + N t ω| ≤ _
    exact (abs_add_le _ _).trans (by linarith)
  have habs (x y z : ℝ) : |x + y + 2 * z| ≤ |x| + |y| + 2 * |z| := by
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hZb (t : Time) : ∀ᵐ ω ∂P, |Z t ω| ≤ 4 * V := by
    filter_upwards [hBb t, hCb t, hAb t] with ω hb hc ha
    exact (habs (B t ω) (C t ω) (A t ω)).trans (by linarith)
  have hZL (s t : Time) : ∀ᵐ ω ∂P,
      |Z t ω - Z s ω| ≤ (4 * L) * |(t : ℝ) - (s : ℝ)| := by
    filter_upwards [hBL s t, hCL s t, hAL s t] with ω hb hc ha
    have he : Z t ω - Z s ω = (B t ω - B s ω) + (C t ω - C s ω) + 2 * (A t ω - A s ω) := by
      simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact (habs _ _ _).trans (by linarith)
  have hDiag (X D : Process Ω ℝ) (hX : Martingale X F P)
      (hD : Martingale (fun t => X t * X t - D t) F P)
      (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) {u v l : ℝ}
      (hu : 0 ≤ u) (hv : 0 ≤ v) (hXb : ∀ t, ∀ᵐ ω ∂P, |X t ω| ≤ u)
      (hDb : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ v)
      (hDL : ∀ s t : Time, ∀ᵐ ω ∂P, |D t ω - D s ω| ≤ l * |(t : ℝ) - (s : ℝ)|) :
      TendstoInMeasure P (Q X X D) atTop (fun _ => 0) := by
    simpa only [Q, Δ, pow_two] using
      weighted_compensated_mesh_tendstoInMeasure hX hD T hc hu hv hK hXb hDb hDL W hW hWb
  have hz := hDiag S Z hS hZ hSc (by positivity) (by positivity) hSb hZb hZL
  have hb := hDiag M B hM hB hMc hU hV hMb hBb hBL
  have hc := hDiag N C hN hC hNc hU hV hNb hCb hCL
  have hpol (n : ℕ) (ω : Ω) : Q M N A n ω = (Q S S Z n ω - Q M M B n ω - Q N N C n ω) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    simp only [Q, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Δ, S, Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAm (t : Time) : Measurable (A t) := by
    rw [show A t = M t * N t - (M t * N t - A t) from by abel]
    exact ((((hM.stronglyAdapted t).mono (F.le t)).mul
      ((hN.stronglyAdapted t).mono (F.le t))).sub ((hA.stronglyAdapted t).mono (F.le t))).measurable
  have hQm (n : ℕ) : AEStronglyMeasurable (Q M N A n) P := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_sum
    intro i _
    have hΔ (X : Process Ω ℝ) (hX : ∀ t, Measurable (X t)) : Measurable (Δ X n i) :=
      (hX _).sub (hX _)
    have hm (t : Time) : Measurable (M t) := ((hM.stronglyAdapted t).mono (F.le t)).measurable
    have hn (t : Time) : Measurable (N t) := ((hN.stronglyAdapted t).mono (F.le t)).measurable
    exact ((hW n i).mono (F.le _)).measurable.mul (((hΔ M hm).mul (hΔ N hn)).sub (hΔ A hAm))
  change TendstoInMeasure P (Q M N A) atTop _
  apply (exists_seq_tendstoInMeasure_atTop_iff hQm).mpr
  intro ns hns
  obtain ⟨r, hr, hz⟩ := (hz.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨s, hs, hb⟩ := (hb.comp (hns.comp hr).tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨t, ht, hc⟩ := (hc.comp ((hns.comp hr).comp hs).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r ∘ s ∘ t, hr.comp (hs.comp ht), ?_⟩
  filter_upwards [hz, hb, hc] with ω hzω hbω hcω
  have hz' := hzω.comp (hs.comp ht).tendsto_atTop
  have hb' := hbω.comp ht.tendsto_atTop
  simpa only [hpol, Function.comp_def, sub_zero, zero_div] using ((hz'.sub hb').sub hcω).div_const 2

end LaguerrePolyaEvolutions
