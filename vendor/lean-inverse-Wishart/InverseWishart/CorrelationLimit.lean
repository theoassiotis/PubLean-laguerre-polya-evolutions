module

public import InverseWishart.FactorialRecovery
public import InverseWishart.HardEdgeScaling
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compact correlation-integral convergence in Proposition 4.2. -/

@[expose] public section

open scoped BigOperators Classical Topology ENNReal
open Filter MeasureTheory Set

namespace InverseWishart

open Draft

theorem continuous_laguerreKernel (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    Continuous (fun p : Positive × Positive => laguerreKernel ν N p.1 p.2) := by
  simp only [laguerreKernel_eq_projection ν hν]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_laguerreWavefunction ν hν i).comp continuous_fst).mul
      ((continuous_laguerreWavefunction ν hν i).comp continuous_snd)

theorem continuous_scaledInverseLaguerreKernel (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    Continuous (fun p : Positive × Positive => scaledInverseLaguerreKernel ν N p.1 p.2) := by
  by_cases hN : 0 < N
  · have hn : (0 : ℝ) < N := by exact_mod_cast hN
    let c := 2 / (N : ℝ)
    have hc : 0 < c := div_pos (by norm_num) hn
    let J := fun p : Positive × Positive => c / (p.1.val * p.2.val)
    let T := fun p : Positive × Positive => (reciprocalPositive hc p.1, reciprocalPositive hc p.2)
    have hJ : Continuous J :=
      continuous_const.div ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))
        (fun p => mul_ne_zero p.1.property.ne' p.2.property.ne')
    have hT : Continuous T :=
      ((reciprocalPositive hc).continuous.comp continuous_fst).prodMk
        ((reciprocalPositive hc).continuous.comp continuous_snd)
    have hEq : (fun p : Positive × Positive => scaledInverseLaguerreKernel ν N p.1 p.2) =
        fun p => J p * laguerreKernel ν N (T p).1 (T p).2 :=
      funext fun p => scaledKernel_eq_reciprocal ν hN hc rfl p.1 p.2
    rw [hEq]
    exact hJ.mul ((continuous_laguerreKernel ν hν N).comp hT)
  · simp only [scaledInverseLaguerreKernel, dite_eq_right hN]
    exact continuous_const

private theorem abs_le_abs_sub_add (a b : ℝ) : |a| ≤ |a - b| + |b| := by
  simpa only [sub_add_cancel] using abs_add_le (a - b) b

/-- Local uniform convergence provides a bound on each compact kernel domain. -/
theorem scaledKernel_boundedOnCompact_of_limit (hK : InverseLaguerreKernelLimit)
    (ν : ℝ) (hν : -1 < ν) {S : Set (Positive × Positive)} (hS : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ p ∈ S,
      |scaledInverseLaguerreKernel ν N p.1 p.2| ≤ B := by
  let K := fun N (p : Positive × Positive) => scaledInverseLaguerreKernel ν N p.1 p.2
  let G := fun p : Positive × Positive => inverseBesselKernel ν p.1 p.2
  have h := (Metric.tendstoUniformlyOn_iff.mp (hK ν hν S hS)) 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := h.exists
  obtain ⟨B, hB⟩ := hS.bddAbove_image
    (continuous_scaledInverseLaguerreKernel ν hν N₀).abs.continuousOn
  refine ⟨max B 0 + 2, by positivity, ?_⟩
  filter_upwards [h] with N hN p hp
  have h1 : |G p - K N₀ p| < 1 := by simpa only [Real.dist_eq] using hN₀ p hp
  have h2 : |K N p - G p| < 1 := by simpa only [Real.dist_eq, abs_sub_comm] using hN p hp
  have h3 : |K N₀ p| ≤ max B 0 := (hB (mem_image_of_mem _ hp)).trans (le_max_left ..)
  have h4 := abs_le_abs_sub_add (G p) (K N₀ p)
  have h5 := abs_le_abs_sub_add (K N p) (G p)
  linarith

theorem tendsto_inverseBesselKernel_of_limit (hK : InverseLaguerreKernelLimit)
    (ν : ℝ) (hν : -1 < ν) (x y : Positive) :
    Tendsto (fun N => scaledInverseLaguerreKernel ν N x y) atTop (𝓝 (inverseBesselKernel ν x y)) :=
  (hK ν hν {(x, y)} isCompact_singleton).tendsto_at (mem_singleton _)

/-- Nonnegativity of the finite Gram determinants after reciprocal transport. -/
theorem scaledInverseLaguerreKernelDet_nonneg (ν : ℝ) (hν : -1 < ν)
    {N n : ℕ} (hN : 0 < N) (x : Fin n → Positive) :
    0 ≤ kernelDet (scaledInverseLaguerreKernel ν N) x := by
  let c := 2 / (N : ℝ)
  have hc : 0 < c := div_pos (by norm_num) (by exact_mod_cast hN)
  let T := reciprocalPositivePi n hc x
  let L := Matrix.of fun i j : Fin n => laguerreKernel ν N (T i) (T j)
  have h := det_reciprocalKernel c (fun i => (x i).val) L
  have hL : 0 ≤ L.det := by
    change 0 ≤ kernelDet (laguerreKernel ν N) T
    have he : laguerreKernel ν N = gramKernel (fun i : Fin N => laguerreWavefunction ν i) :=
      funext fun a => funext fun b => laguerreKernel_eq_projection ν hν N a b
    rw [he]
    exact kernelDet_gram_nonneg _ _
  have he : kernelDet (scaledInverseLaguerreKernel ν N) x =
      (Matrix.of (fun i j => (c / ((x i).val * (x j).val)) * L i j)).det := by
    unfold kernelDet
    congr 1
    ext i j
    exact scaledKernel_eq_reciprocal ν hN hc rfl _ _
  rw [he, h]
  exact mul_nonneg (by positivity) hL

theorem inverseBesselKernelDet_nonneg_of_limit (hK : InverseLaguerreKernelLimit)
    (ν : ℝ) (hν : -1 < ν) {r : ℕ} (x : Fin r → Positive) :
    0 ≤ kernelDet (inverseBesselKernel ν) x := by
  have hmat : Tendsto (fun N => Matrix.of
      (fun i j : Fin r => scaledInverseLaguerreKernel ν N (x i) (x j))) atTop
        (𝓝 (Matrix.of fun i j : Fin r => inverseBesselKernel ν (x i) (x j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_inverseBesselKernel_of_limit hK ν hν (x i) (x j)
  apply ge_of_tendsto (continuous_id.matrix_det.continuousAt.tendsto.comp hmat)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact scaledInverseLaguerreKernelDet_nonneg ν hν hN x

theorem measurable_inverseBesselKernel_of_limit (hK : InverseLaguerreKernelLimit)
    (ν : ℝ) (hν : -1 < ν) :
    Measurable (fun p : Positive × Positive => inverseBesselKernel ν p.1 p.2) := by
  apply measurable_of_tendsto_metrizable
    (fun N => (continuous_scaledInverseLaguerreKernel ν hν N).measurable)
  exact tendsto_pi_nhds.mpr fun p => tendsto_inverseBesselKernel_of_limit hK ν hν p.1 p.2

theorem measurable_correlationTest {K : Positive → Positive → ℝ}
    (hK : Measurable (fun p : Positive × Positive => K p.1 p.2))
    {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Measurable φ) :
    Measurable (correlationTest K φ) := by
  apply hφ.mul
  have hm : Measurable (fun x : Fin r → Positive =>
      Matrix.of (fun i j : Fin r => K (x i) (x j))) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    change Measurable (fun x : Fin r → Positive => K (x i) (x j))
    let p : (Fin r → Positive) → Positive × Positive := fun x => (x i, x j)
    have hp : Measurable p := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hK.comp hp
  exact (show Continuous (fun A : Matrix (Fin r) (Fin r) ℝ => A.det) from
    continuous_id.matrix_det).measurable.comp hm

theorem abs_kernelDet_le {r : ℕ} {X : Type*} (K : X → X → ℝ) (x : Fin r → X)
    {B : ℝ} (hB : ∀ i j, |K (x i) (x j)| ≤ B) :
    |kernelDet K x| ≤ (r.factorial : ℝ) * B ^ r := by
  rw [kernelDet, Matrix.det_apply']
  simp only [Matrix.of_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin r), B ^ r := by
      apply Finset.sum_le_sum
      intro σ _
      have hpow : (∏ _ : Fin r, B) = B ^ r := by simp
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod, ← hpow]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hB _ _)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

theorem positiveProductMeasure_compact_lt_top {r : ℕ} {S : Set (Fin r → Positive)}
    (hS : IsCompact S) :
    (Measure.pi fun _ : Fin r => positiveLebesgue) S < ⊤ := by
  have hc : Continuous (@positiveCoordinates r) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let μ := Measure.pi fun _ : Fin r => positiveLebesgue
  have hT := hS.image hc
  have hm := measurableEmbedding_positiveCoordinates r
  calc
    μ S = (μ.map positiveCoordinates) (positiveCoordinates '' S) := by
      rw [hm.map_apply, Set.preimage_image_eq _ hm.injective]
    _ ≤ volume (positiveCoordinates '' S) := by
      rw [map_positiveCoordinates]
      exact Measure.restrict_le_self _
    _ < ⊤ := hT.measure_lt_top

/-- Under the hard-edge input, the compact factorial correlation integrals converge to
the integrals for the inverse-Bessel kernel, with the exact (8/x) normalization. -/
theorem correlationIntegral_tendsto_of_hardEdge (hK : LaguerreHardEdgeLimit)
    (ν : ℝ) (hν : -1 < ν) {r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (correlationTest (inverseBesselKernel ν) φ)
        (Measure.pi fun _ : Fin r => positiveLebesgue) ∧
    Tendsto (fun N => ∫ x, correlationTest (scaledInverseLaguerreKernel ν N) φ x
      ∂(Measure.pi fun _ : Fin r => positiveLebesgue)) atTop
        (𝓝 (∫ x, correlationTest (inverseBesselKernel ν) φ x
          ∂(Measure.pi fun _ : Fin r => positiveLebesgue))) := by
  have hk := inverseLaguerreKernelLimit_of_hardEdge hK
  let S := tsupport φ
  let C : Set (Positive × Positive) :=
    ⋃ i : Fin r, ⋃ j : Fin r, (fun x : Fin r → Positive => (x i, x j)) '' S
  have hC : IsCompact C :=
    isCompact_iUnion fun i => isCompact_iUnion fun j =>
      hs.image ((continuous_apply i).prodMk (continuous_apply j))
  obtain ⟨B, hB, hKbd⟩ := scaledKernel_boundedOnCompact_of_limit hk ν hν hC
  obtain ⟨A₀, hA₀⟩ := hs.bddAbove_image hφ.norm.continuousOn
  let A := max A₀ 0
  let μ := Measure.pi fun _ : Fin r => positiveLebesgue
  let D := S.indicator (fun _ => A * ((r.factorial : ℝ) * B ^ r))
  have hm (N : ℕ) : Measurable (correlationTest (scaledInverseLaguerreKernel ν N) φ) :=
    measurable_correlationTest (continuous_scaledInverseLaguerreKernel ν hν N).measurable hφ.measurable
  have hm' : Measurable (correlationTest (inverseBesselKernel ν) φ) :=
    measurable_correlationTest (measurable_inverseBesselKernel_of_limit hk ν hν) hφ.measurable
  have hi : Integrable D μ := by
    have h : IntegrableOn (fun _ : Fin r → Positive => A * ((r.factorial : ℝ) * B ^ r)) S μ :=
      integrableOn_const (positiveProductMeasure_compact_lt_top hs).ne
    exact h.integrable_indicator hs.isClosed.measurableSet
  have hb : ∀ᶠ N in atTop, ∀ x, ‖correlationTest (scaledInverseLaguerreKernel ν N) φ x‖ ≤ D x := by
    filter_upwards [hKbd] with N hN x
    by_cases hx : x ∈ S
    · have hdet := abs_kernelDet_le (scaledInverseLaguerreKernel ν N) x
        (fun i j => hN (x i, x j) (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_image_of_mem _ hx⟩⟩))
      have hA : ‖φ x‖ ≤ A := (hA₀ (mem_image_of_mem _ hx)).trans (le_max_left ..)
      change ‖φ x * kernelDet (scaledInverseLaguerreKernel ν N) x‖ ≤ D x
      change ‖φ x * kernelDet (scaledInverseLaguerreKernel ν N) x‖ ≤ S.indicator _ x
      rw [norm_mul, Real.norm_eq_abs (kernelDet _ _), indicator_of_mem hx]
      exact mul_le_mul hA hdet (abs_nonneg _) (le_max_right ..)
    · have hz : φ x = 0 := by
        by_contra he
        exact hx (subset_tsupport _ he)
      simp [correlationTest, hz, D, indicator_of_notMem hx]
  have hl (x : Fin r → Positive) :
      Tendsto (fun N => correlationTest (scaledInverseLaguerreKernel ν N) φ x) atTop
        (𝓝 (correlationTest (inverseBesselKernel ν) φ x)) := by
    have hmat : Tendsto (fun N => Matrix.of
        (fun i j : Fin r => scaledInverseLaguerreKernel ν N (x i) (x j))) atTop
          (𝓝 (Matrix.of fun i j : Fin r => inverseBesselKernel ν (x i) (x j))) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        tendsto_inverseBesselKernel_of_limit hk ν hν (x i) (x j)
    exact ((continuous_id.matrix_det.continuousAt.tendsto.comp hmat).const_mul (φ x))
  refine ⟨hi.mono hm'.aestronglyMeasurable (Eventually.of_forall fun x => ?_), ?_⟩
  · have he : ‖correlationTest (inverseBesselKernel ν) φ x‖ ≤ D x :=
      le_of_tendsto (hl x).norm (hb.mono fun _ hn => hn x)
    exact he.trans (le_abs_self _)
  · exact tendsto_integral_filter_of_dominated_convergence D
      (Eventually.of_forall fun N => (hm N).aestronglyMeasurable)
      (hb.mono fun _ hn => Eventually.of_forall hn) hi (Eventually.of_forall hl)

end InverseWishart
