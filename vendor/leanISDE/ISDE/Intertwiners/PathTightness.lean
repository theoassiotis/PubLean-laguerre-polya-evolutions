import ISDE.Dynamics
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.UniformSpace.Ascoli

/-! Compact containment and a uniform modulus of continuity imply
tightness on the compact-open space of continuous paths. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ISDE

variable {E : Type*} [TopologicalSpace E]

def pathRangeExit (T : Time) (K : Set E) : Set (Path E) :=
  {p | ∃ t ≤ T, p t ∉ K}

theorem isClosed_compl_pathRangeExit (T : Time) {K : Set E} (hK : IsClosed K) :
    IsClosed (pathRangeExit T K)ᶜ := by
  have he : (pathRangeExit T K)ᶜ = ⋂ (t : Time), ⋂ (_h : t ≤ T), {p : Path E | p t ∈ K} := by
    ext p
    simp [pathRangeExit]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    hK.preimage (continuous_id.eval continuous_const)

variable {F : Type*} [MetricSpace F]

def pathMetricOscillationEvent (T δ : Time) (ε : ℝ) : Set (Path F) :=
  {p | ∃ s t : Time, s ≤ t ∧ t ≤ T ∧ t-s ≤ δ ∧ ε < dist (p t) (p s)}

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- The compact-open tightness criterion for continuous paths, with
compact containment and oscillation estimates on each bounded horizon. -/
theorem isTightMeasureSet_of_pathBounds (S : Set (Measure (Path F)))
    (hRange : ∀ (T : Time) (r : ℝ≥0∞), 0 < r →
      ∃ K : Set F, IsCompact K ∧ ∀ μ ∈ S, μ (pathRangeExit T K) ≤ r)
    (hMod : ∀ (T : Time) (ε : ℝ) (r : ℝ≥0∞), 0 < ε → 0 < r →
      ∃ δ : Time, 0 < δ ∧ ∀ μ ∈ S, μ (pathMetricOscillationEvent T δ ε) ≤ r) :
    IsTightMeasureSet S := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro r hr
  obtain ⟨b,hb,hbSum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hr.ne'
    (fun _ : ℕ => (2:ℝ≥0∞)) (by simp)
  let T (n : ℕ) : Time := (n:Time)+1
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hb' (n : ℕ) : 0 < (b n : ℝ≥0∞) := by exact_mod_cast hb n
  choose K hK hKprob using fun n => hRange (T n) (b n) (hb' n)
  choose δ hδ hδprob using fun n => hMod (T n) (ε n) (b n) (he n) (hb' n)
  let G : Set (Time → F) := {p | ∀ n,
    (∀ t ≤ T n, p t ∈ K n) ∧
    (∀ s t : Time, s ≤ t → t ≤ T n → t-s ≤ δ n → dist (p t) (p s) ≤ ε n)}
  have hGclosed : IsClosed G := by
    have hG : G = ⋂ n, (⋂ t, ⋂ (_h : t ≤ T n), {p : Time → F | p t ∈ K n}) ∩
        (⋂ (s : Time), ⋂ (t : Time), ⋂ (_h : s ≤ t), ⋂ (_h : t ≤ T n), ⋂ (_h : t-s ≤ δ n),
          {p : Time → F | dist (p t) (p s) ≤ ε n}) := by
      ext p
      simp [G]
    rw [hG]
    apply isClosed_iInter
    intro n
    refine (isClosed_iInter fun t => isClosed_iInter fun _ => (hK n).isClosed.preimage
      (continuous_apply t)).inter ?_
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
        ((continuous_apply t).dist (continuous_apply s)) continuous_const
  have hEqui : Equicontinuous (fun p : G => (p : Time → F)) := by
    intro t
    apply Metric.equicontinuousAt_iff_right.mpr
    intro a ha
    have ht : ∀ᶠ n : ℕ in atTop, (t:ℝ) ≤ (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t:ℝ))
    have hε : ∀ᶠ n in atTop, ε n < a :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds ha)
    obtain ⟨n, htn, hεn⟩ := (ht.and hε).exists
    have htn' : t < T n := by
      have h' : (t:ℝ) < (n:ℝ)+1 := by linarith
      exact NNReal.coe_lt_coe.mp (by simpa only [T, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using h')
    have hδ' : 0 < (δ n : ℝ) := by exact_mod_cast hδ n
    filter_upwards [Iio_mem_nhds htn', Metric.ball_mem_nhds t hδ'] with u hun hdu p
    have hdu' : |(u:ℝ)-(t:ℝ)| < (δ n:ℝ) := hdu
    by_cases htu : t ≤ u
    · have hd : u-t ≤ δ n := by
        apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_sub htu]
        exact (le_abs_self _).trans hdu'.le
      rw [dist_comm]
      exact ((p.property n).2 t u htu hun.le hd).trans_lt hεn
    · have hut := le_of_not_ge htu
      have hd : t-u ≤ δ n := by
        apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_sub hut]
        have hh := (neg_le_abs _).trans hdu'.le
        linarith
      exact ((p.property n).2 u t hut htn'.le hd).trans_lt hεn
  have hTime (t : Time) : ∃ n, t ≤ T n := by
    obtain ⟨n,hn⟩ := (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t:ℝ))).exists
    refine ⟨n, ?_⟩
    have h' : (t:ℝ) ≤ (n:ℝ)+1 := by linarith
    exact NNReal.coe_le_coe.mp (by simpa only [T, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using h')
  choose n hn using hTime
  have hGc : IsCompact G := (isCompact_univ_pi (fun t => hK (n t))).of_isClosed_subset
    hGclosed (fun p hp t _ => (hp (n t)).1 t (hn t))
  let A : Set (Path F) := {p | (p : Time → F) ∈ G}
  have hImage : ContinuousMap.toFun '' A = G := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hp
      exact ⟨⟨p,hEqui.continuous ⟨p,hp⟩⟩,hp,rfl⟩
  have hA : IsCompact A := by
    apply ArzelaAscoli.isCompact_of_equicontinuous A (hImage ▸ hGc)
    intro t
    apply Metric.equicontinuousAt_iff_right.mpr
    intro a ha
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (hEqui t) a ha] with u hu p
    exact hu ⟨p.val.toFun, p.property⟩
  refine ⟨A,hA,fun μ hμ => ?_⟩
  have hBad : Aᶜ = ⋃ n, (pathRangeExit (T n) (K n) ∪ pathMetricOscillationEvent (T n) (δ n) (ε n)) := by
    ext p
    simp only [A,G,pathRangeExit,pathMetricOscillationEvent, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_union, not_forall, not_and_or, not_le, exists_prop]
  rw [hBad]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun n => ?_).trans hbSum.le)
  exact (measure_union_le _ _).trans (by
    simpa only [two_mul] using add_le_add (hKprob n μ hμ) (hδprob n μ hμ))

end ISDE
