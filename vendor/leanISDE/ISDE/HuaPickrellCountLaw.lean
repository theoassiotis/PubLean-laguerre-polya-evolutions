import ISDE.HuaPickrellEquilibriumLift
import ISDE.ParticleCounts

/-! Joint compact-interval counts determine the full ordered signed
particle law. The two signs are handled in the same count vector. -/

open Filter Function MeasureTheory Set
open scoped ENat ENNReal Topology

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

abbrev HuaPickrellCountIndex := Bool × {q : ℚ // 0 < q}

def huaPickrellOrderedRows (ω : Omega) : WPlus × WPlus :=
  (⟨ω.alphaPlus, ω.plus_antitone, ω.plus_nonneg⟩,
    ⟨ω.alphaMinus, ω.minus_antitone, ω.minus_nonneg⟩)

theorem measurable_huaPickrellOrderedRows : Measurable huaPickrellOrderedRows := by
  have hp : Measurable (fun ω : Omega =>
      (⟨ω.alphaPlus, ω.plus_antitone, ω.plus_nonneg⟩ : WPlus)) := measurable_alphaPlus.subtype_mk
  have hm : Measurable (fun ω : Omega =>
      (⟨ω.alphaMinus, ω.minus_antitone, ω.minus_nonneg⟩ : WPlus)) := measurable_alphaMinus.subtype_mk
  exact hp.prodMk hm

def huaPickrellRowAtSign (x : WPlus × WPlus) (negative : Bool) : WPlus :=
  if negative then x.2 else x.1

theorem measurable_huaPickrellRowAtSign (negative : Bool) :
    Measurable (fun x => huaPickrellRowAtSign x negative) := by
  cases negative
  · exact measurable_fst
  · exact measurable_snd

noncomputable def huaPickrellCompactCount (x : WPlus × WPlus) (N : ℕ)
    (p : HuaPickrellCountIndex) : ℕ∞ :=
  countParticlesIoc (p.2.val : ℝ) (N : ℝ) (huaPickrellRowAtSign x p.1)

theorem measurable_huaPickrellCompactCount (N : ℕ) (p : HuaPickrellCountIndex) :
    Measurable (fun x => huaPickrellCompactCount x N p) :=
  (measurable_countParticlesIoc _ _).comp (measurable_huaPickrellRowAtSign p.1)

private noncomputable def tailCounts (x : WPlus × WPlus) (p : HuaPickrellCountIndex) : ℕ∞ :=
  countParticlesAbove (p.2.val : ℝ) (huaPickrellRowAtSign x p.1)

private theorem measurableEmbedding_tailCounts : MeasurableEmbedding tailCounts := by
  have hm : Measurable tailCounts := Measurable.of_eval fun p =>
    (measurable_countParticlesAbove (p.2.val : ℝ)).comp (measurable_huaPickrellRowAtSign p.1)
  apply hm.measurableEmbedding
  intro x y h
  have hb (b : Bool) : huaPickrellRowAtSign x b = huaPickrellRowAtSign y b := by
    let a := huaPickrellRowAtSign x b
    let c := huaPickrellRowAtSign y b
    apply Subtype.ext
    funext i
    have htest (q : {q : ℚ // 0 < q}) : (q.val : ℝ) < a.val i ↔ (q.val : ℝ) < c.val i := by
      rw [← natCast_lt_countParticlesAbove_iff, ← natCast_lt_countParticlesAbove_iff]
      change (i : ℕ∞) < tailCounts x (b,q) ↔ (i : ℕ∞) < tailCounts y (b,q)
      rw [h]
    apply le_antisymm
    · by_contra! hgt
      obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn hgt
      have hq : 0 < q := by exact_mod_cast (c.property.2 i).trans_lt hq₀
      exact hq₀.not_ge ((htest ⟨q,hq⟩).mp hq₁).le
    · by_contra! hgt
      obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn hgt
      have hq : 0 < q := by exact_mod_cast (a.property.2 i).trans_lt hq₀
      exact hq₀.not_ge ((htest ⟨q,hq⟩).mpr hq₁).le
  exact Prod.ext (hb false) (hb true)

private theorem eventually_compactCount_eq_tailCount (x : WPlus × WPlus) :
    ∀ᶠ N in atTop, ∀ p, huaPickrellCompactCount x N p = tailCounts x p := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max (x.1.val 0) (x.2.val 0))
  filter_upwards [eventually_ge_atTop n] with N hN
  intro p
  let a := huaPickrellRowAtSign x p.1
  have hmax : a.val 0 ≤ max (x.1.val 0) (x.2.val 0) := by
    cases h : p.1
    · simpa [a, huaPickrellRowAtSign, h] using le_max_left (x.1.val 0) (x.2.val 0)
    · simpa [a, huaPickrellRowAtSign, h] using le_max_right (x.1.val 0) (x.2.val 0)
  have hN' : a.val 0 ≤ (N : ℝ) := hmax.trans (hn.trans (by exact_mod_cast hN))
  have hZero : countParticlesAbove (N : ℝ) a = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_not_gt (fun hj => (not_lt.mpr hN')
      ((natCast_lt_countParticlesAbove_iff (N : ℝ) a 0).mp (by simpa using hj)))
  simp only [huaPickrellCompactCount, tailCounts, ← show a = huaPickrellRowAtSign x p.1 from rfl,
    countParticlesIoc_eq, hZero, tsub_zero]

/-- All joint laws of counts in bounded intervals on both sides determine
the distribution of the two ordered rows. -/
theorem eq_of_joint_huaPickrellCompactCount {μ ν : ProbabilityMeasure (WPlus × WPlus)}
    (h : ∀ (I : Finset HuaPickrellCountIndex) (N : ℕ),
      μ.map (fun x (p : I) => huaPickrellCompactCount x N p.val) =
        ν.map (fun x (p : I) => huaPickrellCompactCount x N p.val)) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measurableEmbedding_tailCounts.map_injective
  let P (I : Finset HuaPickrellCountIndex) : Measure (I → ℕ∞) :=
    (ν.map (fun x (p : I) => tailCounts x p.val)).toMeasure
  have (I : Finset HuaPickrellCountIndex) : IsFiniteMeasure (P I) :=
    inferInstanceAs (IsFiniteMeasure (ν.map (fun x (p : I) => tailCounts x p.val)).toMeasure)
  have hπ (I : Finset HuaPickrellCountIndex) :
      Measurable (I.restrict (π := fun _ => ℕ∞)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have ht (I : Finset HuaPickrellCountIndex) :
      (μ.map (fun x (p : I) => tailCounts x p.val)) =
        ν.map (fun x (p : I) => tailCounts x p.val) := by
    apply ProbabilityMeasure.toMeasure_injective
    ext B hB
    let g : (I → ℕ∞) → ℝ≥0∞ := B.indicator fun _ => 1
    let Y (N : ℕ) (x : WPlus × WPlus) (p : I) := huaPickrellCompactCount x N p.val
    let Z (x : WPlus × WPlus) (p : I) := tailCounts x p.val
    have hg : Measurable g := measurable_const.indicator hB
    have hY (N : ℕ) : Measurable (Y N) :=
      Measurable.of_eval fun p => measurable_huaPickrellCompactCount N p.val
    have hZ : Measurable Z := (hπ I).comp measurableEmbedding_tailCounts.measurable
    have hgLe (z : I → ℕ∞) : g z ≤ 1 := by by_cases hz : z ∈ B <;> simp [g, hz]
    have hlim (m : ProbabilityMeasure (WPlus × WPlus)) :
        Tendsto (fun N => (m.map (Y N)).toMeasure B) atTop (𝓝 ((m.map Z).toMeasure B)) := by
      have hMeq {W : WPlus × WPlus → I → ℕ∞} (hW : Measurable W) :
          (m.map W).toMeasure B = ∫⁻ x, g (W x) ∂m.toMeasure := by
        rw [← lintegral_map hg hW, lintegral_indicator hB, setLIntegral_one]
        rfl
      simp_rw [hMeq (hY _), hMeq hZ]
      apply tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun N => hg.comp (hY N))
      · exact fun N => Eventually.of_forall fun x => hgLe (Y N x)
      · simp
      · exact Eventually.of_forall fun x =>
          (tendsto_const_nhds (x := g (Z x))).congr'
            ((eventually_compactCount_eq_tailCount x).mono fun N hN =>
              (congrArg g (funext fun (p : I) => hN p.val)).symm)
    have hEq (N : ℕ) : (μ.map (Y N)).toMeasure B = (ν.map (Y N)).toMeasure B :=
      congrArg (fun m : ProbabilityMeasure (I → ℕ∞) => m.toMeasure B) (h I N)
    exact tendsto_nhds_unique ((hlim μ).congr hEq) (hlim ν)
  have hμ : IsProjectiveLimit (μ.toMeasure.map tailCounts) P := by
    intro I
    rw [Measure.map_map (hπ I) measurableEmbedding_tailCounts.measurable]
    exact congrArg ProbabilityMeasure.toMeasure (ht I)
  have hν : IsProjectiveLimit (ν.toMeasure.map tailCounts) P := by
    intro I
    rw [Measure.map_map (hπ I) measurableEmbedding_tailCounts.measurable]
    rfl
  exact hμ.unique hν

end ISDE
