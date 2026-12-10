module

public import OrbitalBeta.Foundations.OrbitalPrefixTopology
public import Mathlib.MeasureTheory.Measure.Tight

/-! Compact interlacing fibers and tightness of finite prefix laws from
tightness of their final-row marginals. These results use only the weak
chamber ordering and interlacing; no boundary classification is needed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace OrbitalBeta.Foundations
open Draft

/-- The compact coordinate interval box in a weak decreasing row chamber. -/
def rowIntervalBox (N : ℕ) (l u : ℝ) : Set (Row N) :=
  Subtype.val ⁻¹' Icc (fun _ => l) (fun _ => u)

theorem isCompact_rowIntervalBox (N : ℕ) (l u : ℝ) :
    IsCompact (rowIntervalBox N l u) :=
  (isClosed_row N).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc

/-- A finite prefix box restricts every entry of every row to the same interval. -/
def prefixIntervalBox : (N : ℕ) → ℝ → ℝ → Set (OrbitalPrefix N)
  | 0, _, _ => univ
  | N+1, l, u => prefixIntervalBox N l u ×ˢ rowIntervalBox (N+1) l u

theorem isCompact_prefixIntervalBox : ∀ (N : ℕ) (l u : ℝ),
    IsCompact (prefixIntervalBox N l u)
  | 0, _, _ => isCompact_univ
  | N+1, l, u => (isCompact_prefixIntervalBox N l u).prod (isCompact_rowIntervalBox (N+1) l u)

/-- Adjacent interlacing is closed in the finite product topology. -/
theorem isClosed_prefixInterlaces : (N : ℕ) →
    IsClosed {p : OrbitalPrefix N | PrefixInterlaces N p}
  | 0 => isClosed_univ
  | 1 => isClosed_univ
  | n+2 =>
      ((isClosed_prefixInterlaces (n+1)).preimage continuous_fst).inter
        ((isClosed_interlaces (n+1)).preimage
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

/-- Every lower entry lies between any common bounds on the final-row entries. -/
theorem prefixInterlaces_mem_intervalBox : ∀ (n : ℕ) (p : OrbitalPrefix (n+1)) (l u : ℝ),
    PrefixInterlaces (n+1) p → p.2 ∈ rowIntervalBox (n+1) l u →
      p ∈ prefixIntervalBox (n+1) l u := by
  intro n
  induction n with
  | zero =>
      intro p l u _ hp
      exact ⟨mem_univ _, hp⟩
  | succ n ih =>
      intro p l u hp htop
      have hlower : p.1.2 ∈ rowIntervalBox (n+1) l u := by
        constructor <;> intro i
        · exact (htop.1 i.succ).trans (hp.2 i).1
        · exact (hp.2 i).2.trans (htop.2 i.castSucc)
      exact ⟨ih p.1 l u hp.1 hlower, htop⟩

/-- Interlacing prefixes over a compact set of final rows form a compact set.
Repeated coordinates and arbitrary weak decreasing final rows are allowed. -/
theorem isCompact_interlacingPrefix_top_mem (n : ℕ) {C : Set (Row (n+1))}
    (hC : IsCompact C) :
    IsCompact {p : OrbitalPrefix (n+1) | PrefixInterlaces (n+1) p ∧ p.2 ∈ C} := by
  have hlo : Continuous (fun b : Row (n+1) => b.val (Fin.last n)) :=
    (continuous_apply (Fin.last n)).comp continuous_subtype_val
  have hhi : Continuous (fun b : Row (n+1) => b.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  obtain ⟨l, hl⟩ := (hC.image hlo).bddBelow
  obtain ⟨u, hu⟩ := (hC.image hhi).bddAbove
  apply (isCompact_prefixIntervalBox (n+1) l u).of_isClosed_subset
    ((isClosed_prefixInterlaces (n+1)).inter (hC.isClosed.preimage continuous_snd))
  intro p hp
  apply prefixInterlaces_mem_intervalBox n p l u hp.1
  constructor <;> intro i
  · exact (hl (mem_image_of_mem _ hp.2)).trans (p.2.property (Fin.le_last i))
  · exact (p.2.property (Fin.zero_le i)).trans (hu (mem_image_of_mem _ hp.2))

/-- A family of interlacing finite-prefix measures is tight as soon as its
final-row pushforwards are tight. No mass bound or probability hypothesis is
needed for this implication. -/
theorem isTightMeasureSet_prefix_of_top (n : ℕ)
    (S : Set (Measure (OrbitalPrefix (n+1))))
    (hS : ∀ μ ∈ S, ∀ᵐ p ∂μ, PrefixInterlaces (n+1) p)
    (htop : IsTightMeasureSet (Measure.map Prod.snd '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htop ⊢
  intro ε hε
  obtain ⟨C, hC, hmass⟩ := htop ε hε
  let K : Set (OrbitalPrefix (n+1)) :=
    {p | PrefixInterlaces (n+1) p ∧ p.2 ∈ C}
  refine ⟨K, isCompact_interlacingPrefix_top_mem n hC, fun μ hμ => ?_⟩
  have hle : μ Kᶜ ≤ μ (Prod.snd ⁻¹' Cᶜ) := by
    apply measure_mono_ae
    filter_upwards [hS μ hμ] with p hp
    intro hpK
    exact fun hpC => hpK ⟨hp, hpC⟩
  rw [← Measure.map_apply measurable_snd hC.measurableSet.compl] at hle
  exact hle.trans (hmass _ (mem_image_of_mem _ hμ))

/-- Indexed-family version of the compact-fiber tightness criterion. -/
theorem isTightMeasureSet_range_prefix_of_top {ι : Type*} (n : ℕ)
    (μ : ι → Measure (OrbitalPrefix (n+1)))
    (hμ : ∀ i, ∀ᵐ p ∂μ i, PrefixInterlaces (n+1) p)
    (htop : IsTightMeasureSet (range fun i => Measure.map Prod.snd (μ i))) :
    IsTightMeasureSet (range μ) := by
  apply isTightMeasureSet_prefix_of_top n (range μ)
  · rintro _ ⟨i, rfl⟩
    exact hμ i
  · have heq : Measure.map Prod.snd '' range μ = range fun i => Measure.map Prod.snd (μ i) := by
      ext ρ
      simp only [mem_image, mem_range, exists_exists_eq_and]
    rw [heq]
    exact htop

end OrbitalBeta.Foundations
