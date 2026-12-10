import ISDE.Intertwiners.PathObservableModulus
import ISDE.Intertwiners.PathTightness
import Mathlib.Topology.UrysohnsLemma

/-! Finite families of compactly supported tests detect all separated
pairs in a common compact set. Thus scalar moduli and compact containment
give tightness in the state-space path topology. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace ISDE

variable {E : Type*} [MetricSpace E] [LocallyCompactSpace E]

private theorem exists_norm_one_test_separating {x y : E} (hxy : x ≠ y) :
    ∃ f : C₀(E, ℝ), ‖f‖ ≤ 1 ∧ ‖f y - f x‖ = 1 := by
  obtain ⟨g,hx,hy,hK,hg⟩ := exists_continuous_one_zero_of_isCompact
    (s := {x}) (t := {y}) isCompact_singleton isClosed_singleton
    (by simpa only [Set.disjoint_singleton_left, Set.mem_singleton_iff] using hxy)
  let f : C₀(E, ℝ) := ⟨g,hK.is_zero_at_infty⟩
  have hnorm : ‖f‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z => by
      change ‖g z‖ ≤ 1
      rw [Real.norm_of_nonneg (hg z).1]
      exact (hg z).2
  have hx' : f x = 1 := hx (mem_singleton x)
  have hy' : f y = 0 := hy (mem_singleton y)
  exact ⟨f,hnorm,by rw [hx',hy']; norm_num⟩

/-- On a compact set, finitely many norm-one C₀ tests detect separation
by at least `ε`, with a common positive detection threshold. -/
theorem exists_finite_tests_separating_compact {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset C₀(E, ℝ), (∀ f ∈ S, ‖f‖ ≤ 1) ∧
      ∀ x ∈ K, ∀ y ∈ K, ε ≤ dist x y → ∃ f ∈ S, (1/2:ℝ) < ‖f y - f x‖ := by
  classical
  let D : Set (E × E) := (K ×ˢ K) ∩ {p | ε ≤ dist p.1 p.2}
  have hD : IsCompact D := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hDne (p : D) : p.val.1 ≠ p.val.2 := by
    intro h
    have h' := p.property.2
    change ε ≤ dist p.val.1 p.val.2 at h'
    rw [h,dist_self] at h'
    exact (not_le_of_gt hε) h'
  choose f hf hsep using fun p : D => exists_norm_one_test_separating (hDne p)
  let U (p : D) := {y : E × E | (1/2:ℝ) < ‖f p y.2 - f p y.1‖}
  have hU (p : D) : IsOpen (U p) := isOpen_lt continuous_const
    (((f p).continuous.comp continuous_snd).sub ((f p).continuous.comp continuous_fst)).norm
  have hcover (y : E × E) (hy : y ∈ D) : y ∈ ⋃ p, U p := by
    apply mem_iUnion.mpr
    refine ⟨⟨y,hy⟩, ?_⟩
    change (1/2:ℝ) < ‖f ⟨y,hy⟩ y.2 - f ⟨y,hy⟩ y.1‖
    rw [hsep ⟨y,hy⟩]
    norm_num
  obtain ⟨F,hF⟩ := hD.elim_finite_subcover U hU hcover
  refine ⟨F.image f, ?_, ?_⟩
  · intro g hg
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hg
    exact hf p
  · intro x hx y hy hxy
    obtain ⟨p,hp,hUxy⟩ := mem_iUnion₂.mp (hF (show (x,y) ∈ D from ⟨⟨hx,hy⟩,hxy⟩))
    exact ⟨f p,Finset.mem_image_of_mem f hp,hUxy⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Compact containment together with scalar oscillation bounds on norm-one
C₀ tests gives tightness of the continuous state-space paths. -/
theorem isTightMeasureSet_of_pathTestBounds (S : Set (Measure (Path E)))
    (hRange : ∀ (T : Time) (r : ℝ≥0∞), 0 < r →
      ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ S, μ (pathRangeExit T K) ≤ r)
    (hTest : ∀ (f : C₀(E, ℝ)), ‖f‖ ≤ 1 → ∀ (T : Time) (ε : ℝ) (r : ℝ≥0∞),
      0 < ε → 0 < r → ∃ δ : Time, 0 < δ ∧
        ∀ μ ∈ S, μ (pathOscillationEvent f.toContinuousMap T δ ε) ≤ r) :
    IsTightMeasureSet S := by
  classical
  apply isTightMeasureSet_of_pathBounds S hRange
  intro T ε r hε hr
  obtain ⟨b,hb,hSum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hr.ne'
    (fun _ : Unit => (2:ℝ≥0∞)) (by simp)
  let d := b ()
  have hd : 0 < (d:ℝ≥0∞) := by exact_mod_cast hb ()
  have h2d : (d:ℝ≥0∞) + (d:ℝ≥0∞) < r := by simpa [d, two_mul] using hSum
  obtain ⟨K,hK,hKμ⟩ := hRange T d hd
  obtain ⟨L,hL,hSep⟩ := exists_finite_tests_separating_compact hK hε
  let U : Finset C₀(E, ℝ) := insert 0 L
  have hU (u : U) : ‖(u : C₀(E,ℝ))‖ ≤ 1 := by
    rcases Finset.mem_insert.mp u.property with h | h
    · simp [h]
    · exact hL _ h
  letI : Nonempty U := ⟨⟨0, Finset.mem_insert_self _ _⟩⟩
  obtain ⟨a,ha,haSum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hd.ne'
    (fun _ : U => (1:ℝ≥0∞)) (by simp)
  have ha' (f : U) : 0 < (a f:ℝ≥0∞) := by exact_mod_cast ha f
  choose δ hδ hδμ using fun f : U => hTest f.val (hU f) T (1/2) (a f) (by norm_num) (ha' f)
  let m := (Finset.univ : Finset U).inf' Finset.univ_nonempty δ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun f _ => hδ f
  have hmδ (f : U) : m ≤ δ f := Finset.inf'_le δ (Finset.mem_univ f)
  refine ⟨m,hm,fun μ hμ => ?_⟩
  have hCover : pathMetricOscillationEvent T m ε ⊆
      pathRangeExit T K ∪ ⋃ f : U, pathOscillationEvent f.val.toContinuousMap T (δ f) (1/2) := by
    rintro p ⟨s,t,hst,ht,hδ',hDist⟩
    by_cases hp : p ∈ pathRangeExit T K
    · exact Or.inl hp
    have hKp (u : Time) (hu : u ≤ T) : p u ∈ K := by
      by_contra! h
      exact hp ⟨u,hu,h⟩
    obtain ⟨f,hf,hTest⟩ := hSep (p s) (hKp s (hst.trans ht)) (p t) (hKp t ht)
      (by rw [dist_comm]; exact hDist.le)
    let g : U := ⟨f, Finset.mem_insert_of_mem hf⟩
    exact Or.inr (mem_iUnion.mpr ⟨g,s,t,hst,ht,hδ'.trans (hmδ g),hTest⟩)
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans ?_)
  calc
    _ ≤ (d:ℝ≥0∞) + ∑' f : U, μ (pathOscillationEvent f.val.toContinuousMap T (δ f) (1/2)) :=
      add_le_add (hKμ μ hμ) (measure_iUnion_le _)
    _ ≤ (d:ℝ≥0∞) + ∑' f : U, (a f:ℝ≥0∞) := by gcongr; exact hδμ _ μ hμ
    _ ≤ (d:ℝ≥0∞) + (d:ℝ≥0∞) := by gcongr; simpa using haSum.le
    _ ≤ r := h2d.le

end ISDE
