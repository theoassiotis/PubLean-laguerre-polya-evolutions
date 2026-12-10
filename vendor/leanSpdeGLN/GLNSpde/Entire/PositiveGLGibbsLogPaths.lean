import GLNSpde.Entire.PositiveGLISDENonintersection
import GLNSpde.Finite.LogBridgeAvoidanceStability

/-! Logarithmic window projections for the limit in Proposition 2.16. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace GLNSpde
open Draft

/-- A finite consecutive block has no zero coordinate on the window. -/
def positiveLogWindowDomain (l k : ℕ) (a b : Time) : Set (Path UpsilonPlus) :=
  {p | ∀ (i : Fin k) (t : Window a b), 0 < (p t.val).val.1 (l + i.val)}

theorem isOpen_positiveLogWindowDomain (l k : ℕ) (a b : Time) :
    IsOpen (positiveLogWindowDomain l k a b) := by
  have he : positiveLogWindowDomain l k a b = ⋂ i : Fin k,
      {p : Path UpsilonPlus | MapsTo p (Icc a b) {v | 0 < v.val.1 (l+i.val)}} := by
    ext p
    simp only [positiveLogWindowDomain, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i t ht => h i ⟨t, ht⟩, fun h i t => h i t.property⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
      (isOpen_lt continuous_const (glPositiveCoordinate (l+i.val)).continuous)

/-- The genuine logarithmic path projection on the open domain where it is
continuous, extended by zero to define a Borel map on the ambient space. -/
def positiveLogWindow (l k : ℕ) (a b : Time) (p : Path UpsilonPlus) : BridgePaths a b k := by
  classical
  exact if hp : p ∈ positiveLogWindowDomain l k a b then
    fun i => ⟨fun t => logCoordinate p (l + i.val) t.val,
      ((glPositiveCoordinate (l+i.val)).continuous.comp
        (p.continuous.comp continuous_subtype_val)).log (fun t => (hp i t).ne')⟩
    else 0

theorem positiveLogWindow_apply {l k : ℕ} {a b : Time} {p : Path UpsilonPlus}
    (hp : p ∈ positiveLogWindowDomain l k a b) (i : Fin k) (t : Window a b) :
    positiveLogWindow l k a b p i t = logCoordinate p (l+i.val) t.val := by
  rw [positiveLogWindow, dite_eq_left hp]
  rfl

theorem continuousOn_positiveLogWindow (l k : ℕ) (a b : Time) :
    ContinuousOn (positiveLogWindow l k a b) (positiveLogWindowDomain l k a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  let U := positiveLogWindowDomain l k a b
  have h : Continuous (fun q : U × Window a b => (q.1.val q.2.val).val.1 (l+i.val)) :=
    (glPositiveCoordinate (l+i.val)).continuous.comp
      (continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
  have hc := h.log (fun q => (q.1.property i q.2).ne')
  convert hc using 1
  funext q
  exact positiveLogWindow_apply q.1.property i q.2

theorem measurable_positiveLogWindow (l k : ℕ) (a b : Time) :
    Measurable (positiveLogWindow l k a b) := by
  let U := positiveLogWindowDomain l k a b
  apply measurable_of_restrict_of_restrict_compl (isOpen_positiveLogWindowDomain l k a b).measurableSet
  · exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_positiveLogWindow l k a b)).measurable
  · have he : Uᶜ.domRestrict (positiveLogWindow l k a b) = fun _ => 0 := by
      funext p
      change positiveLogWindow l k a b p.val = 0
      exact dite_eq_right p.property
    change Measurable (Uᶜ.domRestrict (positiveLogWindow l k a b))
    rw [he]
    exact measurable_const

/-- A single logarithmic wall is the one-coordinate window projection. -/
def glGibbsWall (p : Path UpsilonPlus) (i : ℕ) (a b : Time) : C(Window a b, ℝ) :=
  positiveLogWindow i 1 a b p 0

theorem glGibbsWall_apply {p : Path UpsilonPlus} {i : ℕ} {a b : Time}
    (h : ∀ t : Window a b, 0 < (p t.val).val.1 i) (t : Window a b) :
    glGibbsWall p i a b t = logCoordinate p i t.val := by
  have hp : p ∈ positiveLogWindowDomain i 1 a b := fun j u => by
    have hj : j.val = 0 := by omega
    simpa only [hj, add_zero] using h u
  simpa only [glGibbsWall, Fin.val_zero, add_zero] using positiveLogWindow_apply hp 0 t



theorem glGibbsStrictAvoidance_iff (p : Path UpsilonPlus)
    (l k : ℕ) (a b : Time)
    (hp : ∀ t : Window a b, ∀ i, 0 < (p t.val).val.1 i) (q : BridgePaths a b k) :
    bridgeStrictAvoidance (glGibbsWall p (l+k) a b)
      (if l = 0 then none else some (glGibbsWall p (l-1) a b)) q ↔ q ∈ avoiding p l k a b := by
  have hwall i t := glGibbsWall_apply (fun u => hp u i) t
  constructor
  · intro h t
    refine ⟨fun i j hij => h.1 i j hij t, ?_, ?_⟩
    · intro i hl
      rw [← hwall]
      exact h.2.2 _ (if_neg hl.ne') i t
    · intro i
      rw [← hwall]
      exact h.2.1 i t
  · intro h
    refine ⟨fun i j hij t => (h t).1 hij, ?_, ?_⟩
    · intro i t
      rw [hwall]
      exact (h t).2.2 i
    · intro u hu i t
      by_cases hl : l = 0
      · rw [if_pos hl] at hu
        contradiction
      · rw [if_neg hl] at hu
        rw [← Option.some.inj hu, hwall]
        exact (h t).2.1 i (Nat.pos_of_ne_zero hl)

/-- A strict enhanced path supplies an explicit continuous block inside
its observed corridor. A support theorem can use this block as its witness. -/
theorem positiveLogWindow_mem_avoiding (p : Path UpsilonPlus) (l k : ℕ) (a b : Time)
    (hp : ∀ t : Time, strictPositive (p t).val.1) :
    positiveLogWindow l k a b p ∈ avoiding p l k a b := by
  have hU : p ∈ positiveLogWindowDomain l k a b := fun i t => (hp t.val).2 _
  intro t
  have hlog (i j : ℕ) (hij : i < j) :
      logCoordinate p j t.val < logCoordinate p i t.val :=
    Real.strictMonoOn_log ((hp t.val).2 j) ((hp t.val).2 i) ((hp t.val).1 hij)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [positiveLogWindow_apply hU]
    exact hlog _ _ (Nat.add_lt_add_left hij l)
  · intro i hl
    rw [positiveLogWindow_apply hU]
    exact hlog _ _ (by omega)
  · intro i
    rw [positiveLogWindow_apply hU]
    exact hlog _ _ (Nat.add_lt_add_left i.isLt l)

/-- Weak convergence passes through the finite window projection if the
limiting law is supported on paths positive on that window. -/
theorem tendsto_positiveLogWindowLaw {μN : ℕ → PathLaw UpsilonPlus} {μ : PathLaw UpsilonPlus}
    (h : Tendsto μN atTop (𝓝 μ)) (l k : ℕ) (a b : Time)
    (hpos : ∀ᵐ p ∂(μ : Measure (Path UpsilonPlus)), p ∈ positiveLogWindowDomain l k a b) :
    Tendsto (fun n => (μN n).map (positiveLogWindow l k a b)) atTop
      (𝓝 (μ.map (positiveLogWindow l k a b))) := by
  let U := positiveLogWindowDomain l k a b
  let L := positiveLogWindow l k a b
  have hL := measurable_positiveLogWindow l k a b
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  have hO : IsOpen (U ∩ L ⁻¹' G) :=
    (continuousOn_positiveLogWindow l k a b).isOpen_inter_preimage
      (isOpen_positiveLogWindowDomain l k a b) hG
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hL hG.measurableSet]
  rw [← Measure.measure_inter_eq_of_ae hpos (s := L ⁻¹' G)]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hO).trans ?_
  exact Filter.liminf_le_liminf (Eventually.of_forall fun n =>
    measure_mono (inter_subset_right : U ∩ L ⁻¹' G ⊆ L ⁻¹' G))

/-- The normalized finite log paths converge in every finite window to the
log paths of the actual strict-start GL boundary law. -/
theorem tendsto_glBoundaryPositiveLogWindowLaw (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1) (x : (n : ℕ) → WPlus (n+1))
    (hx : Tendsto (fun n => positiveEmbedding (x n).val) atTop (𝓝 v.val))
    (l k : ℕ) (a b : Time) :
    Tendsto (fun n => (glFiniteEnhancedLaw (closedGLFiniteLaw θ (x n))).map
      (positiveLogWindow l k a b)) atTop
      (𝓝 ((glBoundaryPathFamily θ v).map (positiveLogWindow l k a b))) := by
  obtain ⟨μN, hgraph, hμ⟩ := (glBoundaryPathFamily_spec θ).2 v x hx
  have hμ' := hμ.congr (fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n))
  exact tendsto_positiveLogWindowLaw hμ' l k a b
    ((proposition25_strict θ v hv).mono fun p hp i t => (hp t.val).2 (l+i.val))

end GLNSpde
