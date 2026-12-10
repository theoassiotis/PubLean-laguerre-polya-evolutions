module

public import OV.ComposedLinks

/-!
# Finite orbital distributions

Assiotis–Najnudel Definitions 1.3–1.4. A finite collection of rows is represented
by a nested product, with its largest row first. Interlacing is an almost-sure
support theorem for the constructed laws, rather than an assumption on the
ambient product. The empty zeroth row makes induction uniform.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace OV.Orbital

/-- Raw row collections through level `N`, including the unique empty row. -/
abbrev Rows : ℕ → Type
  | 0 => Tuple 0
  | N + 1 => Tuple (N + 1) × Rows N

namespace Rows

@[reducible] instance measurableSpace : (N : ℕ) → MeasurableSpace (Rows N)
  | 0 => inferInstanceAs (MeasurableSpace (Tuple 0))
  | N + 1 => @Prod.instMeasurableSpace _ _ inferInstance (measurableSpace N)

/-- Largest row in a finite collection. -/
def top : (N : ℕ) → Rows N → Tuple N
  | 0 => id
  | _ + 1 => Prod.fst

theorem measurable_top (N : ℕ) : Measurable (top N) := by
  cases N
  · exact measurable_id
  · exact measurable_fst

/-- Every adjacent pair interlaces. -/
def Interlacing : (N : ℕ) → Rows N → Prop
  | 0, _ => True
  | N + 1, r => Interlaces (top N r.2) r.1 ∧ Interlacing N r.2

theorem measurableSet_interlacing (N : ℕ) : MeasurableSet {r | Interlacing N r} := by
  induction N with
  | zero => exact MeasurableSet.univ
  | succ N ih =>
    change MeasurableSet {r : Tuple (N + 1) × Rows N |
      Interlaces (top N r.2) r.1 ∧ Interlacing N r.2}
    change MeasurableSet ({r : Tuple (N + 1) × Rows N |
      Interlaces (top N r.2) r.1} ∩ Prod.snd ⁻¹' {r | Interlacing N r})
    refine MeasurableSet.inter ?_ (measurable_snd ih)
    simp only [Interlaces, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_le ((Tuple.measurable_entry i).comp
      ((measurable_top N).comp measurable_snd))
      ((Tuple.measurable_entry i.castSucc).comp measurable_fst)).inter
        (measurableSet_le ((Tuple.measurable_entry i.succ).comp measurable_fst)
          ((Tuple.measurable_entry i).comp ((measurable_top N).comp measurable_snd)))

end Rows

namespace Rows

/-- Keep exactly the rows through level `K`. -/
def restrict : (N K : ℕ) → K ≤ N → Rows N → Rows K
  | 0, 0, _, r => r
  | 0, K + 1, h, _ => False.elim (by omega)
  | N + 1, K, h, r => if he : K = N + 1 then he ▸ r
      else restrict N K (by omega) r.2

@[simp] theorem restrict_self (N : ℕ) : restrict N N le_rfl = id := by
  cases N <;> funext r <;> simp [restrict]

theorem restrict_succ {K N : ℕ} (h : K ≤ N) :
    restrict (N + 1) K (h.trans (Nat.le_succ N)) = restrict N K h ∘ Prod.snd := by
  funext r
  simp [restrict, show K ≠ N + 1 by omega]

theorem measurable_restrict {K N : ℕ} (h : K ≤ N) : Measurable (restrict N K h) := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst K
    simpa using measurable_id (α := Rows 0)
  | succ N ih =>
    by_cases he : K = N + 1
    · subst K
      simpa using measurable_id (α := Rows (N + 1))
    · rw [restrict_succ (by omega : K ≤ N)]
      exact (ih (by omega)).comp measurable_snd

/-- Restricting in two stages is the same as restricting directly. -/
theorem restrict_comp {K M N : ℕ} (hKM : K ≤ M) (hMN : M ≤ N) :
    restrict M K hKM ∘ restrict N M hMN = restrict N K (hKM.trans hMN) := by
  induction N with
  | zero =>
    have : M = 0 := by omega
    subst M
    simp
  | succ N ih =>
    by_cases he : M = N + 1
    · subst M
      simp
    · have hm : M ≤ N := by omega
      rw [restrict_succ hm, restrict_succ (hKM.trans hm), ← Function.comp_assoc, ih hm]

/-- Read a specified row of the finite collection. -/
def row {N : ℕ} (K : ℕ) (h : K ≤ N) : Rows N → Tuple K := top K ∘ restrict N K h

theorem measurable_row {N : ℕ} (K : ℕ) (h : K ≤ N) : Measurable (row K h) :=
  (measurable_top K).comp (measurable_restrict h)

end Rows

/-- Sample all lower rows downward from a deterministic largest row. -/
noncomputable def orbitalKernel (θ : ℝ) (hθ : 0 < θ) :
    (N : ℕ) → Kernel (Tuple N) (Rows N)
  | 0 => Kernel.id
  | N + 1 => Kernel.id.prod (orbitalKernel θ hθ N ∘ₖ dixonAndersonKernel N θ hθ)

instance orbitalKernel_isMarkovKernel (θ : ℝ) (hθ : 0 < θ) (N : ℕ) :
    IsMarkovKernel (orbitalKernel θ hθ N) := by
  induction N with
  | zero => change IsMarkovKernel Kernel.id
            infer_instance
  | succ N ih =>
    have := ih
    change IsMarkovKernel (Kernel.id.prod
      (orbitalKernel θ hθ N ∘ₖ dixonAndersonKernel N θ hθ))
    infer_instance

/-- The fixed largest row is retained by the sampler. -/
theorem orbitalKernel_top (θ : ℝ) (hθ : 0 < θ) (N : ℕ) :
    (orbitalKernel θ hθ N).map (Rows.top N) = Kernel.id := by
  cases N with
  | zero => exact Kernel.map_id _
  | succ N =>
    change (Kernel.id.prod (orbitalKernel θ hθ N ∘ₖ dixonAndersonKernel N θ hθ)).map
      Prod.fst = Kernel.id
    rw [← Kernel.fst_eq, Kernel.fst_prod]

/-- Dropping the largest row samples the adjacent link, then its orbital law. -/
theorem orbitalKernel_snd (θ : ℝ) (hθ : 0 < θ) (N : ℕ) :
    (orbitalKernel θ hθ (N + 1)).map Prod.snd =
      orbitalKernel θ hθ N ∘ₖ dixonAndersonKernel N θ hθ :=
  by
    change (Kernel.id.prod (orbitalKernel θ hθ N ∘ₖ dixonAndersonKernel N θ hθ)).map
      Prod.snd = _
    rw [← Kernel.snd_eq, Kernel.snd_prod]

/-- Pointwise sampling formula, retaining the deterministic largest row. -/
theorem orbitalKernel_succ_apply (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (y : Tuple (N + 1)) :
    orbitalKernel θ hθ (N + 1) y =
      ((orbitalKernel θ hθ N ∘ₖ dixonAndersonKernel N θ hθ) y).map (Prod.mk y) := by
  rw [orbitalKernel, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]

/-- Every sampled finite collection interlaces, including at repeated entries. -/
theorem orbitalKernel_ae_interlacing (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (y : Tuple N) :
    ∀ᵐ r ∂orbitalKernel θ hθ N y, Rows.Interlacing N r := by
  induction N with
  | zero => exact Filter.Eventually.of_forall (fun _ => trivial)
  | succ N ih =>
    rw [orbitalKernel_succ_apply]
    apply (ae_map_iff measurable_prodMk_left.aemeasurable
      (Rows.measurableSet_interlacing (N + 1))).mpr
    apply Kernel.ae_comp_of_ae_ae
    · exact measurable_prodMk_left (Rows.measurableSet_interlacing (N + 1))
    · have hs : ∀ᵐ x ∂dixonAndersonKernel N θ hθ y, Interlaces x y := by
        exact (mem_ae_iff_prob_eq_one (isClosed_interlaces_right y).measurableSet).mpr
          (dixonAndersonKernel_interlaces N θ hθ y)
      filter_upwards [hs] with x hx
      have ht : ∀ᵐ r ∂orbitalKernel θ hθ N x, Rows.top N r = x := by
        have he := congrArg (fun κ : Kernel (Tuple N) (Tuple N) => κ x)
          (orbitalKernel_top θ hθ N)
        rw [Kernel.map_apply _ (Rows.measurable_top N), Kernel.id_apply] at he
        have : ∀ᵐ z ∂(orbitalKernel θ hθ N x).map (Rows.top N), z = x := by
          rw [he]
          exact ae_eq_dirac id
        exact (ae_map_iff (Rows.measurable_top N).aemeasurable
          (measurableSet_eq_fun measurable_id measurable_const)).mp this
      filter_upwards [ht, ih x] with r hr hg
      exact ⟨hr ▸ hx, hg⟩

/-- AN Definition 1.3 with an arbitrary largest-row probability law. -/
noncomputable def finiteLaw (θ : ℝ) (hθ : 0 < θ) (N : ℕ)
    (μ : ProbabilityMeasure (Tuple N)) : Measure (Rows N) :=
  orbitalKernel θ hθ N ∘ₘ (μ : Measure (Tuple N))

instance finiteLaw_isProbabilityMeasure (θ : ℝ) (hθ : 0 < θ) (N : ℕ)
    (μ : ProbabilityMeasure (Tuple N)) : IsProbabilityMeasure (finiteLaw θ hθ N μ) := by
  unfold finiteLaw
  infer_instance

/-- Exact downward factorisation, AN (4), at the last sampling step. -/
theorem finiteLaw_succ (θ : ℝ) (hθ : 0 < θ) (N : ℕ)
    (μ : ProbabilityMeasure (Tuple (N + 1))) :
    finiteLaw θ hθ (N + 1) μ = (μ : Measure (Tuple (N + 1))) ⊗ₘ
      (orbitalKernel θ hθ N ∘ₖ dixonAndersonKernel N θ hθ) := by
  rw [finiteLaw, orbitalKernel, ← Measure.compProd_eq_comp_prod]

/-- AN Definition 1.4: the orbital distribution with deterministic largest row. -/
noncomputable def orbitalLaw (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (y : Tuple N) : Measure (Rows N) :=
  orbitalKernel θ hθ N y

instance orbitalLaw_isProbabilityMeasure (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (y : Tuple N) :
    IsProbabilityMeasure (orbitalLaw θ hθ N y) := by
  unfold orbitalLaw
  infer_instance

theorem orbitalLaw_top (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (y : Tuple N) :
    (orbitalLaw θ hθ N y).map (Rows.top N) = Measure.dirac y := by
  rw [orbitalLaw, ← Kernel.map_apply _ (Rows.measurable_top N), orbitalKernel_top,
    Kernel.id_apply]

theorem finiteLaw_dirac (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (y : Tuple N) :
    finiteLaw θ hθ N (diracProba y) = orbitalLaw θ hθ N y := by
  change (Measure.dirac y).bind (orbitalKernel θ hθ N) = _
  rw [Measure.dirac_bind (Kernel.measurable _)]
  rfl

theorem finiteLaw_top (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (μ : ProbabilityMeasure (Tuple N)) :
    (finiteLaw θ hθ N μ).map (Rows.top N) = (μ : Measure (Tuple N)) := by
  rw [finiteLaw, Measure.map_comp _ _ (Rows.measurable_top N), orbitalKernel_top,
    Measure.id_comp]

theorem finiteLaw_ae_interlacing (θ : ℝ) (hθ : 0 < θ) (N : ℕ)
    (μ : ProbabilityMeasure (Tuple N)) : ∀ᵐ r ∂finiteLaw θ hθ N μ, Rows.Interlacing N r :=
  Measure.ae_comp_of_ae_ae (Rows.measurableSet_interlacing N)
    (Filter.Eventually.of_forall (orbitalKernel_ae_interlacing θ hθ N))

/-- Finite-dimensional factorisation below any fixed level. -/
theorem orbitalKernel_restrict (θ : ℝ) (hθ : 0 < θ) {K N : ℕ} (h : K ≤ N) :
    (orbitalKernel θ hθ N).map (Rows.restrict N K h) =
      orbitalKernel θ hθ K ∘ₖ downLink θ hθ N K := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst K
    simp
  | succ N ih =>
    by_cases he : K = N + 1
    · subst K
      simp
    · have hk : K ≤ N := by omega
      rw [Rows.restrict_succ hk,
        Kernel.map_comp_right _ measurable_snd (Rows.measurable_restrict hk),
        orbitalKernel_snd, Kernel.map_comp, ih hk, Kernel.comp_assoc,
        ← downLink_succ θ hθ hk]

theorem orbitalKernel_row (θ : ℝ) (hθ : 0 < θ) {K N : ℕ} (h : K ≤ N) :
    (orbitalKernel θ hθ N).map (Rows.row K h) = downLink θ hθ N K := by
  rw [Rows.row, Kernel.map_comp_right _ (Rows.measurable_restrict h)
    (Rows.measurable_top K), orbitalKernel_restrict, Kernel.map_comp,
    orbitalKernel_top, Kernel.id_comp]

/-- The law of a restriction is determined by the corresponding lower-row marginal. -/
theorem finiteLaw_restrict (θ : ℝ) (hθ : 0 < θ) {K N : ℕ} (h : K ≤ N)
    (μ : ProbabilityMeasure (Tuple N)) :
    (finiteLaw θ hθ N μ).map (Rows.restrict N K h) =
      orbitalKernel θ hθ K ∘ₘ (downLink θ hθ N K ∘ₘ (μ : Measure (Tuple N))) := by
  rw [finiteLaw, Measure.map_comp _ _ (Rows.measurable_restrict h),
    orbitalKernel_restrict, Measure.comp_assoc]

/-- AN (7) gives a projectively consistent family of finite orbital laws. -/
theorem CoherentRows.finiteLaw_restrict {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ)
    {K N : ℕ} (h : K ≤ N) :
    (finiteLaw θ hθ N (μ N)).map (Rows.restrict N K h) = finiteLaw θ hθ K (μ K) := by
  rw [Orbital.finiteLaw_restrict, hc.downLink h]
  rfl

end OV.Orbital
