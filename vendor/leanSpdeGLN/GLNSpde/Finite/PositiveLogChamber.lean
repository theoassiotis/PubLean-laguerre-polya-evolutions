module

public import GLNSpde.Finite.LogKernels
public import GLNSpde.Stochastic.HomeomorphMarkov
public import GLNSpde.Draft.States

/-! The logarithmic strict carrier used in the determinant calculations
and the physical decreasing positive rows in the source. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal

namespace GLNSpde

open Draft

/-- The strictly ordered and strictly positive part of the physical
closed chamber in Proposition 2.1. -/
abbrev StrictWPlus (n : ℕ) :=
  {x : WPlus n // StrictAnti x.1 ∧ ∀ i, 0 < x.1 i}

/-- Exponentiate and reverse the increasing logarithmic coordinates. -/
noncomputable def expReverseRow {n : ℕ} (x : StrictY n) : StrictWPlus n := by
  let y (i : Fin n) := Real.exp (x.val i.rev)
  have hy : StrictAnti y := fun _ _ hij => Real.exp_lt_exp.mpr (x.property (Fin.rev_strictAnti hij))
  exact ⟨⟨y, hy.antitone, fun _ => (Real.exp_pos _).le⟩, hy, fun _ => Real.exp_pos _⟩

/-- Reverse the physical coordinates and take their real logarithms. -/
noncomputable def logReverseRow {n : ℕ} (x : StrictWPlus n) : StrictY n :=
  ⟨fun i => Real.log (x.val.val i.rev), fun _ _ hij =>
    Real.log_lt_log (x.property.2 _) (x.property.1 (Fin.rev_strictAnti hij))⟩

noncomputable def positiveLogChamberHomeomorph (n : ℕ) : StrictY n ≃ₜ StrictWPlus n where
  toFun := expReverseRow
  invFun := logReverseRow
  left_inv x := by
    apply Subtype.ext
    funext i
    change Real.log (Real.exp (x.val i.rev.rev)) = x.val i
    rw [Fin.rev_rev, Real.log_exp]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change Real.exp (Real.log (x.val.val i.rev.rev)) = x.val.val i
    rw [Fin.rev_rev, Real.exp_log (x.property.2 i)]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_pi fun i => Real.continuous_exp.comp ((continuous_apply i.rev).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    have hi : Continuous (fun q : StrictWPlus n => q.val.val i.rev) :=
      (continuous_apply i.rev).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ContinuousAt.comp' (f := fun q : StrictWPlus n => q.val.val i.rev) (x := x)
      (Real.continuousAt_log (x.property.2 i.rev).ne') hi.continuousAt

theorem positiveLogChamberHomeomorph_eval {n : ℕ} (x : StrictY n) (i : Fin n) :
    ((positiveLogChamberHomeomorph n x).val.val i) = Real.exp (x.val i.rev) := rfl

/-- The strict analytic GL transition kernel on the physical rows. -/
noncomputable def glStrictDoobKernel (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    Kernel (StrictWPlus n) (StrictWPlus n) :=
  transportKernel (positiveLogChamberHomeomorph n) (glLogDoobKernel θ n t)

instance glStrictDoobKernel_isMarkov (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    IsMarkovKernel (glStrictDoobKernel θ n t) :=
  isMarkovKernel_transportKernel (positiveLogChamberHomeomorph n) (glLogDoobKernel θ n t)

section KernelCoordinates

variable {A A' B B' C C' : Type*}
  [MeasurableSpace A] [MeasurableSpace A'] [MeasurableSpace B] [MeasurableSpace B']
  [MeasurableSpace C] [MeasurableSpace C']

/-- Translate both carriers of a kernel by measurable equivalences. -/
noncomputable def mapKernelEquiv (e : A ≃ᵐ A') (f : B ≃ᵐ B') (K : Kernel A B) : Kernel A' B' :=
  (K.comap e.symm e.symm.measurable).map f

theorem mapKernelEquiv_comp (e : A ≃ᵐ A') (f : B ≃ᵐ B') (g : C ≃ᵐ C')
    (K : Kernel A B) (L : Kernel B C) :
    mapKernelEquiv f g L ∘ₖ mapKernelEquiv e f K = mapKernelEquiv e g (L ∘ₖ K) := by
  ext a s hs
  let u := g ⁻¹' s
  have hu : MeasurableSet u := g.measurable hs
  rw [Kernel.comp_apply' _ _ _ hs]
  have hL (b : B') : mapKernelEquiv f g L b s = L (f.symm b) u := by
    rw [mapKernelEquiv, Kernel.map_apply' _ g.measurable _ hs, Kernel.comap_apply]
  have hM : Measurable (fun b : B' => L (f.symm b) u) :=
    (L.measurable_coe hu).comp f.symm.measurable
  simp_rw [hL]
  rw [mapKernelEquiv, Kernel.map_apply _ f.measurable, Kernel.comap_apply,
    lintegral_map hM f.measurable]
  simp only [MeasurableEquiv.symm_apply_apply]
  rw [mapKernelEquiv, Kernel.map_apply' _ g.measurable _ hs, Kernel.comap_apply,
    Kernel.comp_apply' _ _ _ hu]

end KernelCoordinates

/-- The strict analytic corner kernel on decreasing positive physical rows. -/
noncomputable def glStrictLink (n : ℕ) : Kernel (StrictWPlus (n + 1)) (StrictWPlus n) :=
  mapKernelEquiv (positiveLogChamberHomeomorph (n + 1)).toMeasurableEquiv
    (positiveLogChamberHomeomorph n).toMeasurableEquiv (glLogLink n)

instance glStrictLink_isMarkov (n : ℕ) : IsMarkovKernel (glStrictLink n) :=
  Kernel.IsMarkovKernel.map _ (positiveLogChamberHomeomorph n).continuous.measurable

/-- The analytic adjacent-rank identity on the physical strict carriers. -/
theorem glStrictKernel_intertwining (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    glStrictLink n ∘ₖ glStrictDoobKernel θ (n + 1) t =
      glStrictDoobKernel θ n t ∘ₖ glStrictLink n := by
  let e := (positiveLogChamberHomeomorph (n + 1)).toMeasurableEquiv
  let f := (positiveLogChamberHomeomorph n).toMeasurableEquiv
  change mapKernelEquiv e f (glLogLink n) ∘ₖ mapKernelEquiv e e (glLogDoobKernel θ (n + 1) t) =
    mapKernelEquiv f f (glLogDoobKernel θ n t) ∘ₖ mapKernelEquiv e f (glLogLink n)
  rw [mapKernelEquiv_comp, mapKernelEquiv_comp, glLogKernel_intertwining]

theorem glStrictDoobKernel_comp (θ : ℝ) (n : ℕ) (s t : ℝ≥0) :
    glStrictDoobKernel θ n t ∘ₖ glStrictDoobKernel θ n s = glStrictDoobKernel θ n (s + t) := by
  let e := (positiveLogChamberHomeomorph n).toMeasurableEquiv
  change mapKernelEquiv e e (glLogDoobKernel θ n t) ∘ₖ mapKernelEquiv e e (glLogDoobKernel θ n s) =
    mapKernelEquiv e e (glLogDoobKernel θ n (s + t))
  rw [mapKernelEquiv_comp, glLogDoobKernel_comp]

end GLNSpde
