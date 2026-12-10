module

public import InterlacingDiffusions.Analysis.C12IntegratedBlockBoundary

/-! Algebraic joint terminal continuity of actual block jets from the actual
scalar row-entry jets. Scalar terminal regularity remains an analytic input;
determinant assembly and time reversal introduce no extra regularity premise. -/

set_option maxSynthPendingDepth 4

@[expose] public section
noncomputable section

open Set Function Filter Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions.Analysis

variable {A : Type*} [TopologicalSpace A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of genuine separate jets with joint source/terminal continuity. -/
structure C12JointFamilyOn (U : Set (ℝ × E)) (F : A → ℝ → E → ℝ) where
  jets : ∀ a, C12JetsOn U (F a)
  value : ContinuousOn (fun q : (ℝ × E) × A => F q.2 q.1.1 q.1.2) (U ×ˢ univ)
  time : ContinuousOn (fun q : (ℝ × E) × A => (jets q.2).time q.1.1 q.1.2) (U ×ˢ univ)
  space : ContinuousOn (fun q : (ℝ × E) × A => (jets q.2).space q.1.1 q.1.2) (U ×ˢ univ)
  hessian : ContinuousOn (fun q : (ℝ × E) × A => (jets q.2).hessian q.1.1 q.1.2) (U ×ˢ univ)

namespace C12JointFamilyOn

variable {U V : Set (ℝ × E)} {F G : A → ℝ → E → ℝ}

/-- Restriction of the source domain leaves the actual jets unchanged. -/
def mono (J : C12JointFamilyOn U F) (hVU : V ⊆ U) : C12JointFamilyOn V F where
  jets a := (J.jets a).mono hVU
  value := J.value.mono (prod_mono hVU Subset.rfl)
  time := J.time.mono (prod_mono hVU Subset.rfl)
  space := J.space.mono (prod_mono hVU Subset.rfl)
  hessian := J.hessian.mono (prod_mono hVU Subset.rfl)

/-- Replace the value by an equal function on the open source domain. -/
def congr (J : C12JointFamilyOn U F) (hU : IsOpen U)
    (heq : ∀ a, EqOn (uncurry (F a)) (uncurry (G a)) U) : C12JointFamilyOn U G where
  jets a := (J.jets a).congr hU (heq a)
  value := J.value.congr (fun q hq => (heq q.2 hq.1).symm)
  time := J.time
  space := J.space
  hessian := J.hessian

/-- Constants have actual zero separate jets, jointly in every terminal parameter. -/
def constant (U : Set (ℝ × E)) (c : ℝ) : C12JointFamilyOn U (fun (_ : A) _ _ => c) where
  jets _a := {
    time := fun _ _ => 0
    space := fun _ _ => 0
    hessian := fun _ _ => 0
    continuous_value := continuous_const.continuousOn
    continuous_time := continuous_const.continuousOn
    continuous_space := continuous_const.continuousOn
    continuous_hessian := continuous_const.continuousOn
    hasDerivAt_time := fun t _ _ => hasDerivAt_const t c
    hasFDerivAt_space := fun _ x _ => hasFDerivAt_const c x
    hasFDerivAt_hessian := fun _ x _ => hasFDerivAt_const (0 : E →L[ℝ] ℝ) x }
  value := continuous_const.continuousOn
  time := continuous_const.continuousOn
  space := continuous_const.continuousOn
  hessian := continuous_const.continuousOn

/-- Addition preserves actual joint separate jets. -/
def add (J : C12JointFamilyOn U F) (L : C12JointFamilyOn U G) :
    C12JointFamilyOn U (fun a t x => F a t x + G a t x) where
  jets a := C12RowDeterminant.addJets (J.jets a) (L.jets a)
  value := J.value.add L.value
  time := J.time.add L.time
  space := J.space.add L.space
  hessian := J.hessian.add L.hessian

/-- Multiplication uses only genuine time/space/Hessian product rules. -/
def mul (J : C12JointFamilyOn U F) (L : C12JointFamilyOn U G) :
    C12JointFamilyOn U (fun a t x => F a t x * G a t x) where
  jets a := (J.jets a).mul (L.jets a)
  value := J.value.mul L.value
  time := (J.time.mul L.value).add (J.value.mul L.time)
  space := (J.value.smul L.space).add (L.value.smul J.space)
  hessian := by
    have hs : Continuous (fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) => p.1.smulRight p.2) :=
      isBoundedBilinearMap_smulRight.continuous
    have h₁ : ContinuousOn (fun q : (ℝ × E) × A =>
        ((J.jets q.2).space q.1.1 q.1.2).smulRight ((L.jets q.2).space q.1.1 q.1.2)) (U ×ˢ univ) :=
      hs.comp_continuousOn (J.space.prodMk L.space)
    have h₂ : ContinuousOn (fun q : (ℝ × E) × A =>
        ((L.jets q.2).space q.1.1 q.1.2).smulRight ((J.jets q.2).space q.1.1 q.1.2)) (U ×ˢ univ) :=
      hs.comp_continuousOn (L.space.prodMk J.space)
    exact ((J.value.smul L.hessian).add h₁).add ((L.value.smul J.hessian).add h₂)

/-- Actual finite sums, with joint continuity included in the construction. -/
def sum {ι : Type*} (s : Finset ι) (f : ι → A → ℝ → E → ℝ)
    (J : ∀ i, C12JointFamilyOn U (f i)) :
    C12JointFamilyOn U (fun a t x => ∑ i ∈ s, f i a t x) := Classical.choice (by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa only [Finset.sum_empty] using constant (A := A) U 0⟩
  | @insert i s hi ih =>
    obtain ⟨L⟩ := ih
    exact ⟨by simpa only [Finset.sum_insert hi] using (J i).add L⟩)

/-- Actual finite products, with joint continuity included in the construction. -/
def prod {ι : Type*} (s : Finset ι) (f : ι → A → ℝ → E → ℝ)
    (J : ∀ i, C12JointFamilyOn U (f i)) :
    C12JointFamilyOn U (fun a t x => ∏ i ∈ s, f i a t x) := Classical.choice (by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa only [Finset.prod_empty] using constant (A := A) U 1⟩
  | @insert i s hi ih =>
    obtain ⟨L⟩ := ih
    exact ⟨by simpa only [Finset.prod_insert hi] using (J i).mul L⟩)

/-- Spatial linear pullback preserves the joint terminal continuity of actual
separate jets. -/
def comp_space_linear {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {D : Set (ℝ × E')} {H : A → ℝ → E' → ℝ}
    (J : C12JointFamilyOn D H) (L : E →L[ℝ] E') :
    C12JointFamilyOn ((fun p : ℝ × E => (p.1,L p.2)) ⁻¹' D)
      (fun a t x => H a t (L x)) := by
  let g : ((ℝ × E) × A) → ((ℝ × E') × A) := fun q => ((q.1.1,L q.1.2),q.2)
  have hg : Continuous g :=
    (continuous_fst.fst.prodMk (L.continuous.comp continuous_fst.snd)).prodMk continuous_snd
  have hm : MapsTo g (((fun p : ℝ × E => (p.1,L p.2)) ⁻¹' D) ×ˢ univ) (D ×ˢ univ) :=
    fun _ h => h
  exact {
    jets := fun a => (J.jets a).comp_space_linear L
    value := J.value.comp hg.continuousOn hm
    time := J.time.comp hg.continuousOn hm
    space := (J.space.comp hg.continuousOn hm).clm_comp continuousOn_const
    hessian := continuousOn_const.clm_comp ((J.hessian.comp hg.continuousOn hm).clm_comp continuousOn_const) }

/-- Literal backwards time preserves joint terminal regularity, with the
actual minus sign in the first time jet. -/
def timeReverse (J : C12JointFamilyOn U F) (θ : ℝ) :
    C12JointFamilyOn ((fun p : ℝ × E => (θ-p.1,p.2)) ⁻¹' U)
      (fun a t x => F a (θ-t) x) := by
  let g : ((ℝ × E) × A) → ((ℝ × E) × A) := fun q => ((θ-q.1.1,q.1.2),q.2)
  have hg : Continuous g :=
    ((continuous_const.sub continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd
  have hm : MapsTo g (((fun p : ℝ × E => (θ-p.1,p.2)) ⁻¹' U) ×ˢ univ) (U ×ˢ univ) :=
    fun _ h => h
  exact {
    jets := fun a => (J.jets a).timeReverse θ
    value := J.value.comp hg.continuousOn hm
    time := (J.time.comp hg.continuousOn hm).neg
    space := J.space.comp hg.continuousOn hm
    hessian := J.hessian.comp hg.continuousOn hm }

/-- Genuine local jet uniqueness transfers joint continuity to any other
actual separate-jet realization of the same family. -/
def replaceJets (J : C12JointFamilyOn U F) (hU : IsOpen U)
    (K : ∀ a, C12JetsOn U (F a)) : C12JointFamilyOn U F where
  jets := K
  value := J.value
  time := J.time.congr (by
    intro q hq
    exact ((K q.2).time_eq_deriv hq.1).trans ((J.jets q.2).time_eq_deriv hq.1).symm)
  space := J.space.congr (by
    intro q hq
    exact ((K q.2).space_eq_fderiv hq.1).trans ((J.jets q.2).space_eq_fderiv hq.1).symm)
  hessian := J.hessian.congr (by
    intro q hq
    exact ((K q.2).hessian_eq_fderiv hU hq.1).trans
      ((J.jets q.2).hessian_eq_fderiv hU hq.1).symm)

section RowDeterminant

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual determinant Leibniz polynomial preserves the joint continuity
of every true separate jet of its scalar row entries. -/
def rowDeterminant (K : A → I → ℝ → ℝ → I → ℝ)
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JointFamilyOn (D i) (fun a t r => K a i t r j)) :
    C12JointFamilyOn (C12RowDeterminant.domain D) (fun a => rowKernelDet (K a)) := by
  let entry (i j : I) : C12JointFamilyOn (C12RowDeterminant.domain D)
      (fun a t w => K a i t (w i) j) :=
    ((J i j).comp_space_linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)).mono
      (fun _ h => h i)
  let L := sum Finset.univ
    (fun σ : Equiv.Perm I => fun (a : A) (t : ℝ) (w : I → ℝ) => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, K a (σ i) t (w (σ i)) i)
    (fun σ => (constant (A := A) (C12RowDeterminant.domain D) ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul
      (prod Finset.univ (fun i (a : A) (t : ℝ) (w : I → ℝ) => K a (σ i) t (w (σ i)) i) (fun i => entry (σ i) i)))
  apply L.congr (C12RowDeterminant.isOpen_domain D hD)
  intro a q _
  exact (Matrix.det_apply' (fun i j => K a i q.1 (q.2 i) j)).symm

end RowDeterminant
end C12JointFamilyOn

namespace C12IntegratedBlock

variable {T : Type*} [MetricSpace T] {nx ny : ℕ}

/-- All block-level terminal continuity obligations follow algebraically from
joint continuity of the actual scalar row value and its true separate jets.
This theorem asserts no scalar regularity from coefficient assumptions R. -/
theorem continuousFamily_of_rows (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : T → Fin nx → ℝ) (yp : T → Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i)
      (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ)
    (hv : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × T =>
      diffusionBlockRows B p F phat mhat (xp q.2) (yp q.2) i q.1.1 q.1.2 j) (D i ×ˢ univ))
    (ht : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × T =>
      (J q.2 i j).time q.1.1 q.1.2) (D i ×ˢ univ))
    (hx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × T =>
      (J q.2 i j).space q.1.1 q.1.2) (D i ×ˢ univ))
    (hxx : ∀ i j, ContinuousOn (fun q : (ℝ × ℝ) × T =>
      (J q.2 i j).hessian q.1.1 q.1.2) (D i ×ˢ univ)) :
    ContinuousFamily B p F phat mhat xp yp D hD J θ := by
  let rows (i j : Fin nx ⊕ Fin ny) : C12JointFamilyOn (D i)
      (fun z τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j) :=
    ⟨fun z => J z i j,hv i j,ht i j,hx i j,hxx i j⟩
  let R := C12JointFamilyOn.rowDeterminant
    (fun z => diffusionBlockRows B p F phat mhat (xp z) (yp z)) D hD rows
  let Q : C12JointFamilyOn (C12RowDeterminant.domain D)
      (fun z => C12Block.test B p F phat mhat (xp z) (yp z)) :=
    R.congr (C12RowDeterminant.isOpen_domain D hD) (fun z q _ =>
      congrFun (congrFun (C12Block.test_eq_rowKernelDet B p F phat mhat (xp z) (yp z)).symm q.1) q.2)
  let H : C12JointFamilyOn (domain D θ)
      (fun z t w => C12Block.test B p F phat mhat (xp z) (yp z) (θ-t) w) :=
    (Q.timeReverse θ).mono (fun _ h => h.2)
  let L := H.replaceJets (isOpen_domain D hD θ) (family B p F phat mhat xp yp D hD J θ)
  exact ⟨L.value,L.time,L.space,L.hessian⟩

end C12IntegratedBlock
end InterlacingDiffusions.Analysis
