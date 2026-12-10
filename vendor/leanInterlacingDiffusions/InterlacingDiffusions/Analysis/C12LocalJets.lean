module

public import InterlacingDiffusions.Analysis.C12Jets
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Genuine separate C¹,² jets on an open time-space domain.  The carrier does
not ask for any mixed or second time derivative. -/

set_option maxSynthPendingDepth 4

@[expose] public section

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace InterlacingDiffusions.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jointly continuous separate jets on a set.  On an open set the displayed
plain derivatives depend only on the function in that set. -/
structure C12JetsOn (U : Set (ℝ × E)) (F : ℝ → E → ℝ) where
  time : ℝ → E → ℝ
  space : ℝ → E → E →L[ℝ] ℝ
  hessian : ℝ → E → E →L[ℝ] (E →L[ℝ] ℝ)
  continuous_value : ContinuousOn (Function.uncurry F) U
  continuous_time : ContinuousOn (Function.uncurry time) U
  continuous_space : ContinuousOn (Function.uncurry space) U
  continuous_hessian : ContinuousOn (Function.uncurry hessian) U
  hasDerivAt_time : ∀ t x, (t, x) ∈ U → HasDerivAt (fun s => F s x) (time t x) t
  hasFDerivAt_space : ∀ t x, (t, x) ∈ U → HasFDerivAt (F t) (space t x) x
  hasFDerivAt_hessian : ∀ t x, (t, x) ∈ U → HasFDerivAt (space t) (hessian t x) x

namespace C12JetsOn

variable {U V : Set (ℝ × E)} {F G : ℝ → E → ℝ}

/-- The zero test has zero jets on any domain. -/
def zero (U : Set (ℝ × E)) : C12JetsOn U (fun _ _ => 0) where
  time := fun _ _ => 0
  space := fun _ _ => 0
  hessian := fun _ _ => 0
  continuous_value := continuous_const.continuousOn
  continuous_time := continuous_const.continuousOn
  continuous_space := continuous_const.continuousOn
  continuous_hessian := continuous_const.continuousOn
  hasDerivAt_time _ _ _ := hasDerivAt_const _ _
  hasFDerivAt_space _ _ _ := hasFDerivAt_const _ _
  hasFDerivAt_hessian _ _ _ := hasFDerivAt_const _ _

/-- Restrict the domain without changing the jets. -/
def mono (J : C12JetsOn U F) (hVU : V ⊆ U) : C12JetsOn V F where
  time := J.time
  space := J.space
  hessian := J.hessian
  continuous_value := J.continuous_value.mono hVU
  continuous_time := J.continuous_time.mono hVU
  continuous_space := J.continuous_space.mono hVU
  continuous_hessian := J.continuous_hessian.mono hVU
  hasDerivAt_time t x hx := J.hasDerivAt_time t x (hVU hx)
  hasFDerivAt_space t x hx := J.hasFDerivAt_space t x (hVU hx)
  hasFDerivAt_hessian t x hx := J.hasFDerivAt_hessian t x (hVU hx)

lemma time_eq_deriv (J : C12JetsOn U F) {t : ℝ} {x : E} (hx : (t,x) ∈ U) :
    J.time t x = deriv (fun s => F s x) t :=
  (J.hasDerivAt_time t x hx).deriv.symm

lemma space_eq_fderiv (J : C12JetsOn U F) {t : ℝ} {x : E} (hx : (t,x) ∈ U) :
    J.space t x = fderiv ℝ (F t) x :=
  (J.hasFDerivAt_space t x hx).fderiv.symm

lemma hessian_eq_fderiv (J : C12JetsOn U F) (hU : IsOpen U)
    {t : ℝ} {x : E} (hx : (t,x) ∈ U) :
    J.hessian t x = fderiv ℝ (fderiv ℝ (F t)) x := by
  apply Eq.symm
  apply HasFDerivAt.fderiv
  apply (J.hasFDerivAt_hessian t x hx).congr_of_eventuallyEq
  have hn : ∀ᶠ y in 𝓝 x, (t,y) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
  exact hn.mono fun y hy => (J.space_eq_fderiv hy).symm

/-- Transfer a jet to a function equal on the open domain. -/
def congr (J : C12JetsOn U F) (hU : IsOpen U)
    (hFG : EqOn (Function.uncurry F) (Function.uncurry G) U) : C12JetsOn U G where
  time := J.time
  space := J.space
  hessian := J.hessian
  continuous_value := J.continuous_value.congr hFG.symm
  continuous_time := J.continuous_time
  continuous_space := J.continuous_space
  continuous_hessian := J.continuous_hessian
  hasDerivAt_time t x hx := by
    apply (J.hasDerivAt_time t x hx).congr_of_eventuallyEq
    have hn : ∀ᶠ s in 𝓝 t, (s,x) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
    exact hn.mono fun s hs => (hFG hs).symm
  hasFDerivAt_space t x hx := by
    apply (J.hasFDerivAt_space t x hx).congr_of_eventuallyEq
    have hn : ∀ᶠ y in 𝓝 x, (t,y) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
    exact hn.mono fun y hy => (hFG hy).symm
  hasFDerivAt_hessian := J.hasFDerivAt_hessian

/-- Product of two genuine separate jets, using only the displayed derivatives. -/
def mul (J : C12JetsOn U F) (L : C12JetsOn U G) :
    C12JetsOn U (fun t x => F t x * G t x) where
  time t x := J.time t x * G t x + F t x * L.time t x
  space t x := F t x • L.space t x + G t x • J.space t x
  hessian t x := (F t x • L.hessian t x + (J.space t x).smulRight (L.space t x)) +
    (G t x • J.hessian t x + (L.space t x).smulRight (J.space t x))
  continuous_value := J.continuous_value.mul L.continuous_value
  continuous_time := (J.continuous_time.mul L.continuous_value).add
    (J.continuous_value.mul L.continuous_time)
  continuous_space := (J.continuous_value.smul L.continuous_space).add
    (L.continuous_value.smul J.continuous_space)
  continuous_hessian := by
    have hs : Continuous (fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) => p.1.smulRight p.2) :=
      isBoundedBilinearMap_smulRight.continuous
    have h₁ : ContinuousOn (fun p : ℝ × E => (J.space p.1 p.2).smulRight (L.space p.1 p.2)) U :=
      hs.comp_continuousOn (J.continuous_space.prodMk L.continuous_space)
    have h₂ : ContinuousOn (fun p : ℝ × E => (L.space p.1 p.2).smulRight (J.space p.1 p.2)) U :=
      hs.comp_continuousOn (L.continuous_space.prodMk J.continuous_space)
    exact ((J.continuous_value.smul L.continuous_hessian).add h₁).add
      ((L.continuous_value.smul J.continuous_hessian).add h₂)
  hasDerivAt_time t x hx := (J.hasDerivAt_time t x hx).mul (L.hasDerivAt_time t x hx)
  hasFDerivAt_space t x hx := (J.hasFDerivAt_space t x hx).mul (L.hasFDerivAt_space t x hx)
  hasFDerivAt_hessian t x hx :=
    ((J.hasFDerivAt_space t x hx).smul (L.hasFDerivAt_hessian t x hx)).add
      ((L.hasFDerivAt_space t x hx).smul (J.hasFDerivAt_hessian t x hx))

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {U : Set (ℝ × (ι → ℝ))} {G : ℝ → (ι → ℝ) → ℝ} (J : C12JetsOn U G)

/-- Spatial coordinate derivative on the local domain. -/
def «partial» (i : ι) (t : ℝ) (x : ι → ℝ) : ℝ := J.space t x (Pi.single i 1)

/-- Ordered spatial Hessian coordinate on the local domain. -/
def secondPartial (i j : ι) (t : ℝ) (x : ι → ℝ) : ℝ :=
  J.hessian t x (Pi.single i 1) (Pi.single j 1)

lemma continuousOn_partial (i : ι) : ContinuousOn (Function.uncurry (J.partial i)) U :=
  J.continuous_space.clm_apply continuousOn_const

lemma continuousOn_secondPartial (i j : ι) :
    ContinuousOn (Function.uncurry (J.secondPartial i j)) U :=
  (J.continuous_hessian.clm_apply continuousOn_const).clm_apply continuousOn_const

end Coordinates
end C12JetsOn

namespace C12Jets

variable {F : ℝ → E → ℝ}

lemma smooth_space_fderiv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {H : ℝ → E → A} (hH : ContDiff ℝ ∞ (Function.uncurry H)) :
    ContDiff ℝ ∞ (fun p : ℝ × E => fderiv ℝ (H p.1) p.2) := by
  have h : ContDiff ℝ ∞ (fun q : (ℝ × E) × E => H q.1.1 q.2) :=
    hH.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

/-- Smooth joint tests supply separate jets; this adapter is used only for the
smooth cutoff, never as a regularity assumption on the local test. -/
noncomputable def of_contDiff (hF : ContDiff ℝ ∞ (Function.uncurry F)) : C12Jets F where
  time t x := (fderiv ℝ (fun s => F s x) t) 1
  space t x := fderiv ℝ (F t) x
  hessian t x := fderiv ℝ (fderiv ℝ (F t)) x
  continuous_value := hF.continuous
  continuous_time := by
    have h : ContDiff ℝ ∞ (fun q : (ℝ × E) × ℝ => F q.2 q.1.2) :=
      hF.comp (contDiff_snd.prodMk contDiff_fst.snd)
    have ht : ContDiff ℝ ∞ (fun p : ℝ × E => (fderiv ℝ (fun s => F s p.2) p.1) 1) :=
      h.fderiv_apply contDiff_fst contDiff_const (by simp)
    exact ht.continuous
  continuous_space := (smooth_space_fderiv hF).continuous
  continuous_hessian := (smooth_space_fderiv (H := fun t x => fderiv ℝ (F t) x)
    (smooth_space_fderiv hF)).continuous
  hasDerivAt_time t x :=
    (((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t).hasFDerivAt.hasDerivAt
  hasFDerivAt_space t x :=
    (((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x).hasFDerivAt
  hasFDerivAt_hessian t x :=
    ((((smooth_space_fderiv hF).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)) x).hasFDerivAt

/-- A global jet restricted to a time-space set. -/
def on (J : C12Jets F) (U : Set (ℝ × E)) : C12JetsOn U F where
  time := J.time
  space := J.space
  hessian := J.hessian
  continuous_value := J.continuous_value.continuousOn
  continuous_time := J.continuous_time.continuousOn
  continuous_space := J.continuous_space.continuousOn
  continuous_hessian := J.continuous_hessian.continuousOn
  hasDerivAt_time t x _ := J.hasDerivAt_time t x
  hasFDerivAt_space t x _ := J.hasFDerivAt_space t x
  hasFDerivAt_hessian t x _ := J.hasFDerivAt_hessian t x

/-- Separate C¹,² regularity is local on the time-space domain.  This gluing
uses actual canonical derivatives, so the local jets need no compatibility input. -/
noncomputable def of_locally
    (h : ∀ p : ℝ × E, ∃ V : Set (ℝ × E), IsOpen V ∧ p ∈ V ∧ Nonempty (C12JetsOn V F)) :
    C12Jets F where
  time t x := deriv (fun s => F s x) t
  space t x := fderiv ℝ (F t) x
  hessian t x := fderiv ℝ (fderiv ℝ (F t)) x
  continuous_value := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨V,hV,hp,⟨J⟩⟩ := h p
    exact (J.continuous_value p hp).continuousAt (hV.mem_nhds hp)
  continuous_time := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,x⟩
    obtain ⟨V,hV,hp,⟨J⟩⟩ := h (t,x)
    apply ((J.continuous_time (t,x) hp).continuousAt (hV.mem_nhds hp)).congr
    exact Filter.Eventually.mono (hV.mem_nhds hp) fun q hq => J.time_eq_deriv hq
  continuous_space := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,x⟩
    obtain ⟨V,hV,hp,⟨J⟩⟩ := h (t,x)
    apply ((J.continuous_space (t,x) hp).continuousAt (hV.mem_nhds hp)).congr
    exact Filter.Eventually.mono (hV.mem_nhds hp) fun q hq => J.space_eq_fderiv hq
  continuous_hessian := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,x⟩
    obtain ⟨V,hV,hp,⟨J⟩⟩ := h (t,x)
    apply ((J.continuous_hessian (t,x) hp).continuousAt (hV.mem_nhds hp)).congr
    exact Filter.Eventually.mono (hV.mem_nhds hp) fun q hq => J.hessian_eq_fderiv hV hq
  hasDerivAt_time t x := by
    obtain ⟨V,hV,hp,⟨J⟩⟩ := h (t,x)
    rw [← J.time_eq_deriv hp]
    exact J.hasDerivAt_time t x hp
  hasFDerivAt_space t x := by
    obtain ⟨V,hV,hp,⟨J⟩⟩ := h (t,x)
    rw [← J.space_eq_fderiv hp]
    exact J.hasFDerivAt_space t x hp
  hasFDerivAt_hessian t x := by
    obtain ⟨V,hV,hp,⟨J⟩⟩ := h (t,x)
    rw [← J.hessian_eq_fderiv hV hp]
    apply (J.hasFDerivAt_hessian t x hp).congr_of_eventuallyEq
    have hn : ∀ᶠ y in 𝓝 x, (t,y) ∈ V :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV.mem_nhds hp)
    exact hn.mono fun y hy => (J.space_eq_fderiv hy).symm

/-- Equality on an open domain forces equality of all actual separate jets. -/
lemma jets_eqOn (J : C12Jets F) {G : ℝ → E → ℝ} {U : Set (ℝ × E)}
    (L : C12JetsOn U G) (hU : IsOpen U)
    (hFG : EqOn (Function.uncurry F) (Function.uncurry G) U) :
    EqOn (Function.uncurry J.time) (Function.uncurry L.time) U ∧
    EqOn (Function.uncurry J.space) (Function.uncurry L.space) U ∧
    EqOn (Function.uncurry J.hessian) (Function.uncurry L.hessian) U := by
  let L' := L.congr hU hFG.symm
  refine ⟨?_,?_,?_⟩
  · rintro ⟨t,x⟩ hx
    exact (J.hasDerivAt_time t x).unique (L'.hasDerivAt_time t x hx)
  · rintro ⟨t,x⟩ hx
    exact (J.hasFDerivAt_space t x).unique (L'.hasFDerivAt_space t x hx)
  · rintro ⟨t,x⟩ hx
    exact (J.hessian_eq_fderiv t x).trans (L'.hessian_eq_fderiv hU hx).symm

/-- The separate jets vanish off the topological support of the value. -/
lemma support_jets_subset (J : C12Jets F) :
    Function.support (Function.uncurry J.time) ⊆ tsupport (Function.uncurry F) ∧
    Function.support (Function.uncurry J.space) ⊆ tsupport (Function.uncurry F) ∧
    Function.support (Function.uncurry J.hessian) ⊆ tsupport (Function.uncurry F) := by
  let U := (tsupport (Function.uncurry F))ᶜ
  have hU : IsOpen U := (isClosed_tsupport _).isOpen_compl
  have hv : EqOn (Function.uncurry F) (Function.uncurry (fun _ _ => (0 : ℝ))) U := by
    intro p hp
    exact image_eq_zero_of_notMem_tsupport hp
  obtain ⟨ht,hx,hxx⟩ := J.jets_eqOn (C12JetsOn.zero U) hU hv
  refine ⟨?_,?_,?_⟩
  · intro p hp
    by_contra hn
    exact hp (ht hn)
  · intro p hp
    by_contra hn
    exact hp (hx hn)
  · intro p hp
    by_contra hn
    exact hp (hxx hn)

/-- Compact support of the value also controls every separate jet. -/
lemma hasCompactSupport_jets (J : C12Jets F) (hF : HasCompactSupport (Function.uncurry F)) :
    HasCompactSupport (Function.uncurry J.time) ∧
    HasCompactSupport (Function.uncurry J.space) ∧
    HasCompactSupport (Function.uncurry J.hessian) :=
  ⟨hF.mono' J.support_jets_subset.1,
    hF.mono' J.support_jets_subset.2.1, hF.mono' J.support_jets_subset.2.2⟩

end C12Jets
end InterlacingDiffusions.Analysis
