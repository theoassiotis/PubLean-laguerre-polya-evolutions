module

public import InterlacingDiffusions.Analysis.C12LocalJets
public import InterlacingDiffusions.Analysis.RowDiffusionGenerator
public import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic

/-! Conditional genuine C¹,² jets of the actual row determinant. The scalar
entry jets and row PDE are explicit analytic inputs; no scalar diffusion
construction or coefficient-regularity implication is asserted. -/

set_option maxSynthPendingDepth 4

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions.Analysis
namespace C12JetsOn

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Pull back a spatial jet by a fixed continuous linear map; time is unchanged. -/
def comp_space_linear {D : Set (ℝ × E')} {F : ℝ → E' → ℝ}
    (J : C12JetsOn D F) (A : E →L[ℝ] E') :
    C12JetsOn ((fun p : ℝ × E => (p.1, A p.2)) ⁻¹' D) (fun t x => F t (A x)) where
  time t x := J.time t (A x)
  space t x := (J.space t (A x)).comp A
  hessian t x := ((ContinuousLinearMap.compL ℝ E E' ℝ).flip A).comp
    ((J.hessian t (A x)).comp A)
  continuous_value := J.continuous_value.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
    (fun _ hx => hx)
  continuous_time := J.continuous_time.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
    (fun _ hx => hx)
  continuous_space := by
    exact (J.continuous_space.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
      (fun _ hx => hx)).clm_comp continuousOn_const
  continuous_hessian := by
    exact continuousOn_const.clm_comp
      ((J.continuous_hessian.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
        (fun _ hx => hx)).clm_comp continuousOn_const)
  hasDerivAt_time t x hx := J.hasDerivAt_time t (A x) hx
  hasFDerivAt_space t x hx := (J.hasFDerivAt_space t (A x) hx).comp x A.hasFDerivAt
  hasFDerivAt_hessian t x hx := by
    let R := (ContinuousLinearMap.compL ℝ E E' ℝ).flip A
    exact R.hasFDerivAt.comp x ((J.hasFDerivAt_hessian t (A x) hx).comp x A.hasFDerivAt)

section Coordinates
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : Set (ℝ × (I → ℝ))} {G : ℝ → (I → ℝ) → ℝ}

lemma coordinate_hasDerivAt (J : C12JetsOn V G) (t : ℝ) (x : I → ℝ) (i : I) (r : ℝ)
    (hr : (t, Function.update x i r) ∈ V) :
    HasDerivAt (fun u => G t (Function.update x i u))
      (J.space t (Function.update x i r) (Pi.single i 1)) r := by
  exact (J.hasFDerivAt_space t (Function.update x i r) hr).comp_hasDerivAt r (hasDerivAt_update x i r)

lemma coordinate_eq_deriv (J : C12JetsOn V G) (t : ℝ) (x : I → ℝ) (i : I)
    (hx : (t,x) ∈ V) :
    J.space t x (Pi.single i 1) = deriv (fun r => G t (Function.update x i r)) (x i) := by
  simpa only [Function.update_eq_self] using
    (J.coordinate_hasDerivAt t x i (x i) (by simpa using hx)).deriv.symm

lemma coordinate_diag_eq_deriv_deriv (J : C12JetsOn V G) (hV : IsOpen V)
    (t : ℝ) (x : I → ℝ) (i : I) (hx : (t,x) ∈ V) :
    J.hessian t x (Pi.single i 1) (Pi.single i 1) =
      deriv (deriv (fun r => G t (Function.update x i r))) (x i) := by
  have hmap : Continuous (fun r : ℝ => (t, Function.update x i r)) :=
    continuous_const.prodMk (continuous_iff_continuousAt.mpr fun r => (hasDerivAt_update x i r).continuousAt)
  have hn : ∀ᶠ r in 𝓝 (x i), (t, Function.update x i r) ∈ V :=
    hmap.continuousAt.preimage_mem_nhds (by simpa only [Function.update_eq_self] using hV.mem_nhds hx)
  have he : deriv (fun r => G t (Function.update x i r)) =ᶠ[𝓝 (x i)]
      (fun r => J.space t (Function.update x i r) (Pi.single i 1)) :=
    hn.mono fun r hr => (J.coordinate_hasDerivAt t x i r hr).deriv
  rw [he.deriv_eq]
  have hh := ((J.hasFDerivAt_hessian t (Function.update x i (x i)) (by simpa using hx)).comp_hasDerivAt
    (x i) (hasDerivAt_update x i (x i))).clm_apply (hasDerivAt_const (x i) (Pi.single i 1))
  simpa only [Function.comp_def, Function.update_eq_self, map_zero, add_zero] using hh.deriv.symm
end Coordinates

lemma scalar_hasDerivAt_space {D : Set (ℝ × ℝ)} {G : ℝ → ℝ → ℝ}
    (J : C12JetsOn D G) {t x : ℝ} (hx : (t,x) ∈ D) :
    HasDerivAt (G t) (J.space t x 1) x :=
  (J.hasFDerivAt_space t x hx).hasDerivAt

lemma scalar_hasDerivAt_second {D : Set (ℝ × ℝ)} {G : ℝ → ℝ → ℝ}
    (J : C12JetsOn D G) (hD : IsOpen D) {t x : ℝ} (hx : (t,x) ∈ D) :
    HasDerivAt (deriv (G t)) (J.hessian t x 1 1) x := by
  have hh := (J.hasFDerivAt_hessian t x hx).hasDerivAt.clm_apply (hasDerivAt_const x (1 : ℝ))
  have hn : ∀ᶠ r in 𝓝 x, (t,r) ∈ D :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hD.mem_nhds hx)
  have he : deriv (G t) =ᶠ[𝓝 x] fun r => J.space t r 1 :=
    hn.mono fun r hr => (J.scalar_hasDerivAt_space hr).deriv
  have hd : HasDerivAt (fun r => J.space t r 1) (J.hessian t x 1 1) x := by
    simpa only [map_zero, add_zero] using hh
  exact hd.congr_of_eventuallyEq he

end C12JetsOn

namespace C12RowDeterminant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set (ℝ × E)} {F G : ℝ → E → ℝ}

def constantJets (c : ℝ) : C12JetsOn U (fun _ _ => c) :=
  (C12Jets.of_contDiff (F := fun (_ : ℝ) (_ : E) => c) contDiff_const).on U

def addJets (J : C12JetsOn U F) (L : C12JetsOn U G) :
    C12JetsOn U (fun t x => F t x + G t x) where
  time t x := J.time t x + L.time t x
  space t x := J.space t x + L.space t x
  hessian t x := J.hessian t x + L.hessian t x
  continuous_value := J.continuous_value.add L.continuous_value
  continuous_time := J.continuous_time.add L.continuous_time
  continuous_space := J.continuous_space.add L.continuous_space
  continuous_hessian := J.continuous_hessian.add L.continuous_hessian
  hasDerivAt_time t x hx := (J.hasDerivAt_time t x hx).add (L.hasDerivAt_time t x hx)
  hasFDerivAt_space t x hx := (J.hasFDerivAt_space t x hx).add (L.hasFDerivAt_space t x hx)
  hasFDerivAt_hessian t x hx := (J.hasFDerivAt_hessian t x hx).add (L.hasFDerivAt_hessian t x hx)

def sumJets {α : Type*} (s : Finset α) (f : α → ℝ → E → ℝ)
    (J : ∀ i, C12JetsOn U (f i)) : C12JetsOn U (fun t x => ∑ i ∈ s, f i t x) := Classical.choice (by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa only [Finset.sum_empty] using (constantJets (U := U) (0 : ℝ))⟩
  | @insert i s hi ih =>
    obtain ⟨L⟩ := ih
    exact ⟨by simpa only [Finset.sum_insert hi] using addJets (J i) L⟩)

def prodJets {α : Type*} (s : Finset α) (f : α → ℝ → E → ℝ)
    (J : ∀ i, C12JetsOn U (f i)) : C12JetsOn U (fun t x => ∏ i ∈ s, f i t x) := Classical.choice (by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa only [Finset.prod_empty] using (constantJets (U := U) (1 : ℝ))⟩
  | @insert i s hi ih =>
    obtain ⟨L⟩ := ih
    exact ⟨by simpa only [Finset.prod_insert hi] using (J i).mul L⟩)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual common row domain: each row sees its own source coordinate. -/
def domain (D : I → Set (ℝ × ℝ)) : Set (ℝ × (I → ℝ)) :=
  {p | ∀ i, (p.1,p.2 i) ∈ D i}

omit [DecidableEq I] in
lemma isOpen_domain (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i)) :
    IsOpen (domain D) := by
  simp only [domain, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (hD i).preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

/-- Assemble entry jets through the determinant's actual Leibniz formula. -/
def jets (K : I → ℝ → ℝ → I → ℝ) (D : I → Set (ℝ × ℝ))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => K i t r j)) :
    C12JetsOn (domain D) (rowKernelDet K) := by
  let entry (i j : I) : C12JetsOn (domain D) (fun t x => K i t (x i) j) :=
    ((J i j).comp_space_linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)).mono (fun (p : ℝ × (I → ℝ)) (hp : p ∈ domain D) => hp i)
  have h := sumJets (U := domain D) Finset.univ
    (fun σ : Equiv.Perm I => fun (t : ℝ) (x : I → ℝ) => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, K (σ i) t (x (σ i)) i)
    (fun σ => (constantJets ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul
      (prodJets Finset.univ (fun i (t : ℝ) (x : I → ℝ) => K (σ i) t (x (σ i)) i) (fun i => entry (σ i) i)))
  have hF : rowKernelDet K = (fun t x => ∑ σ : Equiv.Perm I,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, K (σ i) t (x (σ i)) i) := by
    funext t x
    exact Matrix.det_apply' _
  rw [hF]
  exact h

omit [Fintype I] [DecidableEq I] in
lemma scalar_first_eventually (K : I → ℝ → ℝ → I → ℝ) (D : I → Set (ℝ × ℝ))
    (hD : ∀ i, IsOpen (D i)) (J : ∀ i j, C12JetsOn (D i) (fun t r => K i t r j))
    (t : ℝ) (w : I → ℝ) (hw : (t,w) ∈ domain D) (i : I) :
    ∀ᶠ r in 𝓝 (w i), ∀ j, DifferentiableAt ℝ (fun u => K i t u j) r := by
  have hn : ∀ᶠ r in 𝓝 (w i), (t,r) ∈ D i :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds ((hD i).mem_nhds (hw i))
  exact hn.mono fun r hr j => ((J i j).scalar_hasDerivAt_space hr).differentiableAt

lemma first_coordinate (K : I → ℝ → ℝ → I → ℝ) (D : I → Set (ℝ × ℝ))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => K i t r j))
    (t : ℝ) (w : I → ℝ) (hw : (t,w) ∈ domain D) (i : I) :
    (jets K D J).space t w (Pi.single i 1) =
      (Matrix.updateRow (fun a b => K a t (w a) b) i
        (fun j => deriv (fun r => K i t r j) (w i))).det := by
  rw [(jets K D J).coordinate_eq_deriv t w i hw]
  exact deriv_rowKernelDet_update K t w i
    (fun j => ((J i j).scalar_hasDerivAt_space (hw i)).differentiableAt)

lemma second_coordinate_diag (K : I → ℝ → ℝ → I → ℝ) (D : I → Set (ℝ × ℝ))
    (hD : ∀ i, IsOpen (D i)) (J : ∀ i j, C12JetsOn (D i) (fun t r => K i t r j))
    (t : ℝ) (w : I → ℝ) (hw : (t,w) ∈ domain D) (i : I) :
    (jets K D J).hessian t w (Pi.single i 1) (Pi.single i 1) =
      (Matrix.updateRow (fun a b => K a t (w a) b) i
        (fun j => deriv (deriv (fun r => K i t r j)) (w i))).det := by
  rw [(jets K D J).coordinate_diag_eq_deriv_deriv (isOpen_domain D hD) t w i hw]
  exact deriv_deriv_rowKernelDet_update_of_eventually K t w i
    (scalar_first_eventually K D hD J t w hw i)
    (fun j => ((J i j).scalar_hasDerivAt_second (hD i) (hw i)).differentiableAt)

/-- Actual scalar entry equations give the backward generator of the genuine
row-determinant jets, with the full spatial dimension and row coefficients. -/
lemma backward_generator (K : I → ℝ → ℝ → I → ℝ) (D : I → Set (ℝ × ℝ))
    (hD : ∀ i, IsOpen (D i)) (J : ∀ i j, C12JetsOn (D i) (fun t r => K i t r j))
    (a b : I → ℝ → ℝ)
    (hPDE : ∀ i j t r, (t,r) ∈ D i →
      (J i j).time t r = a i r * (J i j).hessian t r 1 1 + b i r * (J i j).space t r 1)
    (t : ℝ) (w : I → ℝ) (hw : (t,w) ∈ domain D) :
    (jets K D J).time t w = ∑ i,
      (a i (w i) * (jets K D J).hessian t w (Pi.single i 1) (Pi.single i 1) +
        b i (w i) * (jets K D J).space t w (Pi.single i 1)) := by
  have htime (i j : I) : HasDerivAt (fun s => K i s (w i) j)
      (a i (w i) * deriv (deriv (fun u => K i t u j)) (w i) +
        b i (w i) * deriv (fun u => K i t u j) (w i)) t := by
    rw [((J i j).scalar_hasDerivAt_space (hw i)).deriv,
      ((J i j).scalar_hasDerivAt_second (hD i) (hw i)).deriv,
      ← hPDE i j t (w i) (hw i)]
    exact (J i j).hasDerivAt_time t (w i) (hw i)
  have hd := hasDerivAt_rowKernelDet_diffusion_local K a b t w
    (scalar_first_eventually K D hD J t w hw)
    (fun i j => ((J i j).scalar_hasDerivAt_second (hD i) (hw i)).differentiableAt) htime
  have he := ((jets K D J).hasDerivAt_time t w hw).unique hd
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [(jets K D J).coordinate_eq_deriv t w i hw,
    (jets K D J).coordinate_diag_eq_deriv_deriv (isOpen_domain D hD) t w i hw]

end C12RowDeterminant
end InterlacingDiffusions.Analysis
