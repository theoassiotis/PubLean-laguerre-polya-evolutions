module

public import GLNSpde.Finite.ParticleIto
public import LaguerreEvolution.Internal.VectorItoDerivatives
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The generator in Proposition 2.1 on symmetric smooth tests. Its
paired interaction has a continuous extension across each collision. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped BigOperators
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

variable {n : ℕ}

/-- A line joining the `i,j` tie hyperplane to `x`, varying coordinate `i`. -/
def coordinateSegment (x : Fin n → ℝ) (i j : Fin n) (t : ℝ) : Fin n → ℝ :=
  x - ((1 - t) * (x i - x j)) • Pi.single i 1

private theorem coordinateSegment_eq_at_zero (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    coordinateSegment x i j 0 i = coordinateSegment x i j 0 j := by
  simp [coordinateSegment, Pi.single_eq_of_ne' hij]

private theorem coordinateSegment_one (x : Fin n → ℝ) (i j : Fin n) :
    coordinateSegment x i j 1 = x := by
  simp [coordinateSegment]

private theorem coordinateSegment_hasDerivAt (x : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    HasDerivAt (coordinateSegment x i j) ((x i - x j) • Pi.single i 1) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  let ei : Fin n → ℝ := Pi.single i 1
  have hg := (h.mul_const (x i - x j)).smul_const ei
  have hh := (hasDerivAt_const t x).sub hg
  change HasDerivAt ((fun _ : ℝ => x) - fun s => ((1 - s) * (x i - x j)) • ei)
    ((x i - x j) • ei) t
  simpa only [Pi.sub_apply, id_eq, zero_sub, neg_one_mul, neg_smul, neg_neg] using hh

/-- At a coordinate tie, the two partials of a differentiable symmetric
ambient function agree. -/
theorem vectorPartial_eq_of_coordinate_tie {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hs : ∀ (y : Fin n → ℝ) (e : Equiv.Perm (Fin n)),
      f (fun k => y (e k)) = f y) {i j : Fin n} (hx : x i = x j) :
    vectorPartial f i x = vectorPartial f j x := by
  by_cases hij : i = j
  · rw [hij]
  let curve (a : Fin n) (t : ℝ) : Fin n → ℝ := x + t • Pi.single a 1
  have hCurve (a : Fin n) : HasDerivAt (curve a) (Pi.single a 1) 0 := by
    let ea : Fin n → ℝ := Pi.single a 1
    have hl := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const ea)
    change HasDerivAt ((fun _ : ℝ => x) + fun t => t • ea) ea 0
    simpa only [id_eq, one_smul, zero_add] using hl
  have hPart (a : Fin n) : HasDerivAt (fun t => f (curve a t)) (vectorPartial f a x) 0 := by
    have hzero : curve a 0 = x := by simp [curve]
    have h := hf.hasFDerivAt
    have h' : HasFDerivAt f (fderiv ℝ f (curve a 0)) (curve a 0) := by rwa [hzero]
    simpa only [Function.comp_def, hzero, vectorPartial] using h'.comp_hasDerivAt 0 (hCurve a)
  have heq : (fun t => f (curve i t)) = fun t => f (curve j t) := by
    funext t
    rw [← hs (curve i t) (Equiv.swap i j)]
    congr 1
    ext k
    by_cases hki : k = i
    · subst k
      simp [curve, Equiv.swap_apply_left, hx, Pi.single_eq_of_ne' hij, Pi.single_eq_of_ne' (Ne.symm hij)]
    by_cases hkj : k = j
    · subst k
      simp [curve, Equiv.swap_apply_right, hx]
    · simp [curve, Equiv.swap_apply_of_ne_of_ne hki hkj, Pi.single_eq_of_ne hki,
        Pi.single_eq_of_ne hkj]
  have hi := hPart i
  rw [heq] at hi
  exact hi.unique (hPart j)

/-- Continuous extension of `(∂ᵢ f - ∂ⱼ f)/(xᵢ - xⱼ)`, obtained by
integrating the directional derivative from the coordinate-tie hyperplane. -/
def glSymmetricDividedGradient (f : (Fin n → ℝ) → ℝ) (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    fderiv ℝ (fun y => vectorPartial f i y - vectorPartial f j y) (coordinateSegment x i j t)
      (Pi.single i 1)

private theorem contDiff_vectorPartial_one (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (i : Fin n) : ContDiff ℝ 1 (vectorPartial f i) :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

theorem continuous_glSymmetricDividedGradient (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (i j : Fin n) : Continuous (glSymmetricDividedGradient f i j) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 1
  have hD : ContDiff ℝ 1 (fun y => vectorPartial f i y - vectorPartial f j y) :=
    (contDiff_vectorPartial_one f hf i).sub (contDiff_vectorPartial_one f hf j)
  have hline : Continuous (fun p : (Fin n → ℝ) × ℝ => coordinateSegment p.1 i j p.2) := by
    unfold coordinateSegment
    fun_prop
  exact ((hD.continuous_fderiv (by norm_num)).comp hline).clm_apply continuous_const

theorem glSymmetricDividedGradient_mul (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hs : ∀ (y : Fin n → ℝ) (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y)
    {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) :
    (x i - x j) * glSymmetricDividedGradient f i j x = vectorPartial f i x - vectorPartial f j x := by
  let D (y : Fin n → ℝ) := vectorPartial f i y - vectorPartial f j y
  have hD : ContDiff ℝ 1 D := (contDiff_vectorPartial_one f hf i).sub (contDiff_vectorPartial_one f hf j)
  have hcurve : Continuous (coordinateSegment x i j) := by unfold coordinateSegment; fun_prop
  have h0 : D (coordinateSegment x i j 0) = 0 := sub_eq_zero.mpr
    (vectorPartial_eq_of_coordinate_tie (hf.differentiable (by norm_num)).differentiableAt hs
      (coordinateSegment_eq_at_zero x hij))
  let g (t : ℝ) := fderiv ℝ D (coordinateSegment x i j t) (Pi.single i 1)
  have hg : Continuous g := ((hD.continuous_fderiv (by norm_num)).comp hcurve).clm_apply continuous_const
  have hDer (t : ℝ) : HasDerivAt (fun s => D (coordinateSegment x i j s)) ((x i - x j) * g t) t := by
    have h : HasFDerivAt D (fderiv ℝ D (coordinateSegment x i j t)) (coordinateSegment x i j t) :=
      (hD.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    simpa only [Function.comp_def, map_smul, smul_eq_mul, g] using
      h.comp_hasDerivAt t (coordinateSegment_hasDerivAt x i j t)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hDer t)
    ((continuous_const.mul hg).intervalIntegrable 0 1)
  rw [coordinateSegment_one, h0, sub_zero, intervalIntegral.integral_const_mul] at h
  exact h

/-- The closed-row extension of the finite generator, with each unordered
interaction counted once. All coordinates here are in the normalization
of equation (7). -/
def glSymmetricGenerator (θ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, ((x i)^2 / 2 * vectorSecondPartial f i i x + θ / 2 * x i * vectorPartial f i x)) +
    (1 / 2) * ∑ i, ∑ j ∈ Finset.univ.erase i, x i * x j * glSymmetricDividedGradient f i j x

theorem continuous_glSymmetricGenerator (θ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (glSymmetricGenerator θ f) := by
  unfold glSymmetricGenerator
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    exact ((((continuous_apply i).pow 2).div_const 2).mul (vectorSecondPartial_continuous f hf i i)).add
      ((continuous_const.mul (continuous_apply i)).mul (vectorPartial_continuous f hf i))
  · apply Continuous.mul continuous_const
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((continuous_apply i).mul (continuous_apply j)).mul (continuous_glSymmetricDividedGradient f hf i j))

/-- At every row with simple nonzero coordinates, or with repetitions
only at zero, the extension equals the literal Itô generator of (7). -/
theorem glSymmetricGenerator_eq (θ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hs : ∀ (y : Fin n → ℝ) (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y)
    (x : Fin n → ℝ) (hx : ∀ i j, i ≠ j → x i = x j → x i = 0) :
    glSymmetricGenerator θ f x = ∑ i, ((x i)^2 / 2 * vectorSecondPartial f i i x +
      glFiniteDrift θ x i * vectorPartial f i x) := by
  let A (i j : Fin n) := x i * x j / (x i - x j)
  let d (i : Fin n) := vectorPartial f i x
  have hanti (i j : Fin n) : A j i = -A i j := by
    unfold A
    rw [show x j - x i = -(x i - x j) by ring, div_neg, mul_comm (x j)]
  have hleft (i : Fin n) : (∑ j ∈ Finset.univ.erase i, A i j * d i) = ∑ j, A i j * d i := by
    have h := Finset.sum_erase_add Finset.univ (fun j => A i j * d i) (Finset.mem_univ i)
    simp [A] at h ⊢
  have hright (i : Fin n) : (∑ j ∈ Finset.univ.erase i, A i j * d j) = ∑ j, A i j * d j := by
    have h := Finset.sum_erase_add Finset.univ (fun j => A i j * d j) (Finset.mem_univ i)
    simp [A] at h ⊢
  have hflip : (∑ i, ∑ j ∈ Finset.univ.erase i, A i j * d j) =
      -(∑ i, ∑ j ∈ Finset.univ.erase i, A i j * d i) := by
    simp_rw [hleft, hright]
    calc
      _ = ∑ i, ∑ j, A j i * d i := Finset.sum_comm
      _ = ∑ i, ∑ j, -(A i j * d i) := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [hanti i j, neg_mul]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hpair (i j : Fin n) (hij : j ∈ Finset.univ.erase i) :
      x i * x j * glSymmetricDividedGradient f i j x = A i j * (d i - d j) := by
    have hne := (Finset.mem_erase.mp hij).1.symm
    by_cases he : x i = x j
    · have hz := hx i j hne he
      simp [A, hz]
    have h := glSymmetricDividedGradient_mul f hf hs hne x
    unfold A d
    field_simp [sub_ne_zero.mpr he]
    nlinarith only [congrArg ((x i * x j) * ·) h]
  have hinteraction : (1 / 2 : ℝ) * (∑ i, ∑ j ∈ Finset.univ.erase i,
        x i * x j * glSymmetricDividedGradient f i j x) =
      ∑ i, (∑ j ∈ Finset.univ.erase i, A i j) * d i := by
    have he : (∑ i, ∑ j ∈ Finset.univ.erase i, x i * x j * glSymmetricDividedGradient f i j x) =
        ∑ i, ∑ j ∈ Finset.univ.erase i, A i j * (d i - d j) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hpair i)
    simp_rw [he, mul_sub, Finset.sum_sub_distrib, hflip, Finset.sum_mul]
    ring
  rw [glSymmetricGenerator, hinteraction]
  unfold glFiniteDrift finiteInteraction
  simp only [add_zero, add_mul, Finset.sum_add_distrib, add_assoc]
  rfl

private theorem glSymmetricDividedGradient_zero_off_support
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hs : ∀ (y : Fin n → ℝ) (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y)
    {i j : Fin n} (hij : i ≠ j) {x : Fin n → ℝ} (hx : x ∉ tsupport f) :
    glSymmetricDividedGradient f i j x = 0 := by
  have hp (k : Fin n) (y : Fin n → ℝ) (hy : y ∉ tsupport f) : vectorPartial f k y = 0 := by
    rw [vectorPartial, fderiv_of_notMem_tsupport ℝ hy, zero_apply]
  by_cases heq : x i = x j
  · have hline (t : ℝ) : coordinateSegment x i j t = x := by simp [coordinateSegment, heq]
    have hD : x ∉ tsupport (fun y => vectorPartial f i y - vectorPartial f j y) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      change vectorPartial f i y - vectorPartial f j y = 0
      rw [hp i y hy, hp j y hy, sub_zero]
    simp only [glSymmetricDividedGradient, hline, fderiv_of_notMem_tsupport ℝ hD,
      zero_apply, intervalIntegral.integral_zero]
  have h := glSymmetricDividedGradient_mul f hf hs hij x
  rw [hp i x hx, hp j x hx, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr heq)

/-- The continuous generator extension is supported in the original
ambient test support. This holds across the collision hyperplanes too. -/
theorem tsupport_glSymmetricGenerator_subset (θ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hs : ∀ (y : Fin n → ℝ) (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y) :
    tsupport (glSymmetricGenerator θ f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x
  contrapose!
  intro hx
  have h1 : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hx
  have hx' : x ∉ tsupport (fderiv ℝ f) := fun h => hx (tsupport_fderiv_subset ℝ h)
  have h2 : fderiv ℝ (fderiv ℝ f) x = 0 := fderiv_of_notMem_tsupport ℝ hx'
  simp only [Function.notMem_support, glSymmetricGenerator, vectorPartial, vectorSecondPartial, h1, h2,
    zero_apply, mul_zero, add_zero, Finset.sum_const_zero, zero_add]
  have h : (∑ i, ∑ j ∈ Finset.univ.erase i, x i * x j * glSymmetricDividedGradient f i j x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    rw [glSymmetricDividedGradient_zero_off_support f hf hs (Finset.mem_erase.mp hj).1.symm hx,
      mul_zero]
  rw [h, mul_zero]

end GLNSpde
