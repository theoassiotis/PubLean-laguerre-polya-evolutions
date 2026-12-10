module

public import OV.BorderedPositivity

/-! # Neretin's reverse interlacing chart and its positive domain -/

@[expose] public section

open Finset Set Polynomial

namespace OV.Orbital

def UpperGapCoordinates {N : ℕ} (x : Tuple N) : Set (Fin (N + 1) → ℝ) :=
  {y | ∀ i, x.x i < y i.castSucc ∧ y i.succ < x.x i}

def upperGapTuple {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ)
    (hy : y ∈ UpperGapCoordinates x) : Tuple (N + 1) :=
  ⟨y, (Fin.strictAnti_iff_succ_lt.mpr (fun i => (hy i).2.trans (hy i).1)).antitone⟩

noncomputable def reverseRootMap {N : ℕ} (x : Tuple N)
    (y : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun i : Fin N => -(∏ j, (x.x i - y j)) /
    ∏ k ∈ univ.erase i, (x.x i - x.x k)) ((∑ j, y j) - ∑ i, x.x i)

theorem reverseRootMap_of_tuple {N : ℕ} (x : Tuple N) (y : Tuple (N + 1)) :
    reverseRootMap x y.x = Fin.snoc (reverseResidues x y) (traceIncrement x y) := by
  have he : (fun i : Fin N => -(∏ j, (x.x i - y.x j)) /
      ∏ k ∈ univ.erase i, (x.x i - x.x k)) = reverseResidues x y := by
    funext i
    simp [reverseResidues, rootPolynomial, Polynomial.eval_prod]
  unfold reverseRootMap
  rw [he]
  rfl

theorem reverseRootMap_positive_residues {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    ∀ i : Fin N, 0 < reverseRootMap x y i.castSucc := by
  have he := reverseRootMap_of_tuple x (upperGapTuple x y hy)
  change reverseRootMap x y = _ at he
  rw [he]
  intro i
  simpa only [Fin.snoc_castSucc] using reverseResidues_pos x hx (upperGapTuple x y hy) hy i

theorem reverseRootMap_borderedRoots {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    reverseRootMap x (borderedRoots x hx ξ hξ η).x = Fin.snoc ξ η := by
  rw [reverseRootMap_of_tuple, reverseResidues_borderedRoots, traceIncrement_borderedRoots]

theorem borderedRoots_reverseRootMap {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (borderedRoots x hx (fun i => reverseRootMap x y i.castSucc)
      (reverseRootMap_positive_residues x hx y hy) (reverseRootMap x y (Fin.last N))).x = y := by
  have he := reverseRootMap_of_tuple x (upperGapTuple x y hy)
  change reverseRootMap x y = _ at he
  have hξ : (fun i : Fin N => reverseRootMap x y i.castSucc) = reverseResidues x (upperGapTuple x y hy) := by
    rw [he]; simp
  have hη : reverseRootMap x y (Fin.last N) = traceIncrement x (upperGapTuple x y hy) := by rw [he]; simp
  simp only [hξ, hη]
  exact congrArg Tuple.x (borderedRoots_reverseResidues x hx (upperGapTuple x y hy) hy)

theorem reverseRootMap_injOn {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) :
    InjOn (reverseRootMap x) (UpperGapCoordinates x) := by
  intro y hy z hz he
  have hξ : (fun i : Fin N => reverseRootMap x y i.castSucc) = fun i => reverseRootMap x z i.castSucc :=
    congrArg (fun v : Fin (N + 1) → ℝ => fun i : Fin N => v i.castSucc) he
  have hη := congrFun he (Fin.last N)
  have hr := borderedRoots_reverseRootMap x hx y hy
  have hs := borderedRoots_reverseRootMap x hx z hz
  have hh : y = (borderedRoots x hx (fun i => reverseRootMap x z i.castSucc)
      (reverseRootMap_positive_residues x hx z hz) (reverseRootMap x z (Fin.last N))).x := by
    simpa only [hξ, hη] using hr.symm
  exact hh.trans hs

theorem reverseRootMap_image {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) :
    reverseRootMap x '' UpperGapCoordinates x = {r | ∀ i : Fin N, 0 < r i.castSucc} := by
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact reverseRootMap_positive_residues x hx y hy
  · intro hr
    let y := borderedRoots x hx (fun i => r i.castSucc) hr (r (Fin.last N))
    refine ⟨y.x, (borderedRoots_spec x hx _ hr _).1, ?_⟩
    rw [reverseRootMap_borderedRoots]
    funext i
    induction i using Fin.lastCases <;> simp

theorem reverseRootMap_positive_top_iff {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (∀ j, 0 < y j) ↔
      (∑ i : Fin N, reverseRootMap x y i.castSucc / x.x i) < reverseRootMap x y (Fin.last N) := by
  have he := borderedRoots_positive_iff x hx hx0 (fun i => reverseRootMap x y i.castSucc)
    (reverseRootMap_positive_residues x hx y hy) (reverseRootMap x y (Fin.last N))
  rwa [borderedRoots_reverseRootMap x hx y hy] at he

/-- Gamma coordinates for the positive Laguerre integral: divide each residue
by its fixed lower point and subtract their sum from the trace coordinate. -/
noncomputable def laguerreRootMap {N : ℕ} (x : Tuple N)
    (y : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun i : Fin N => reverseRootMap x y i.castSucc / x.x i)
    (reverseRootMap x y (Fin.last N) - ∑ i : Fin N, reverseRootMap x y i.castSucc / x.x i)

def PositiveUpperGapCoordinates {N : ℕ} (x : Tuple N) : Set (Fin (N + 1) → ℝ) :=
  {y | y ∈ UpperGapCoordinates x ∧ ∀ j, 0 < y j}

theorem laguerreRootMap_positive {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (y : Fin (N + 1) → ℝ) (hy : y ∈ PositiveUpperGapCoordinates x) :
    ∀ j, 0 < laguerreRootMap x y j := by
  have hr := reverseRootMap_positive_residues x hx y hy.1
  have ht := (reverseRootMap_positive_top_iff x hx hx0 y hy.1).mp hy.2
  intro j
  induction j using Fin.lastCases with
  | last => simpa only [laguerreRootMap, Fin.snoc_last] using sub_pos.mpr ht
  | cast j => simpa only [laguerreRootMap, Fin.snoc_castSucc] using div_pos (hr j) (hx0 j)

theorem laguerreRootMap_injOn {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) : InjOn (laguerreRootMap x) (PositiveUpperGapCoordinates x) := by
  intro y hy z hz he
  apply reverseRootMap_injOn x hx hy.1 hz.1
  have hr (i : Fin N) : reverseRootMap x y i.castSucc = reverseRootMap x z i.castSucc := by
    have hh := congrFun he i.castSucc
    simp only [laguerreRootMap, Fin.snoc_castSucc] at hh
    exact (div_left_inj' (hx0 i).ne').mp hh
  have ht := congrFun he (Fin.last N)
  simp only [laguerreRootMap, Fin.snoc_last, hr] at ht
  funext j
  induction j using Fin.lastCases with
  | last => linarith
  | cast j => exact hr j

theorem laguerreRootMap_image {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) :
    laguerreRootMap x '' PositiveUpperGapCoordinates x = {u | ∀ j, 0 < u j} := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact laguerreRootMap_positive x hx hx0 y hy
  · intro hu
    let ξ (i : Fin N) := x.x i * u i.castSucc
    have hξ (i) : 0 < ξ i := mul_pos (hx0 i) (hu i.castSucc)
    let η := u (Fin.last N) + ∑ i : Fin N, u i.castSucc
    let y := borderedRoots x hx ξ hξ η
    have hd (i : Fin N) : ξ i / x.x i = u i.castSucc := mul_div_cancel_left₀ _ (hx0 i).ne'
    have hyp : ∀ j, 0 < y.x j := (borderedRoots_positive_iff x hx hx0 ξ hξ η).mpr (by
      simp_rw [hd]
      dsimp [η]
      linarith [hu (Fin.last N)])
    refine ⟨y.x, ⟨(borderedRoots_spec x hx ξ hξ η).1, hyp⟩, ?_⟩
    have hr : reverseRootMap x y.x = Fin.snoc ξ η := reverseRootMap_borderedRoots x hx ξ hξ η
    unfold laguerreRootMap
    rw [hr]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hd]
    funext j
    induction j using Fin.lastCases <;> simp [η]

end OV.Orbital
