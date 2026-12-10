module

public import InterlacingDiffusions.Analysis.C12BackwardBlock
import Mathlib.Tactic

/-! Source reflection and killing identities in genuine local/backward jets.
Differentiated cumulative duality and dual speed symmetry remain actual named
scalar hypotheses. The ambient open domain allows reflection contacts. -/

@[expose] public section
noncomputable section
open Set Matrix
open scoped Topology

namespace InterlacingDiffusions.Analysis
namespace C12Block

lemma sum_elim_update_left {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (i : Fin nx) (r : ℝ) :
    Function.update (Sum.elim x y) (Sum.inl i) r = Sum.elim (Function.update x i r) y := by
  ext a
  cases a with
  | inl a => by_cases ha : a = i <;> simp [ha]
  | inr a => simp

/-- Actual Neumann jet at a reflecting X=Y contact. -/
lemma reflecting {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows B p F phat mhat xp yp i t r j))
    (t : ℝ) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hw : (t,Sum.elim x y) ∈ C12RowDeterminant.domain D)
    (i : Fin nx) (j : Fin ny) (hxy : x i = y j) (hm : mhat (y j) ≠ 0)
    (hp : ∀ k : Fin nx, DifferentiableAt ℝ (fun r => p t r (xp k)) (y j))
    (hF : ∀ k : Fin ny, HasDerivAt (fun r => F t r (yp k)) (-phat t (yp k) (y j)) (y j))
    (hsym : ∀ k : Fin ny, phat t (yp k) (y j) * mhat (yp k) =
      phat t (y j) (yp k) * mhat (y j)) :
    (jets B p F phat mhat xp yp D hD J).space t (Sum.elim x y) (Pi.single (Sum.inl i) 1) = 0 := by
  rw [(jets B p F phat mhat xp yp D hD J).coordinate_eq_deriv t (Sum.elim x y) (Sum.inl i) hw]
  have he : (fun r => test B p F phat mhat xp yp t (Function.update (Sum.elim x y) (Sum.inl i) r)) =
      (fun r => diffusionBlockDensity B (p t) (F t) (phat t) mhat (Function.update x i r) xp y yp) := by
    funext r
    rw [sum_elim_update_left]
    rfl
  rw [he]
  exact (hasDerivAt_diffusionBlockDensity_reflecting B (p t) (F t) (phat t) mhat
    x xp y yp i j hxy hm hp hF hsym).deriv

/-- Time reversal preserves the actual spatial Neumann jet. -/
lemma backward_reflecting {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows B p F phat mhat xp yp i t r j))
    (θ t : ℝ) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hw : (θ-t,Sum.elim x y) ∈ C12RowDeterminant.domain D)
    (i : Fin nx) (j : Fin ny) (hxy : x i = y j) (hm : mhat (y j) ≠ 0)
    (hp : ∀ k : Fin nx, DifferentiableAt ℝ (fun r => p (θ-t) r (xp k)) (y j))
    (hF : ∀ k : Fin ny, HasDerivAt (fun r => F (θ-t) r (yp k)) (-phat (θ-t) (yp k) (y j)) (y j))
    (hsym : ∀ k : Fin ny, phat (θ-t) (yp k) (y j) * mhat (yp k) =
      phat (θ-t) (y j) (yp k) * mhat (y j)) :
    (backwardJets B p F phat mhat xp yp D hD J θ).space t
      (Sum.elim x y) (Pi.single (Sum.inl i) 1) = 0 :=
  reflecting B p F phat mhat xp yp D hD J (θ-t) x y hw i j hxy hm hp hF hsym

/-- Killing at a Y collision is an actual value identity, independent of jets. -/
lemma y_collision {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ) (t : ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (i j : Fin ny)
    (hij : i ≠ j) (hcollision : y i = y j) :
    test B p F phat mhat xp yp t (Sum.elim x y) = 0 :=
  diffusionBlockDensity_y_collision B (p t) (F t) (phat t) mhat x xp y yp i j hij hcollision

/-- The literal backwards test retains the actual killed-face value. -/
lemma backward_y_collision {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ) (θ t : ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (i j : Fin ny)
    (hij : i ≠ j) (hcollision : y i = y j) :
    test B p F phat mhat xp yp (θ-t) (Sum.elim x y) = 0 :=
  y_collision B p F phat mhat xp yp (θ-t) x y i j hij hcollision

/-- A global test agreeing near the contact has the actual Neumann partial.
This applies to the genuine local cutoff extension used in stochastic tests. -/
lemma global_partial_reflecting {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows B p F phat mhat xp yp i t r j))
    {G : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ} (A : C12Jets G)
    (V : Set (ℝ × ((Fin nx ⊕ Fin ny) → ℝ))) (hV : IsOpen V)
    (hVD : V ⊆ C12RowDeterminant.domain D)
    (hG : EqOn (Function.uncurry G) (Function.uncurry (test B p F phat mhat xp yp)) V)
    (t : ℝ) (x : Fin nx → ℝ) (y : Fin ny → ℝ) (hw : (t,Sum.elim x y) ∈ V)
    (i : Fin nx) (j : Fin ny) (hxy : x i = y j) (hm : mhat (y j) ≠ 0)
    (hp : ∀ k : Fin nx, DifferentiableAt ℝ (fun r => p t r (xp k)) (y j))
    (hF : ∀ k : Fin ny, HasDerivAt (fun r => F t r (yp k)) (-phat t (yp k) (y j)) (y j))
    (hsym : ∀ k : Fin ny, phat t (yp k) (y j) * mhat (yp k) =
      phat t (y j) (yp k) * mhat (y j)) :
    A.partial (Sum.inl i) t (Sum.elim x y) = 0 := by
  have he := (A.jets_eqOn ((jets B p F phat mhat xp yp D hD J).mono hVD) hV hG).2.1 hw
  change A.space t (Sum.elim x y) _ = 0
  rw [show A.space t (Sum.elim x y) = (jets B p F phat mhat xp yp D hD J).space t (Sum.elim x y) from he]
  exact reflecting B p F phat mhat xp yp D hD J t x y (hVD hw) i j hxy hm hp hF hsym

/-- Global cutoffs of backwards tests retain the actual Neumann partial. -/
lemma global_partial_backward_reflecting {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows B p F phat mhat xp yp i t r j))
    {G : ℝ → ((Fin nx ⊕ Fin ny) → ℝ) → ℝ} (A : C12Jets G)
    (V : Set (ℝ × ((Fin nx ⊕ Fin ny) → ℝ))) (hV : IsOpen V)
    (θ : ℝ)
    (hVD : V ⊆ ((fun q : ℝ × ((Fin nx ⊕ Fin ny) → ℝ) => (θ-q.1,q.2)) ⁻¹' C12RowDeterminant.domain D))
    (hG : EqOn (Function.uncurry G) (Function.uncurry (fun t w => test B p F phat mhat xp yp (θ-t) w)) V)
    (t : ℝ) (x : Fin nx → ℝ) (y : Fin ny → ℝ) (hw : (t,Sum.elim x y) ∈ V)
    (i : Fin nx) (j : Fin ny) (hxy : x i = y j) (hm : mhat (y j) ≠ 0)
    (hp : ∀ k : Fin nx, DifferentiableAt ℝ (fun r => p (θ-t) r (xp k)) (y j))
    (hF : ∀ k : Fin ny, HasDerivAt (fun r => F (θ-t) r (yp k)) (-phat (θ-t) (yp k) (y j)) (y j))
    (hsym : ∀ k : Fin ny, phat (θ-t) (yp k) (y j) * mhat (yp k) =
      phat (θ-t) (y j) (yp k) * mhat (y j)) :
    A.partial (Sum.inl i) t (Sum.elim x y) = 0 := by
  have he := (A.jets_eqOn ((backwardJets B p F phat mhat xp yp D hD J θ).mono hVD) hV hG).2.1 hw
  change A.space t (Sum.elim x y) _ = 0
  rw [show A.space t (Sum.elim x y) = (backwardJets B p F phat mhat xp yp D hD J θ).space t (Sum.elim x y) from he]
  exact backward_reflecting B p F phat mhat xp yp D hD J θ t x y (hVD hw) i j hxy hm hp hF hsym

end C12Block
end InterlacingDiffusions.Analysis
