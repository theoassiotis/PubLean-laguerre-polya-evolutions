module

public import LaguerrePolyaEvolutions.Statements
public import GLNSpde.Entire.PositiveCanonical
public import GLNSpde.Entire.SignedCanonical
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Canonical coordinates for (2), (3), (11) and (12) of arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

noncomputable def positiveCoordinates (g : EPlus) : UpsilonPlus :=
  GLNSpde.positiveCanonicalHomeomorph.symm g

noncomputable def signedCoordinates (g : E) : Upsilon :=
  GLNSpde.signedCanonicalHomeomorph.symm g

noncomputable def positiveRoot (g : EPlus) (i : ℕ) : ℝ :=
  (positiveCoordinates g).1.1 i

noncomputable def positiveGamma (g : EPlus) : ℝ :=
  (positiveCoordinates g).1.2

noncomputable def positiveDust (g : EPlus) : ℝ :=
  positiveGamma g - ∑' i, positiveRoot g i

noncomputable def signedGamma (g : E) : ℝ :=
  (signedCoordinates g).1.2.2.1

noncomputable def signedDelta (g : E) : ℝ :=
  (signedCoordinates g).1.2.2.2

noncomputable def signedGaussian (g : E) : ℝ :=
  signedDelta g - sumSquares (signedCoordinates g).1

theorem continuous_positiveCoordinates : Continuous positiveCoordinates :=
  GLNSpde.positiveCanonicalHomeomorph.symm.continuous

theorem continuous_signedCoordinates : Continuous signedCoordinates :=
  GLNSpde.signedCanonicalHomeomorph.symm.continuous

theorem continuous_positiveRoot (i : ℕ) : Continuous (fun g => positiveRoot g i) :=
  (continuous_apply i).comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_positiveCoordinates))

theorem continuous_positiveGamma : Continuous positiveGamma :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_positiveCoordinates)

theorem continuous_signedGamma : Continuous signedGamma :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).comp
    continuous_signedCoordinates

theorem continuous_signedDelta : Continuous signedDelta :=
  (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).comp
    continuous_signedCoordinates

theorem positiveRoot_nonneg (g : EPlus) (i : ℕ) : 0 ≤ positiveRoot g i :=
  (positiveCoordinates g).2.1.2 i

theorem summable_positiveRoot (g : EPlus) : Summable (positiveRoot g) :=
  (positiveCoordinates g).2.2.1

theorem positiveDust_nonneg (g : EPlus) : 0 ≤ positiveDust g :=
  sub_nonneg.mpr (positiveCoordinates g).2.2.2

theorem signedGaussian_nonneg (g : E) : 0 ≤ signedGaussian g :=
  sub_nonneg.mpr (signedCoordinates g).2.2.2.2

/-- Equation (11), with the paper's index 1 represented by index 0. -/
noncomputable def signedRoot (g : E) (i : ℕ) : ℝ :=
  if i % 2 = 0 then (signedCoordinates g).1.1 (i / 2)
  else -(signedCoordinates g).1.2.1 (i / 2)

@[simp] theorem signedRoot_even (g : E) (i : ℕ) :
    signedRoot g (2 * i) = (signedCoordinates g).1.1 i := by
  have hmod : (2 * i) % 2 = 0 := by omega
  have hdiv : (2 * i) / 2 = i := by omega
  simp [signedRoot, hmod, hdiv]

@[simp] theorem signedRoot_odd (g : E) (i : ℕ) :
    signedRoot g (2 * i + 1) = -(signedCoordinates g).1.2.1 i := by
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [signedRoot, hmod, hdiv]

theorem continuous_signedRoot (i : ℕ) : Continuous (fun g => signedRoot g i) := by
  unfold signedRoot
  split
  · exact (continuous_apply _).comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_signedCoordinates))
  · exact ((continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_signedCoordinates)))).neg

private theorem signed_squares_interleaved (g : E) :
    HasSum (fun i => (signedRoot g i) ^ 2) (sumSquares (signedCoordinates g).1) := by
  let f : ℕ → ℝ := fun i => (signedRoot g i) ^ 2
  let pos : ℕ → ℝ := fun i => ((signedCoordinates g).1.1 i) ^ 2
  let neg : ℕ → ℝ := fun i => ((signedCoordinates g).1.2.1 i) ^ 2
  have hp : Summable pos := GLNSpde.signedState_pos_sq_summable (signedCoordinates g)
  have hn : Summable neg := GLNSpde.signedState_neg_sq_summable (signedCoordinates g)
  have he : (fun i => f (2 * i)) = pos := funext fun i => congrArg (fun x : ℝ => x ^ 2)
    (signedRoot_even g i)
  have ho : (fun i => f (2 * i + 1)) = neg := by
    funext i
    change (signedRoot g (2 * i + 1)) ^ 2 = _
    rw [signedRoot_odd, neg_sq]
  have hpe : HasSum (fun i => f (2 * i)) (∑' i, pos i) := he.symm ▸ hp.hasSum
  have hne : HasSum (fun i => f (2 * i + 1)) (∑' i, neg i) := ho.symm ▸ hn.hasSum
  rw [GLNSpde.signed_sumSquares_eq]
  exact HasSum.even_add_odd (f := f) hpe hne

theorem summable_signedRoot_sq (g : E) : Summable (fun i => (signedRoot g i) ^ 2) :=
  (signed_squares_interleaved g).summable

theorem tsum_signedRoot_sq (g : E) :
    (∑' i, (signedRoot g i) ^ 2) = sumSquares (signedCoordinates g).1 :=
  (signed_squares_interleaved g).tsum_eq

theorem signedGaussian_eq_sub_tsum (g : E) :
    signedGaussian g = signedDelta g - ∑' i, (signedRoot g i) ^ 2 := by
  rw [tsum_signedRoot_sq]
  rfl

theorem measurable_positiveDust : Measurable positiveDust :=
  continuous_positiveGamma.measurable.sub
    (Measurable.tsum fun i => (continuous_positiveRoot i).measurable)

theorem measurable_signedGaussian : Measurable signedGaussian := by
  change Measurable (fun g => signedGaussian g)
  simp_rw [signedGaussian_eq_sub_tsum]
  exact continuous_signedDelta.measurable.sub
    (Measurable.tsum fun i => ((continuous_signedRoot i).measurable.pow_const 2))

theorem positive_eval (g : EPlus) (z : ℂ) :
    g.1.1 z = Complex.exp (-(positiveDust g : ℂ) * z) *
      ∏' i, (1 - z * (positiveRoot g i : ℂ)) := by
  have h := GLNSpde.positiveCanonicalHomeomorph_apply (positiveCoordinates g) z
  simpa only [positiveCoordinates, positiveProduct, positiveDust, positiveGamma, positiveRoot,
    Homeomorph.apply_symm_apply] using h

private theorem multipliable_canonicalFactor {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i)^2)) (z : ℂ) :
    Multipliable (fun i => canonicalFactor (a i) z) := by
  have h := OV.canonicalProduct_hasProdLocallyUniformlyOn ha
  exact (h.hasProd (Set.mem_univ z)).multipliable

private theorem signedFactors_interleaved (g : E) (z : ℂ) :
    (∏' i, canonicalFactor ((signedCoordinates g).1.1 i) z) *
      (∏' i, canonicalFactor (-(signedCoordinates g).1.2.1 i) z) =
        ∏' i, canonicalFactor (signedRoot g i) z := by
  let f : ℕ → ℂ := fun i => canonicalFactor (signedRoot g i) z
  let pos : ℕ → ℝ := (signedCoordinates g).1.1
  let neg : ℕ → ℝ := fun i => -(signedCoordinates g).1.2.1 i
  have he : (fun i => f (2 * i)) = (fun i => canonicalFactor (pos i) z) :=
    funext fun i => congrArg (fun a => canonicalFactor a z) (signedRoot_even g i)
  have ho : (fun i => f (2 * i + 1)) = (fun i => canonicalFactor (neg i) z) :=
    funext fun i => congrArg (fun a => canonicalFactor a z) (signedRoot_odd g i)
  have hp : Summable (fun i => (pos i)^2) :=
    GLNSpde.signedState_pos_sq_summable (signedCoordinates g)
  have hn : Summable (fun i => (neg i)^2) := by
    change Summable (fun i => (-(signedCoordinates g).1.2.1 i)^2)
    simp only [neg_sq]
    exact GLNSpde.signedState_neg_sq_summable (signedCoordinates g)
  have hpe : Multipliable (fun i => f (2 * i)) := he.symm ▸ multipliable_canonicalFactor hp z
  have hne : Multipliable (fun i => f (2 * i + 1)) := ho.symm ▸ multipliable_canonicalFactor hn z
  have h := tprod_even_mul_odd (f := f) hpe hne
  rw [he, ho] at h
  exact h

/-- The split product in the carrier agrees with the interleaved product (3). -/
theorem signed_eval (g : E) (z : ℂ) :
    g.1.1 z = Complex.exp (-(signedGamma g : ℂ) * z -
      (signedGaussian g : ℂ) * z ^ 2 / 2) * ∏' i, canonicalFactor (signedRoot g i) z := by
  have happly : GLNSpde.signedCanonicalHomeomorph (signedCoordinates g) = g :=
    GLNSpde.signedCanonicalHomeomorph.apply_symm_apply g
  have hg := GLNSpde.signedCanonicalHomeomorph_apply (signedCoordinates g) z
  rw [happly] at hg
  rw [hg, signedProduct, mul_assoc, signedFactors_interleaved]
  have hq : (((1 / 2 : ℝ) * (signedDelta g - sumSquares (signedCoordinates g).1) : ℝ) : ℂ) *
      z ^ 2 = (signedGaussian g : ℂ) * z ^ 2 / 2 := by
    rw [show signedDelta g - sumSquares (signedCoordinates g).1 = signedGaussian g from rfl]
    push_cast
    ring
  change Complex.exp (-(signedGamma g : ℂ) * z -
    (((1 / 2 : ℝ) * (signedDelta g - sumSquares (signedCoordinates g).1) : ℝ) : ℂ) * z ^ 2) * _ = _
  rw [hq]

/-- The first two derivatives at zero recover the signed trace and square mass (12). -/
theorem signed_jet (g : E) :
    OV.Jet (g.1.1 : ℂ → ℂ) 1 (-(signedGamma g : ℂ))
      ((signedGamma g : ℂ) ^ 2 - (signedDelta g : ℂ)) := by
  have h := GLNSpde.signedCanonicalHomeomorph_jet (signedCoordinates g)
  simpa only [signedCoordinates, signedGamma, signedDelta, Homeomorph.apply_symm_apply] using h

/-- The first derivative at zero recovers the positive trace. -/
theorem positive_jet (g : EPlus) :
    HasDerivAt (g.1.1 : ℂ → ℂ) (-(positiveGamma g : ℂ)) 0 := by
  have h := (OV.E_jet (GLNSpde.positiveOVParameters (positiveCoordinates g))).first
  have he : (g.1.1 : ℂ → ℂ) = OV.E (GLNSpde.positiveOVParameters (positiveCoordinates g)) := by
    funext z
    rw [positive_eval]
    exact (GLNSpde.E_positiveOVParameters (positiveCoordinates g) z).symm
  rw [he]
  exact h

end LaguerrePolyaEvolutions
