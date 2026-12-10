module

public import GLNSpde.Entire.SignedCanonicalFinite
public import OrbitalBeta.Foundations.Omega
import Mathlib.Tactic.Ring





@[expose] public section
noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft OrbitalBeta.Foundations

def signedISDEOmega (v : Upsilon) : OrbitalBeta.Draft.Omega where
  alphaPlus := v.1.1
  alphaMinus := v.1.2.1
  gamma1 := v.1.2.2.1
  gamma2 := v.1.2.2.2-sumSquares v.1
  plus_nonneg := v.2.1.2
  minus_nonneg := v.2.2.1.2
  plus_antitone := v.2.1.1
  minus_antitone := v.2.2.1.1
  plus_sq_summable := signedState_pos_sq_summable v
  minus_sq_summable := signedState_neg_sq_summable v
  gamma2_nonneg := sub_nonneg.mpr v.2.2.2.2

@[simp] theorem signedISDEOmega_gamma2 (v : Upsilon) :
    (signedISDEOmega v).gamma2 = v.1.2.2.2-sumSquares v.1 := rfl

@[simp] theorem signedISDEOmega_delta (v : Upsilon) :
    (signedISDEOmega v).delta = v.1.2.2.2 := by
  change v.1.2.2.2-sumSquares v.1+(∑' k, (v.1.1 k)^2)+(∑' k, (v.1.2.1 k)^2) = v.1.2.2.2
  rw [signed_sumSquares_eq]
  ring

def signedStateOfISDEOmega (w : OrbitalBeta.Draft.Omega) : Upsilon :=
  ⟨(w.alphaPlus,w.alphaMinus,w.gamma1,w.delta),
    ⟨w.plus_antitone,w.plus_nonneg⟩, ⟨w.minus_antitone,w.minus_nonneg⟩,
    w.plus_sq_summable.add w.minus_sq_summable, by
      rw [sumSquares, w.plus_sq_summable.tsum_add w.minus_sq_summable]
      unfold OrbitalBeta.Draft.Omega.delta
      linarith only [w.gamma2_nonneg]⟩

theorem signedISDEOmega_inverse (w : OrbitalBeta.Draft.Omega) :
    signedISDEOmega (signedStateOfISDEOmega w) = w := by
  apply OrbitalBeta.Foundations.omega_ext
  · rfl
  · rfl
  · rfl
  change w.delta-sumSquares (w.alphaPlus,w.alphaMinus,w.gamma1,w.delta) = w.gamma2
  rw [sumSquares, w.plus_sq_summable.tsum_add w.minus_sq_summable]
  unfold OrbitalBeta.Draft.Omega.delta
  ring

theorem signedStateOfISDEOmega_inverse (v : Upsilon) :
    signedStateOfISDEOmega (signedISDEOmega v) = v := by
  apply Subtype.ext
  change (v.1.1,v.1.2.1,v.1.2.2.1,(signedISDEOmega v).delta) = v.1
  rw [signedISDEOmega_delta]

/-- The signed state homeomorphism preserves both arrays, trace and total
square mass exactly; gamma2 is the excess, not a rescaled delta coordinate. -/
def signedISDEOmegaHomeomorph : Upsilon ≃ₜ OrbitalBeta.Draft.Omega where
  toFun := signedISDEOmega
  invFun := signedStateOfISDEOmega
  left_inv := signedStateOfISDEOmega_inverse
  right_inv := signedISDEOmega_inverse
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    convert (continuous_subtype_val : Continuous (Subtype.val : Upsilon → SignedData)) using 1
    funext v
    change ((signedISDEOmega v).alphaPlus,(signedISDEOmega v).alphaMinus,
      (signedISDEOmega v).gamma1,(signedISDEOmega v).delta) = v.1
    rw [signedISDEOmega_delta]
    rfl
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_alphaPlus.prodMk (continuous_alphaMinus.prodMk
      (continuous_gamma1.prodMk continuous_delta))

/-- Both projects' finite signed rows are decreasing and retain ties. -/
def signedISDERowHomeomorph (n : ℕ) : W n ≃ₜ OrbitalBeta.Draft.Row n := Homeomorph.refl _

end GLNSpde
