module

public import LaguerrePolyaEvolutions.CanonicalCoordinates
public import GLNSpde.Entire.PositiveCompact




@[expose] public section

open Set
open scoped Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- The signed size variable `R = γ² + δ` used in Lemma 2.4. -/
noncomputable def signedSize (g : E) : ℝ := signedGamma g ^ 2 + signedDelta g

lemma positiveGamma_nonneg (g : EPlus) : 0 ≤ positiveGamma g := by
  have h := (positiveCoordinates g).2.2.2
  exact (tsum_nonneg (positiveRoot_nonneg g)).trans h

lemma signedDelta_nonneg (g : E) : 0 ≤ signedDelta g :=
  (GLNSpde.signedOVParameters (signedCoordinates g)).delta_nonneg

lemma signedSize_nonneg (g : E) : 0 ≤ signedSize g :=
  add_nonneg (sq_nonneg _) (signedDelta_nonneg g)

lemma signedDelta_le_signedSize (g : E) : signedDelta g ≤ signedSize g :=
  le_add_of_nonneg_left (sq_nonneg _)

lemma signedGamma_sq_le_signedSize (g : E) : signedGamma g ^ 2 ≤ signedSize g :=
  le_add_of_nonneg_right (signedDelta_nonneg g)

@[fun_prop] lemma continuous_signedSize : Continuous signedSize :=
  (continuous_signedGamma.pow 2).add continuous_signedDelta

lemma measurable_signedSize : Measurable signedSize := continuous_signedSize.measurable

lemma isClosed_positiveGammaSublevel (R : ℝ) : IsClosed {g : EPlus | positiveGamma g ≤ R} :=
  isClosed_le continuous_positiveGamma continuous_const

lemma isClosed_signedSizeSublevel (R : ℝ) : IsClosed {g : E | signedSize g ≤ R} :=
  isClosed_le continuous_signedSize continuous_const

/-- The positive compact sublevel `K_R` in (13), in the actual compact-open topology. -/
lemma isCompact_positiveGammaSublevel (R : ℝ) :
    IsCompact {g : EPlus | positiveGamma g ≤ R} :=
  GLNSpde.positiveCanonicalHomeomorph.symm.isClosedEmbedding.isCompact_preimage
    (GLNSpde.isCompact_positiveMassSublevel R)

private noncomputable def signedParametersHomeomorph : E ≃ₜ OV.Parameters :=
  GLNSpde.signedCanonicalHomeomorph.symm.trans GLNSpde.signedOVHomeomorph

/-- The signed compact sublevel `𝒦_R` in (13). The parameter topology uses `δ`,
so possible loss of square mass into the Gaussian coordinate is retained. -/
lemma isCompact_signedSizeSublevel (R : ℝ) : IsCompact {g : E | signedSize g ≤ R} := by
  have hclosed : IsClosed {p : OV.Parameters | p.gamma1 ^ 2 + p.delta ≤ R} :=
    isClosed_le ((OV.Parameters.continuous_gamma1.pow 2).add OV.Parameters.continuous_delta)
      continuous_const
  let A : Set (ℕ → ℝ) := {x | ∀ i, x i ∈ Icc (0 : ℝ) (R + 1)}
  let B : Set (ℝ × ℝ) := Icc (-(R + 1)) (R + 1) ×ˢ Icc (0 : ℝ) R
  have hA : IsCompact A :=
    isCompact_pi_infinite (s := fun _ : ℕ => Icc (0 : ℝ) (R + 1)) (fun _ => isCompact_Icc)
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hbox := OV.Parameters.isClosedEmbedding_coordinates.isCompact_preimage ((hA.prod hA).prod hB)
  have hrep : IsCompact {p : OV.Parameters | p.gamma1 ^ 2 + p.delta ≤ R} := by
    refine hbox.of_isClosed_subset hclosed ?_
    intro p hp
    have hR : p.gamma1 ^ 2 + p.delta ≤ R := hp
    change ((∀ i, p.pos i ∈ Icc 0 (R + 1)) ∧ (∀ i, p.neg i ∈ Icc 0 (R + 1))) ∧
      (p.gamma1 ∈ Icc (-(R + 1)) (R + 1)) ∧ (p.delta ∈ Icc 0 R)
    have hd : p.delta ≤ R := by linarith [sq_nonneg p.gamma1]
    refine ⟨⟨fun i => ⟨p.pos_nonneg i, ?_⟩, fun i => ⟨p.neg_nonneg i, ?_⟩⟩,
      ⟨?_, ?_⟩, p.delta_nonneg, hd⟩
    · have hi := p.pos_rank_sq_le i
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg (p.pos i)),
        sq_nonneg (p.pos i - 1)]
    · have hi := p.neg_rank_sq_le i
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg (p.neg i)),
        sq_nonneg (p.neg i - 1)]
    · nlinarith [p.delta_nonneg, sq_nonneg (p.gamma1 + 1)]
    · nlinarith [p.delta_nonneg, sq_nonneg (p.gamma1 - 1)]
  exact signedParametersHomeomorph.isClosedEmbedding.isCompact_preimage hrep

end LaguerrePolyaEvolutions
