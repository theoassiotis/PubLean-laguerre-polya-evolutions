import GLNSpde.Entire.HuaPickrellISDEState
import ISDE.Intertwiners.SignedOrbitalEmbedding
import Mathlib.Algebra.Order.Field.Basic

/-! The normalized finite embedding agrees literally, including the
reversed negative labels and both moment coordinates. Rank index n in
ISDE is physical dimension n+1. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

theorem signedStateOfISDEOmega_embedOrbitalRow (n : ℕ) (x : W (n+1)) :
    signedStateOfISDEOmega (ISDE.embedOrbitalRow n (signedISDERowHomeomorph (n+1) x)) =
      finiteSignedState x := by
  apply Subtype.ext
  rw [finiteSignedState_data]
  change ((ISDE.embedOrbitalRow n _).alphaPlus,(ISDE.embedOrbitalRow n _).alphaMinus,
    (ISDE.embedOrbitalRow n _).gamma1,(ISDE.embedOrbitalRow n _).delta) = signedEmbedding x.1
  apply Prod.ext
  · funext k
    change (ISDE.embedOrbitalRow n (signedISDERowHomeomorph (n+1) x)).alphaPlus k = _
    rw [ISDE.embedOrbitalRow_alphaPlus]
    change (if h : k < n+1 then max (x.1 ⟨k,h⟩) 0 / ((n+1 : ℕ) : ℝ) else 0) =
      zeroPad (fun i => max (scaledRow x.1 i) 0) k
    by_cases hk : k < n+1
    · simp only [zeroPad, dite_eq_left hk, scaledRow]
      simpa only [zero_div] using
        (max_div_div_right (show (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) by positivity) (x.1 ⟨k,hk⟩) 0).symm
    · simp [zeroPad, hk]
  · apply Prod.ext
    · funext k
      change (ISDE.embedOrbitalRow n (signedISDERowHomeomorph (n+1) x)).alphaMinus k = _
      rw [ISDE.embedOrbitalRow_alphaMinus]
      change (if h : k < n+1 then max (-x.1 ⟨n-k,by omega⟩) 0 / ((n+1 : ℕ) : ℝ) else 0) =
        zeroPad (fun i => max (-(scaledRow x.1 i.rev)) 0) k
      by_cases hk : k < n+1
      · simp only [zeroPad, dite_eq_left hk, scaledRow]
        have hi : (⟨k,hk⟩ : Fin (n+1)).rev = ⟨n-k,by omega⟩ := by
          apply Fin.ext
          simp [Fin.rev]
        rw [hi, ← neg_div]
        simpa only [zero_div] using
          (max_div_div_right (show (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) by positivity) (-x.1 ⟨n-k,by omega⟩) 0).symm
      · simp [zeroPad, hk]
    · apply Prod.ext
      · rw [ISDE.embedOrbitalRow_gamma1]
        change (∑ i, x.1 i) / ((n+1 : ℕ) : ℝ) = ∑ i, scaledRow x.1 i
        simp [scaledRow, Finset.sum_div]
      · rw [ISDE.embedOrbitalRow_delta]
        rfl

theorem signedISDEOmega_finiteSignedState (n : ℕ) (x : W (n+1)) :
    signedISDEOmega (finiteSignedState x) = ISDE.embedOrbitalRow n (signedISDERowHomeomorph (n+1) x) := by
  rw [← signedStateOfISDEOmega_embedOrbitalRow n x, signedISDEOmega_inverse]

theorem signedISDE_embed_gamma2_zero (n : ℕ) (x : W (n+1)) :
    (ISDE.embedOrbitalRow n (signedISDERowHomeomorph (n+1) x)).gamma2 = 0 := by
  rw [← signedISDEOmega_finiteSignedState, signedISDEOmega_gamma2]
  exact finiteSignedState_gaussian_excess x

end GLNSpde
