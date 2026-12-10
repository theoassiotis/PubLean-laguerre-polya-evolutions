module

public import GLNSpde.Boundary.PositiveOrbitalParameters
public import GLNSpde.Entire.PositiveCompact
public import OrbitalBeta.Foundations.OVStatistics

/-! A nonnegative O–V array can only have a positive enhanced boundary
parameter. This deterministic converse is needed to restrict the signed
mixture classification; no positivity classification is assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace GLNSpde
open Draft
open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- Lift a signed row array with nonnegative coordinates to the actual
closed positive finite carriers. -/
def positiveOrbitalRows (a : OrbitalBeta.Draft.Array) (ha : ∀ n i, 0 ≤ (a n).val i)
    (n : ℕ) : WPlus (n+1) := ⟨(a n).val, (a n).property, ha n⟩

/-- Positive first coordinates and normalized trace already determine an
admissible enhanced positive state. Uniqueness then identifies the full
signed O–V limit, including zero Gaussian excess. -/
theorem positiveOrbitalParameter_of_nonnegative_ovLimit
    (a : OrbitalBeta.Draft.Array) (ha : ∀ n i, 0 ≤ (a n).val i) (ω : Omega)
    (hω : OVLimit a ω) : ∃ v : UpsilonPlus, positiveOrbitalParameter v = ω := by
  let b := positiveOrbitalRows a ha
  have hcoord : Tendsto (fun n => zeroPad (scaledRow (b n).val)) atTop (𝓝 ω.alphaPlus) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he : (fun n => zeroPad (scaledRow (b n).val) i) = (fun n => alphaPlusAt a n i) := by
      funext n
      unfold zeroPad alphaPlusAt
      split
      · simp only [scaledRow, b, positiveOrbitalRows, max_eq_left (ha n _)]
      · rfl
    rw [he]
    exact hω.1 i
  have htrace : Tendsto (fun n => ∑ i, scaledRow (b n).val i) atTop (𝓝 ω.gamma1) := by
    convert hω.2.2.1 using 1
    funext n
    change (∑ i : Fin (n+1), (a n).val i / (n+1 : ℕ)) = gamma1At a n
    simp only [gamma1At, rowSum, Finset.sum_div]
  have hdata : Tendsto (fun n => positiveEmbedding (b n).val) atTop (𝓝 (ω.alphaPlus, ω.gamma1)) :=
    hcoord.prodMk_nhds htrace
  have hv : positiveState (ω.alphaPlus, ω.gamma1) :=
    isClosed_positiveStates.mem_of_tendsto hdata (Eventually.of_forall fun n => (glFiniteEnhancedRow (b n)).property)
  let v : UpsilonPlus := ⟨(ω.alphaPlus, ω.gamma1), hv⟩
  have hlim := positiveEnhanced_ovLimit b v hdata
  have he : (fun n => glOrbitalRow (b n)) = a := by
    funext n
    apply Subtype.ext
    rfl
  rw [he] at hlim
  exact ⟨v, ovLimit_unique hlim hω⟩

/-- The positive enhanced state space is a closed Polish subspace. -/
instance positiveOrbital_polishSpace : PolishSpace UpsilonPlus := isClosed_positiveStates.polishSpace

theorem measurableEmbedding_positiveOrbitalParameter : MeasurableEmbedding positiveOrbitalParameter :=
  continuous_positiveOrbitalParameter.measurableEmbedding positiveOrbitalParameter_injective

end GLNSpde
