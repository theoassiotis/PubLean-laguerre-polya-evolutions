module

public import OV.Proposition25
public import OV.Interlacing
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Almost-sure analytic bridge to Theorem 4.3

The boundary theorem's almost-sure O–V assertion is an explicit hypothesis.
No coherence, extremality, or boundary-classification theorem is assumed implicitly.
The implication holds under any measure, hence in particular under a probability law.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace OV

/-- The analytic step in Theorem 4.3: almost-sure O–V convergence of rows divided
by `N` implies almost-sure locally uniform convergence of Ψ_N(z/N) to `E ω`.
The `ae_ov` hypothesis is the input later supplied by boundary Theorem 3.6. -/
theorem ae_scaled_characteristic_converges {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (A : S → InterlacingArray) (ω : S → Parameters)
    (ae_ov : ∀ᵐ s ∂μ, Conditions (A s).normalizedRows (ω s)) :
    ∀ᵐ s ∂μ, TendstoLocallyUniformlyOn (A s).scaledCharacteristic (E (ω s)) atTop Set.univ := by
  filter_upwards [ae_ov] with s hs
  have h := (proposition_2_5 (A s).normalizedRows (ω s)).mp hs
  apply h.congr
  intro N z _
  exact congrFun ((A s).normalizedRows_polynomial N) z

/-- Compact-set formulation; the compact-set quantifier is inside one common
probability-one event, so the exceptional set does not depend on `K`. -/
theorem ae_scaled_characteristic_converges_on_compacts {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (A : S → InterlacingArray) (ω : S → Parameters)
    (ae_ov : ∀ᵐ s ∂μ, Conditions (A s).normalizedRows (ω s)) :
    ∀ᵐ s ∂μ, ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (A s).scaledCharacteristic (E (ω s)) atTop K := by
  filter_upwards [ae_scaled_characteristic_converges μ A ω ae_ov] with s hs
  intro K hK
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hs K (Set.subset_univ K) hK

end OV
