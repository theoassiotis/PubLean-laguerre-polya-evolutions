import GLNSpde.Entire.RiderValkoISDELimit
import GLNSpde.Finite.RiderValkoIto
import GLNSpde.Finite.HuaPickrellAdapterTrace
import ISDE.Finite.ClosedParticleStrongExistence

/-! Exact raw Rider–Valkó coefficients and dyadic stochastic equation on a
supplied receiving full Brownian family. The native parameter is ν itself,
and immigration is1/2 before the finite embedding divides by rank. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

/-- The stronger receiving whole-future Brownian family supplies the native
source basis without an upgrade of its filtration. -/
def riderValkoSourceBasis {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration Time mΩ} {B : Fin n → Ω → Path ℝ}
    (hB : isBrownianFamily P F B) : SourceBrownianBasis n Ω P where
  B := fun i t ω => B i ω t
  brownian := hB.2.2.1
  filtration := F
  adapted := isBrownianFamily_stronglyAdapted hB
  independent := isBrownianFamily_increment_indep hB
  cross := fun _ _ hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t
  joint := fun i j _ => isBrownianFamily_joint_increment_indep hB i j

/-- The native unscaled drift is exactly the raw equation(13), including
at totalized ties. No change of the parameter or the constant term occurs. -/
theorem riderValko_nativeDrift_eq {n : ℕ} (ν : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    ISDE.Finite.unscaledInteractingDrift ν x i = rvFiniteDrift ν x i := by
  have hsum : (∑ j, ISDE.interaction x i j) =
      ∑ j ∈ Finset.univ.erase i, x i * x j / (x i-x j) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ISDE.interaction,ite_true,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    exact if_neg (Finset.mem_erase.mp hj).1
  unfold ISDE.Finite.unscaledInteractingDrift rvFiniteDrift finiteInteraction
  rw [hsum]
  ring

/-- The checked native closed-start trajectory has the receiving raw
coordinate drift integrability and literal dyadic Itô equation on its
original full Brownian family. -/
theorem riderValko_native_trajectory_dyadic
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration Time mΩ) (B : Fin n → Ω → Path ℝ)
    (hB : isBrownianFamily P F B) (ν : ℝ) (x : WPlus n)
    (S : ISDE.Finite.ClosedParticleSolution (riderValkoSourceBasis hB) ν x) :
    (∀ᵐ ω ∂P, ∀ i s t, IntervalIntegrable
      (fun r : ℝ => rvFiniteDrift ν (S.X r.toNNReal ω) i) volume s t) ∧
    (∀ i T, TendstoInMeasure P
      (fun k => itoSum (fun t ω => S.X t ω i) (fun t ω => B i ω t) T k) atTop
      (fun ω => S.X T ω i-S.X 0 ω i-
        timeIntegral (fun t => rvFiniteDrift ν (S.X t ω) i) T)) := by
  constructor
  · simpa only [ISDE.Finite.AEUnscaledParticleDriftIntegrable,riderValko_nativeDrift_eq] using S.drift_integrable
  · intro i T
    have hm := dyadicItoSum_tendstoInMeasure (hB.2.2.1 i) F
      (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
      (fun t ω => S.X t ω i)
      (fun t => (continuous_apply i).comp_stronglyMeasurable (S.adapted t))
      (S.continuous.mono fun _ h => (continuous_apply i).comp h) T
    apply hm.congr_right
    filter_upwards [S.equation] with ω he
    have h := he T i
    simp_rw [riderValko_nativeDrift_eq] at h
    rw [timeIntegral,intervalIntegral.integral_of_le T.coe_nonneg]
    change ISDE.Finite.unscaledParticleLocalIto (riderValkoSourceBasis hB) S.X S.adapted S.continuous i T ω = _
    linarith only [h]

end GLNSpde
