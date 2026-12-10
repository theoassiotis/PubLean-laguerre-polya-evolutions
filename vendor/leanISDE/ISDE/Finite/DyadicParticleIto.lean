import ISDE.WeakSolution
import MatrixBougerol.CanonicalItoLeftSum
import LaguerreEvolution.Internal.LaguerreSourceTransitionFamily




open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoLeftSum

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]



theorem tendstoInMeasure_itoSum_continuousLocalIto (D : SourceBrownianBasis N Ω P)
    (i : Fin N) (X : Time → Ω → ℝ) (hXa : StronglyAdapted D.filtration X)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w)) (t : Time) :
    TendstoInMeasure P (fun n w => itoSum (fun s => X s w) (fun s => D.B i s w) t n) atTop
      (continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i) X hXa hXc t) := by
  have ht : Tendsto (fun n : ℕ => 2 ^ n - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  have h := (continuousLocalIto_leftSum_tendstoInMeasure (D.brownian i) D.filtration
      (D.adapted i) (D.independent i) X hXa hXc t).comp ht
  apply h.congr_left
  intro n
  apply Eventually.of_forall
  intro w
  have hpos : 0 < (2 : ℕ) ^ n := by positivity
  have hn : 2 ^ n - 1 + 1 = (2 : ℕ) ^ n := Nat.sub_add_cancel hpos
  have htime (k : ℕ) : uniformItoTime t (2 ^ n - 1) k = t * (k : Time) / (2 : Time) ^ n := by
    unfold uniformItoTime
    have hcast : ((2 ^ n - 1 : ℕ) : Time) + 1 = (2 : Time) ^ n := by exact_mod_cast hn
    rw [hcast, mul_comm (k : Time) t]
  change (∑ k ∈ Finset.range (2 ^ n - 1 + 1), X (uniformItoTime t (2 ^ n - 1) k) w *
    (D.B i (uniformItoTime t (2 ^ n - 1) (k+1)) w - D.B i (uniformItoTime t (2 ^ n - 1) k) w)) = _
  simp only [hn, htime, itoSum]

end ISDE.Finite
