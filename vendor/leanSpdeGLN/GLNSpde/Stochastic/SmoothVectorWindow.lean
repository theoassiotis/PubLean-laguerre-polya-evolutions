import GLNSpde.Stochastic.ContinuousMartingaleVectorItoProcess

/-! The smooth Itô and bracket increments on any closed time interval.
These pathwise identities also apply when the endpoints are evaluated at
stopping times. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace GLNSpde
open LaguerreGeneral.Internal

local notation "Time" => ℝ≥0

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {F : Filtration Time mΩ} {X : Time → Ω → ι → ℝ}

private theorem weight_integrable (w : Time → ℝ) (hw : Continuous w) (a : ℝ → ℝ)
    (ha : ∀ t : Time, IntervalIntegrable a volume 0 (t : ℝ)) (s t : Time) :
    IntervalIntegrable (fun r => w r.toNNReal * a r) volume (s : ℝ) (t : ℝ) :=
  ((ha s).symm.trans (ha t)).continuousOn_mul (hw.comp continuous_real_toNNReal).continuousOn

private theorem intervalIntegrable_sum_fn {J : Type*} [Fintype J] {a b : ℝ}
    {f : J → ℝ → ℝ} (hf : ∀ j, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun r => ∑ j, f j r) volume a b := by
  rw [show (fun r => ∑ j, f j r) = ∑ j, f j from
    funext fun r => (Finset.sum_apply r Finset.univ f).symm]
  exact IntervalIntegrable.sum Finset.univ (fun j _ => hf j)

private theorem integral_sum_pair {d : ι → ℝ → ℝ} {q : ι → ι → ℝ → ℝ}
    {a b : ℝ} (hd : ∀ i, IntervalIntegrable (d i) volume a b)
    (hq : ∀ i j, IntervalIntegrable (q i j) volume a b) (k : ℝ) :
    (∑ i, ∫ r in a..b, d i r) + k * ∑ i, ∑ j, ∫ r in a..b, q i j r =
      ∫ r in a..b, (∑ i, d i r) + k * ∑ i, ∑ j, q i j r := by
  have hdS := intervalIntegrable_sum_fn hd
  have hqS (i : ι) := intervalIntegrable_sum_fn (hq i)
  have hqSS := intervalIntegrable_sum_fn hqS
  rw [intervalIntegral.integral_add hdS (hqSS.const_mul k),
    intervalIntegral.integral_finsetSum (fun i _ => hd i),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => hqS i)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hq _ j)]

/-- Subtracting the smooth drift primitive restricts the Itô rates to the
chosen time interval. -/
theorem vectorItoDrift_sub_eq_integral
    (D : BoundedContinuousSemimartingale F P X) (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (p : Ω) (hX : Continuous (fun t => X t p)) (s t : Time) :
    vectorItoDrift D f t p - vectorItoDrift D f s p =
      ∫ r in (s : ℝ)..(t : ℝ),
        (∑ i, vectorPartial f i (X r.toNNReal p) * D.drift i r p) +
          (1 / 2 : ℝ) * ∑ i, ∑ j, vectorSecondPartial f i j (X r.toNNReal p) * D.covariance i j r p := by
  let d (i : ι) (r : ℝ) := vectorPartial f i (X r.toNNReal p) * D.drift i r p
  let c (i j : ι) (r : ℝ) := vectorSecondPartial f i j (X r.toNNReal p) * D.covariance i j r p
  have hd (i : ι) (a b : Time) : IntervalIntegrable (d i) volume (a : ℝ) (b : ℝ) :=
    weight_integrable _ ((vectorPartial_continuous f hf i).comp hX) _ (D.drift_integrable i p) a b
  have hc (i j : ι) (a b : Time) : IntervalIntegrable (c i j) volume (a : ℝ) (b : ℝ) :=
    weight_integrable _ ((vectorSecondPartial_continuous f hf i j).comp hX) _
      (D.covariance_integrable i j p) a b
  change ((∑ i, ∫ r in (0 : ℝ)..(t : ℝ), d i r) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, ∫ r in (0 : ℝ)..(t : ℝ), c i j r) -
    ((∑ i, ∫ r in (0 : ℝ)..(s : ℝ), d i r) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, ∫ r in (0 : ℝ)..(s : ℝ), c i j r) = _
  rw [← integral_sum_pair (hd · s t) (hc · · s t) (1 / 2)]
  calc
    _ = (∑ i, ((∫ r in (0 : ℝ)..(t : ℝ), d i r) - (∫ r in (0 : ℝ)..(s : ℝ), d i r))) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, ((∫ r in (0 : ℝ)..(t : ℝ), c i j r) -
          (∫ r in (0 : ℝ)..(s : ℝ), c i j r)) := by
      simp only [Finset.sum_sub_distrib]
      ring
    _ = _ := by simp_rw [intervalIntegral_primitive_sub (hd _ 0) s t,
      intervalIntegral_primitive_sub (hc _ _ 0) s t]

/-- The product compensator has the mixed first-derivative rate over the
same interval. -/
theorem vectorItoMixedBracket_sub_eq_integral
    (D : BoundedContinuousSemimartingale F P X) (f g : (ι → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (p : Ω) (hX : Continuous (fun t => X t p)) (s t : Time) :
    vectorItoMixedBracket D f g t p - vectorItoMixedBracket D f g s p =
      ∫ r in (s : ℝ)..(t : ℝ), ∑ i, ∑ j, (vectorPartial f i (X r.toNNReal p) *
        vectorPartial g j (X r.toNNReal p)) * D.covariance i j r p := by
  let c (i j : ι) (r : ℝ) := (vectorPartial f i (X r.toNNReal p) * vectorPartial g j (X r.toNNReal p)) *
      D.covariance i j r p
  have hc (i j : ι) (a b : Time) : IntervalIntegrable (c i j) volume (a : ℝ) (b : ℝ) :=
    weight_integrable _ (((vectorPartial_continuous f hf i).comp hX).mul
      ((vectorPartial_continuous g hg j).comp hX)) _ (D.covariance_integrable i j p) a b
  change (∑ i, ∑ j, ∫ r in (0 : ℝ)..(t : ℝ), c i j r) -
    (∑ i, ∑ j, ∫ r in (0 : ℝ)..(s : ℝ), c i j r) =
    ∫ r in (s : ℝ)..(t : ℝ), ∑ i, ∑ j, c i j r
  have hS (i : ι) := intervalIntegrable_sum_fn (fun j => hc i j s t)
  rw [intervalIntegral.integral_finsetSum (fun i _ => hS i),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hc i j s t), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => intervalIntegral_primitive_sub (hc i j 0) s t)

end GLNSpde
